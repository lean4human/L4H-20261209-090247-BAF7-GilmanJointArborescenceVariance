-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.Graph.Eulerian.ArborescenceVarianceRefutation

open D5.S3.Combinatorics.Graph.Eulerian
open BipartiteArborescence (IsEulerian arc)
open MeasureTheory ProbabilityTheory

private noncomputable def upstreamVariance {n m : ℕ} (root : Fin n ⊕ Fin m) : ℝ :=
  variance (fun o : {o : BipartiteArborescence.Orientation n m // IsEulerian o} =>
    (Fintype.card (BipartiteArborescence.InArborescence (arc o.val) root) : ℝ) *
      (2 / (m : ℝ)) ^ (n - 1) * (2 / (n : ℝ)) ^ (m - 1))
    (uniformOn Set.univ)

private theorem arc_eq {n m : ℕ} (o : Fin n → Fin m → Bool) :
    BipartiteArborescence.arc o = GilmanVariance.Arc o := by
  funext u v
  cases u <;> cases v <;> rfl

private theorem trees_eq {V : Type} (E : V → V → Prop) (r : V) :
    BipartiteArborescence.InArborescence E r = GilmanVariance.InArborescence E r := by
  rfl

private theorem variance_eq {n m : ℕ} (root : Fin n ⊕ Fin m) :
    upstreamVariance root = GilmanVariance.normalizedVariance root := by
  unfold upstreamVariance GilmanVariance.normalizedVariance
  simp only [← Nat.card_eq_fintype_card, arc_eq, trees_eq, GilmanVariance.EulerianOrientation]
  rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply ArborescenceVarianceRefutation.result
  rcases h with ⟨c, C, hc, hC, N, hN⟩
  refine ⟨c, C, hc, hC, N, ?_⟩
  intro n m hnN hmN hn hm hen hem
  let root : Fin n ⊕ Fin m := Sum.inl ⟨0, hn⟩
  change c / ((min m n : ℕ) : ℝ) ≤ upstreamVariance root ∧
    upstreamVariance root ≤ C / ((min m n : ℕ) : ℝ)
  rw [variance_eq]
  exact hN n m hnN hmN hn hm hen hem
