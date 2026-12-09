import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.UniformOn

open MeasureTheory ProbabilityTheory
open scoped BigOperators

abbrev GilmanVariance.Vertex (n m : ℕ) := Fin n ⊕ Fin m
abbrev GilmanVariance.Orientation (n m : ℕ) := Fin n → Fin m → Bool

open GilmanVariance

/-- Every cross-edge has one direction, and there are no edges within either part. -/
def GilmanVariance.Arc {n m : ℕ} (o : Orientation n m) : Vertex n m → Vertex n m → Prop
  | .inl i, .inr j => o i j = true
  | .inr j, .inl i => o i j = false
  | _, _ => False

local instance {n m : ℕ} (o : Orientation n m) : DecidableRel (Arc o)
  | .inl _, .inr _ | .inr _, .inl _ => inferInstanceAs (Decidable (_ = _ : Prop))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse id

private def adjacent {n m : ℕ} (o : Orientation n m) (u v : Vertex n m) : ℚ :=
  if Arc o u v then 1 else 0

/-- At each vertex the outdegree equals the indegree. -/
abbrev GilmanVariance.EulerianOrientation (n m : ℕ) :=
  {o : Orientation n m // ∀ v, (∑ u, adjacent o v u) = ∑ u, adjacent o u v}

private def underlying {V : Type} (edges : Finset (V × V)) : SimpleGraph V :=
  SimpleGraph.fromRel (fun u v => (u, v) ∈ edges)

/-- A spanning tree with edges stored as pairs (parent, child) and arcs directed to the root. -/
def GilmanVariance.InArborescence {V : Type} (arc : V → V → Prop) (root : V) :=
  {edges : Finset (V × V) //
    ((∀ e ∈ edges, e.1 ≠ e.2) ∧ (underlying edges).IsAcyclic ∧
      (∀ v, (underlying edges).Reachable v root) ∧
      (∀ u v, (u, v) ∈ edges → (underlying edges).dist root u < (underlying edges).dist root v)) ∧
    ∀ e ∈ edges, arc e.2 e.1}

private noncomputable def arborescenceFintype {V : Type} [Fintype V]
    (arc : V → V → Prop) (root : V) :
    Fintype (InArborescence arc root) := by
  classical
  unfold InArborescence
  infer_instance

/-- The variance of Gilman's normalized count under the uniform law on labeled orientations. -/
noncomputable def GilmanVariance.normalizedVariance {n m : ℕ} (root : Vertex n m) : ℝ :=
  variance (fun o : EulerianOrientation n m =>
    ((@Fintype.card _ (arborescenceFintype (Arc o.val) root) : ℕ) : ℝ) *
      (2 / (m : ℝ)) ^ (n - 1) * (2 / (n : ℝ)) ^ (m - 1)) (uniformOn Set.univ)

/-- Gilman, Question 3.4, second sentence, with one threshold for both dimensions. -/
def wishpool_target_prop : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ,
    ∀ n m : ℕ, N ≤ n → N ≤ m → ∀ (hn : 0 < n), 0 < m → Even n → Even m →
      let v := normalizedVariance (n := n) (m := m) (Sum.inl ⟨0, hn⟩)
      c / ((min m n : ℕ) : ℝ) ≤ v ∧ v ≤ C / ((min m n : ℕ) : ℝ)
