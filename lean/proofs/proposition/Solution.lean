-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.Graph.Eulerian.ArborescenceVarianceRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  change ¬ D5.S3.Combinatorics.Graph.Eulerian.ArborescenceVarianceRefutation.claim
  exact D5.S3.Combinatorics.Graph.Eulerian.ArborescenceVarianceRefutation.result
