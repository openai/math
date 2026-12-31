module

public import OAI.Combinatorics.Langlands.FlagLayerTheorem.FlagLayerAPI
import OAI.NumberTheory.Langlands.FlagLayer

/-!
# Flag degree interface closure
-/

public section

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands

theorem flagLayerTheorem : FlagLayerTheorem := by
  exact {
    degree_val := FlagDegree.degree_apply
    degree_hn_l2 := FlagDegree.degree_hn_l2
    optimal := FlagDegree.optimal
    optimal_gap := FlagDegree.optimal_gap
    lovasz := FlagDegree.lovasz_degree
    dense_ind {L} _ _ _ d h := by
      let := Ranked.metricSpace L
      exact d.dense_ind h
  }

end OAI.Combinatorics.Langlands
