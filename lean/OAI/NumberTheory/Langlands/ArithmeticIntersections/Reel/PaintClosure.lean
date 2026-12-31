module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Painting
import OAI.NumberTheory.Langlands.Jensen.TameCriteria
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-!
# Paint closure
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

private theorem paintProof : PaintAPI where
  facts hd _ c _ := hd.facts c
  uniform c _ _ he := ReelCase.uniform c he
  tame hd := by
    intro S U r h hU pos e
    apply Jensen.TameOn.of_bounded
    · intro z hz
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨δ,hδ,u⟩ := ReelCase.uniform (r := r) h.info.toClean (half_pos hε)
      filter_upwards [h.equi hU hδ u hz] with y k
      exact ((k hd).eval pos e).trans_lt (half_lt_self hε)
    · intro x hx
      refine ⟨r.fee, ?_⟩
      filter_upwards [(BLine.tendsto_pt_cn x).eventually (hU.eventually_mem hx)] with z hz
      exact ReelCase.pt_mem e ((hd.facts h.info.toClean).bound (h.info.valid hz))

theorem paintAPI : PaintAPI := by
  exact paintProof

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
