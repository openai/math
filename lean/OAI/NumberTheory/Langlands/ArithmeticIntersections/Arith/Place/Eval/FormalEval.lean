module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalLat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-! # Compatibility of formal lattice embedding with evaluated values -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
open scoped Ac
open BL

variable {R : Arith} {v : Place R} [v.Central]
variable (e : v.Eval) {A : R.Bundle}

theorem length_formal_win (A : R.Bundle) (d : ℝ) :
    e.length (win d (v.formal A)) = max d 0 * A.rank := by
  change e.len (v.reduce (-d) 0 A.obj) = _
  rw [e.len_reduce, Bundle.rank_eq_rk]
  simp [width]

theorem bRank_formalLat (x : v.Lat A) :
    e.length.bRank (v.formalLat A x) = e.value x := by
  have move (L : BL (v.formal A)) (t : ℝ) :
      e.length.bRank (L.move t) = e.length.bRank L + A.rank * t := by
    simp [Length.bRank_move,length_formal_win]
  obtain ⟨d,t,hd,X,_,hx,_⟩ := x.pair_tail x
  suffices e.length.bRank (v.formalLat A (BT.shift x t)) = e.value (BT.shift x t) by
    rwa [formalLat_shift,shift_eq_move,move,e.value_shift,add_left_inj] at this
  change BT.shift x t = _ at hx
  rw [hx,v.formalLat_grow hd,value_grow,min_eq_left (neg_nonpos.mpr hd)]
  have hb : A.rank * -d = e.length.bRank ((base (v.formal A)).move (-d)) := by
    simp [move]
  rw [hb, ← sub_eq_iff_eq_add', e.length.bRank_sub_of_le (le_ofSb hd _), Length.bGap_ofSb]
  exact e.isState.iso (v.formalWinSbIso A d X)

theorem bGap_formalLat (x y : v.Lat A) :
    e.length.bGap (v.formalLat A x) (v.formalLat A y) = e.value x - e.value (x ⊓ y) := by
  rw [← e.bRank_formalLat, ← e.bRank_formalLat, map_inf,
    e.length.bRank_sub_of_le inf_le_left,e.length.bGap_inf]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
