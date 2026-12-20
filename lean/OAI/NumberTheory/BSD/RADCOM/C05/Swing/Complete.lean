module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Hull
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.PathAPI
import OAI.NumberTheory.HeckeWeil.AR.Revaluation
import OAI.NumberTheory.HeckeWeil.AR.Rank

/-! Existence of a complete lattice for the swing. -/

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open Energy OAI.NumberTheory.HeckeWeil.AR Revaluation

variable {B : Blocks} {v : Dims B} {O : Orchard v}

public theorem Basic.hull (h : O.Basic) (P : O.Path) : Nonempty P.Hull := by
  classical
  let X := Subtype P.Named
  let : Lattice X := Subtype.lattice (@P.named_sup) (@P.named_inf)
  let bot : X := ⟨⊥, P.named_bot⟩
  let top : X := ⟨⊤, P.named_top⟩
  -- Give X trivial shifts to use d1 completion.
  let : ShiftLat X := {
    len x := P.r x
    len_mono := fun x y => h.path_r_mono x.property y.property
    len_val x y := h.path_r_val x.property y.property
    zero := bot
    shift x _ := x
    rate := 0
    rate_nonneg := le_rfl
    shift_zero _ := rfl
    shift_shift _ _ _ := rfl
    len_zero := h.path_r_bot P
    len_shift _ _ := by ring
    shift_mono _ := monotone_id
    monotone_shift _ := monotone_const }
  obtain ⟨Y, _, _, _, _, f, hf, hd⟩ := d1_exists X
  let : SortMetric Y := rankSortMetric _ dist_d1
  let : OrderClosedTopology Y := SortMetric.closed
  -- Restore the bounds on the completion.
  let : BoundedOrder Y := {
    bot := f bot
    top := f top
    bot_le y := hd.induction_on y (isClosed_le continuous_const continuous_id')
      (fun x => hf.mono (show bot ≤ x from (bot_le : (⊥ : O.Term) ≤ x)))
    le_top y := hd.induction_on y (isClosed_le continuous_id' continuous_const)
      (fun x => hf.mono (show x ≤ top from (le_top : (x : O.Term) ≤ ⊤))) }
  let : RankLat Y := RankLat.of _ ((hf.len bot).trans (h.path_r_bot P)) dist_d1
  let cut (U : O.Term) := if hu : P.Named U then f ⟨U, hu⟩ else ⊥
  have e {U} (hu : P.Named U) : cut U = f ⟨U, hu⟩ := dite_eq_left hu
  exact ⟨{
    L := Y
    cut := cut
    bot := e P.named_bot
    top := e P.named_top
    inf hu hv := by rw [e hu, e hv, e (P.named_inf hu hv), ← hf.inf]; rfl
    sup hu hv := by rw [e hu, e hv, e (P.named_sup hu hv), ← hf.sup]; rfl
    len_cut hu := by rw [e hu]; exact hf.len _
  }⟩

end OAI.NumberTheory.BSD.RADCOM.Orchard
