module
public import OAI.NumberTheory.BSD.C07.Pair.Board
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN

/-!
# Nonnegative costs on boards

At the slot widths used in our cone estimates, the slot has all
slopes nonnegative because it is generically covered by the neutral
tape. Tensoring neutral bundles preserves this.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD
namespace AC.Bundle

variable {A : AC} {B D : A.Bundle}

theorem SlopesGE.fee_nonneg (h : B.SlopesGE 0) {x : B.DCut} (hx : B.DGood x) :
    0 ≤ B.fee x := by
  unfold fee
  simpa only [zero_mul] using h.le_mass_sub hx.good

theorem SlopesGE.cost_nonneg (h : B.SlopesGE 0) (x : B.DCut) : 0 ≤ B.cost x := by
  by_cases hx : B.DGood x
  · rw [hx.cost_eq]
    exact WithTop.coe_nonneg.mpr (h.fee_nonneg hx)
  · rw [(B.cost_eq_top x).mpr hx]
    exact le_top

theorem SlopesGE.tens_zero [A.Tensor] [A.Conv]
    (h : B.SlopesGE 0) (h' : D.SlopesGE 0) :
    (B ⊗ᵦ D).SlopesGE 0 := by
  simpa only [zero_add] using h.tens h'

end AC.Bundle

theorem BDiag.Pre.slopesGE_slot [SlotAPI] {A : AC} [A.Tensor] {pr}
    {V : PlaceEnv A pr} {X : RDiag A pr}
    (h : X.Pre V) {B : Box} {w : ℝ} (hw : B.m ≤ w) :
    (X.slot B w).SlopesGE 0 :=
  (X.eval B w).integral.slopesGE (h.eval_fiber_surjective hw) (h.tape_neutral w).slopesGE

namespace C07

theorem neutral_horizObj {A : AC} [A.Tensor] [A.Ntensor] (C : A.Coord ⊤)
    {η : Type} [Finite η] (c : η → ℚ) :
    (horizObj C c).Neutral :=
  AC.Bundle.Neutral.tensor (fun _ => C.neutral _)

namespace Board
variable [RFClosed] {S : ArithSys} {E : Geo} {κ η : Type} [Finite κ] [Finite η]
  (T : Board S E κ η)

theorem neutral_horiz : T.horiz.Neutral :=
  neutral_horizObj _ _

theorem slopesGE [SlotAPI] (hw : T.B.m ≤ T.w) : T.obj.SlopesGE 0 :=
  ((T.X.pre T.a).slopesGE_slot hw).tens_zero T.neutral_horiz.slopesGE

end Board
end C07
end OAI.NumberTheory.BSD
