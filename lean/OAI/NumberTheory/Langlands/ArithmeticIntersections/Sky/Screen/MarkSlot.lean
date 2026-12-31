module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Pull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.MultiStencil

/-! # Marking a rate slot -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen
open Arith Meters Selection

variable {B : Base} [HaveSys] [LengthComplete B.R.G]
    {K : LabelKit} {N : Sky K B.R}
    {R : RateAtlas K} {T : Script finiteKit}
    (M : Screen B N (T.multi R)) (G : GLift N)

/-- At fixed lift scale, markings include all slots. -/
theorem mark_slot_le (d : Stencil T.samples) (w t) :
    ((M.slot w).run (G.pull (R w)) t).mark d ≤
      (M.run G t).mark (d.multi R) := by
  intro p e S V D y hy
  cases hy with
  | @mk A x hx =>
    have h (z : T.samples.Draw p A) :
        z.eval (X := fun L => e.system ((G.pull (R w)).row t L))
            (((M.slot w).run _ t).eval e) =
          (z.multi R w).eval (X := fun L => e.system (G.row t L))
            ((M.run G t).eval e) := by cases z; rfl
    simp_rw [h]
    exact Stencil.Gen.mk _ (Stencil.Multi.mk w x hx)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen
