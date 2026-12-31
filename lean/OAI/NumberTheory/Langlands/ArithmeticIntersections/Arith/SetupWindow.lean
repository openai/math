module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Setup
public import OAI.NumberTheory.Langlands.Search.Receipt
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarLayer
import OAI.NumberTheory.Langlands.LMS.Solar.SunBridge

/-!
# Window receipt for the specialization prism
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Search

variable {R : Arith} [HaveSun] [Full R] {V : Type} {A : Row R.B}

theorem setup_window [LMS.JTheory.{0}] (p : V → R.Place) (v : V) (hd : A.dim = 1) :
    WindowReceipt (R.setup p) A.toScore v ((p v).canSpec.prismSystem A) (fun x => ⟨x⟩) where
  dist_eq x y := by
    rw [← dist_eq_d₂, Weight.dist_eq]
    change √A.dim * dist x y = _
    rw [hd, Real.sqrt_one, one_mul]
  send _ := rfl
  J x y := by
    rw [Specialization.prismSystem_J, hd, one_mul]
    exact ((p v).canSun.sunMap_J x y).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
