module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut

/-!
# Compatibility in arithmetic categories
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open BSD.H.Bundles BSD.SharedCat _root_.CategoryTheory CategoryTheory MonoidalCategory

variable {A : Arith}

def cutD (X : A.C) [Bundle X] : Degree (Cut X) where
  toFun := cutDegree
  bot := by simp [cutDegree]
  top := by simp [cutDegree]
  bounded := by
    obtain ⟨b,h⟩ := cutDeg_bounded X
    refine ⟨b, fun x ↦ ?_⟩
    unfold cutDegree
    split
    · exact WithBot.coe_le_coe.mpr (h _ ‹_›)
    · exact bot_le
  supermodular x y := by
    by_cases hx : Rational x
    · by_cases hy : Rational y
      · simp only [cutDegree, hx, hy, hx.inf hy, hx.sup hy, _root_.ite_true,
          ← WithBot.coe_add, WithBot.coe_le_coe]
        rw [add_comm (cutDeg (x ⊓ y))]
        exact hx.supermodular hy
      · rw [show cutDegree y = ⊥ by simp [cutDegree, hy]]
        simp
    · rw [show cutDegree x = ⊥ by simp [cutDegree, hx]]
      simp
  closed r := by
    simp only [le_cutDegree]
    exact isClosed_cutDeg X r

/-- Tilted tensor compatibility in an arithmetic category, in the form used here. -/
class FrameCompat (A : Arith) : Prop where
  frame (X Y : A.C) [Bundle X] [Bundle Y] :
    Frame (cutD X) (cutD Y) (cutD (X ⊗ Y)) (cylL · Y) (cylR X)

variable {X : A.C} [Bundle X] {x : Cut X}

theorem cutD_apply (x : Cut X) : cutD X x = cutDegree x := rfl

theorem Rational.cutD (hx : Rational x) : cutD X x = ↑(cutDeg x) := by
  rw [cutD_apply, cutDegree, _root_.ite_eq_left hx]

@[simp] theorem cutD_rat (x : Cut X) : (cutD X).Rat x ↔ Rational x := by
  unfold Degree.Rat
  rw [cutD_apply, cutDegree]
  split <;> simp_all

theorem cutD_val (hx : Rational x) : (cutD X).val x = cutDeg x := by
  rw [← WithBot.coe_eq_coe, ((cutD_rat x).mpr hx).coe, hx.cutD]

@[simp] theorem cutD_top (X : A.C) [Bundle X] : (cutD X).val ⊤ = deg X := by
  rw [cutD_val (rational_top _),cutDeg_top]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
