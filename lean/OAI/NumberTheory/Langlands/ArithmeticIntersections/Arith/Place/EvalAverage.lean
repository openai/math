module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Evaluation average length

Stage 2: normalized states representing local length.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac
open MeasureTheory

variable {R : Arith} {X : R.C} (v : R.Place)

/-- Local length as a state. -/
def normState (X : R.C) : ℝ :=
  open Classical in if v.IsLocal X then v.len X else 0

theorem normState_local (h : v.IsLocal X) : v.normState X = v.len X := ite_eq_left h

theorem normState_isState : v.IsState v.normState where
  nonneg X := by
    rw [normState]
    split
    · rename_i h
      have := h.isTorsion
      exact v.len_nonneg X
    · exact le_rfl
  off := fun h => ite_eq_right h
  exact := by
    intro X Y Z f g h k
    rw [v.normState_local h, v.normState_local (h.of_monic k.monic),
      v.normState_local (h.of_epic k.epic)]
    exact v.len_exact k
  tensor := by
    intro A X h
    have := h.isTorsion
    have e : R.rk A.obj = A.rank := R.rank_iso A.iso
    rw [v.normState_local (h.tensor_left _), v.normState_local h, len_tensor, e]
  window a b := by rw [v.normState_local (v.isLocal_window ..), len_window]

theorem represents : v.evalData.Represents := by
  apply v.adequate.represents
  refine ⟨EvalData.const v.normState_isState.toIsPreState, fun _ => v.normState_isState, ?_⟩
  intro X h
  change (∫ _ : Unit, v.normState X ∂Measure.dirac ()) = _
  rw [integral_dirac, v.normState_local h]

theorem integrable_len (X : R.C) : Integrable (fun e : v.Eval => e.len X) v.law :=
  (Eval.continuous_len v X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_len (h : v.IsLocal X) :
    (∫ e : v.Eval, e.len X ∂v.law) = v.len X :=
  v.represents.integral h

theorem integral_len_eq_normState (X : R.C) :
    (∫ e : v.Eval, e.len X ∂v.law) = v.normState X := by
  rw [normState]
  split
  · exact integral_len v ‹_›
  · rename_i h
    simp only [Eval.len_off _ h, integral_zero]

namespace Eval

variable {v} (e : v.Eval)

theorem isState : v.IsState e.len := v.represents.state e

@[simp] theorem len_window (a b : ℝ) : e.len (v.window a b) = width a b :=
  e.isState.window a b

@[simp] theorem len_reduce (a b : ℝ) (X : R.C) [IsBundle X] :
    e.len (v.reduce a b X) = width a b * R.rk X := by
  rw [reduce_obj]
  calc
    _ = R.rk X * e.len (v.window a b) :=
      e.len_tensor (Bundle.of X) (v.isLocal_window ..)
    _ = _ := by rw [e.len_window, mul_comm]

end Eval
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
