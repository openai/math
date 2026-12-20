module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.InputDefs

/-! Normalized kernel inputs; choice at every width. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {G : QGroup}

namespace Kernel

/-- Kernel input in the normalized case (multiplier one). -/
structure Normal (T : Kernel W G) (R : Rotor W G) : Prop extends T.Input R where
  unit : T.ρ = 1

variable {T : Kernel W G} {R : Rotor W G}

lemma Normal.rank_eq (h : T.Normal R) : W.r T.obj = T.width := by
  rw [h.rank, h.unit, one_mul]

lemma Normal.len_eq (h : T.Normal R) (P : Profile G) :
    len (T.ker P) = max (T.width - P.mass) 0 := by
  rw [h.len_ker, h.unit, one_mul]

instance : Nonempty (Kernel W G) := ⟨⟨0, fun _ => ⊥, 0, 0⟩⟩

end Kernel

namespace Rotor

variable (R : Rotor W G)

def rawTape (w : ℝ) : Kernel W G :=
  Classical.epsilon fun T => T.Input R ∧ T.width = w ∧ T.ρ = 1

/-- Chosen tape of width `max w 0`. -/
@[expose] def tape (w : ℝ) : Kernel W G :=
  { R.rawTape (max w 0) with width := max w 0, ρ := 1 }

@[simp] lemma tape_width (w : ℝ) : (R.tape w).width = max w 0 := rfl
@[simp] lemma tape_ρ (w : ℝ) : (R.tape w).ρ = 1 := rfl

lemma tape_width_of_nonneg {w : ℝ} (hw : 0 ≤ w) : (R.tape w).width = w :=
  max_eq_left hw

variable [R.HasTapes]

lemma tape_normal (w : ℝ) : (R.tape w).Normal R := by
  refine ⟨?_, rfl⟩
  let T := R.rawTape (max w 0)
  obtain ⟨hi, hw, hu⟩ : T.Input R ∧ T.width = max w 0 ∧ T.ρ = 1 :=
    Classical.epsilon_spec (HasTapes.exists_tape _ (le_max_right ..))
  rw [show R.tape w = T from Kernel.ext rfl rfl hw.symm hu.symm]
  exact hi

lemma tape_input (w : ℝ) : (R.tape w).Input R := (R.tape_normal w).toInput

@[simp] lemma tape_rank (w : ℝ) : W.r (R.tape w).obj = max w 0 :=
  (R.tape_normal w).rank_eq

end Rotor
end OAI.NumberTheory.BSD.RADCOM
