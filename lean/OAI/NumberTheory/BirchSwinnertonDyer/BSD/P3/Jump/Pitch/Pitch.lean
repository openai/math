module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Stereo

/-!
# Pitch API

Mirrors the interval helpers in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker`. Also provides compatibility
equalities: e.g., `a.span` is definitionally the same interval, whether
computed at a marker orientation or on its coercion to pitch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Pitch

open Marker

section
variable (u : Ori)
@[simp] theorem aperture_coe : (u : Pitch).aperture = u.aperture := rfl
@[simp] theorem span_coe : (u : Pitch).span = u.span := rfl
@[simp] theorem clip_coe : (u : Pitch).clip = u.clip := rfl
@[simp] theorem head_coe : (u : Pitch).head = u.head := rfl
@[simp] theorem flipI_coe : (u : Pitch).flipI = u.flipI := rfl
end

variable (a : Pitch)

@[simp] theorem fst_span : a.span.fst = 0 := rfl
@[simp] theorem snd_span : a.span.snd = a.aperture := rfl
@[simp] theorem length_span : a.span.length = a.aperture := sub_zero _

theorem le_span (I : NonemptyInterval ℝ) :
    I ≤ a.span ↔ 0 ≤ I.fst ∧ I.snd ≤ a.aperture := Iff.rfl

theorem clip_nonneg (x : ℝ) : 0 ≤ a.clip x := le_max_left _ _
theorem clip_le (x : ℝ) : a.clip x ≤ a.aperture :=
  max_le a.aperture_pos.le (min_le_left _ _)

theorem clip_eq {x : ℝ} (h₁ : 0 ≤ x) (h₂ : x ≤ a.aperture) : a.clip x = x := by
  rw [clip, min_eq_right h₂, max_eq_right h₁]

@[simp] theorem clip_clip (x : ℝ) : a.clip (a.clip x) = a.clip x :=
  a.clip_eq (a.clip_nonneg x) (a.clip_le x)

@[simp] theorem fst_head (x : ℝ) : (a.head x).fst = 0 := rfl
@[simp] theorem snd_head (x : ℝ) : (a.head x).snd = a.clip x := rfl
@[simp] theorem length_head (x : ℝ) : (a.head x).length = a.clip x := sub_zero _
theorem head_le (x : ℝ) : a.head x ≤ a.span := ⟨le_rfl, a.clip_le _⟩

variable (I : NonemptyInterval ℝ)

@[simp] theorem fst_flipI : (a.flipI I).fst = a.aperture - I.snd := rfl
@[simp] theorem snd_flipI : (a.flipI I).snd = a.aperture - I.fst := rfl
@[simp] theorem length_flipI : (a.flipI I).length = I.length := by simp [flipI]
@[simp] theorem flipI_flipI : a.flipI (a.flipI I) = I := by ext <;> simp
theorem flipI_mono : Monotone a.flipI :=
  fun _ _ h => ⟨sub_le_sub_left h.2 _, sub_le_sub_left h.1 _⟩

@[simp] theorem flipI_span : a.flipI a.span = a.span := by ext <;> simp

@[simp] theorem flipI_le : a.flipI I ≤ a.span ↔ I ≤ a.span := by
  constructor <;> intro h <;> simpa using a.flipI_mono h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Pitch
