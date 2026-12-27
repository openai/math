module

public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

/-- A copy of an identity pencil of a fixed positive rational aperture. -/
@[ext]
structure Marker where
  width : ℚ
  pos : 0 < width
  tag : ℕ
  deriving DecidableEq

instance : Inhabited Marker := ⟨⟨1, zero_lt_one, 0⟩⟩

namespace Marker

/-- A marker, possibly read in the opposite orientation (coefficient reversal). -/
@[ext]
structure Ori where
  marker : Marker
  rev : Bool
  deriving DecidableEq, Inhabited

def ori (a : Marker) : Ori := ⟨a, false⟩

namespace Ori

variable (a : Ori)

def flip : Ori := ⟨a.marker, !a.rev⟩

@[simp] theorem marker_flip : a.flip.marker = a.marker := rfl
@[simp] theorem rev_flip : a.flip.rev = !a.rev := rfl

@[simp]
theorem flip_flip : a.flip.flip = a := by ext <;> simp

def aperture : ℝ := a.marker.width

theorem aperture_pos : 0 < a.aperture := by
  unfold aperture
  exact_mod_cast a.marker.pos

@[simp] theorem aperture_flip : a.flip.aperture = a.aperture := rfl

/-- Aperture interval: users write `I ≤ a.span` for containment. -/
def span : NonemptyInterval ℝ := ⟨(0, a.aperture), a.aperture_pos.le⟩

@[simp] theorem span_flip : a.flip.span = a.span := rfl

@[simp] theorem fst_span : a.span.fst = 0 := rfl
@[simp] theorem snd_span : a.span.snd = a.aperture := rfl
@[simp] theorem length_span : a.span.length = a.aperture := sub_zero _

theorem le_span (I : NonemptyInterval ℝ) :
    I ≤ a.span ↔ 0 ≤ I.fst ∧ I.snd ≤ a.aperture := Iff.rfl

/-- Clip into aperture. -/
def clip (x : ℝ) : ℝ := max 0 (min a.aperture x)

theorem clip_nonneg (x : ℝ) : 0 ≤ a.clip x := le_max_left _ _
theorem clip_le (x : ℝ) : a.clip x ≤ a.aperture :=
  max_le a.aperture_pos.le (min_le_left _ _)

theorem clip_eq {x : ℝ} (h₁ : 0 ≤ x) (h₂ : x ≤ a.aperture) : a.clip x = x := by
  rw [clip, min_eq_right h₂, max_eq_right h₁]

@[simp] theorem clip_clip (x : ℝ) : a.clip (a.clip x) = a.clip x :=
  a.clip_eq (a.clip_nonneg x) (a.clip_le x)

/-- Initial interval. -/
def head (x : ℝ) : NonemptyInterval ℝ := ⟨(0, a.clip x), a.clip_nonneg x⟩

@[simp] theorem fst_head (x : ℝ) : (a.head x).fst = 0 := rfl
@[simp] theorem snd_head (x : ℝ) : (a.head x).snd = a.clip x := rfl
@[simp] theorem length_head (x : ℝ) : (a.head x).length = a.clip x := sub_zero _
theorem head_le (x : ℝ) : a.head x ≤ a.span := ⟨le_rfl, a.clip_le _⟩

/-- Interval reflected about half the aperture. -/
def flipI (I : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  (NonemptyInterval.pure a.aperture) - I

variable (I : NonemptyInterval ℝ)

@[simp] theorem fst_flipI : (a.flipI I).fst = a.aperture - I.snd := rfl
@[simp] theorem snd_flipI : (a.flipI I).snd = a.aperture - I.fst := rfl
@[simp] theorem length_flipI : (a.flipI I).length = I.length := by simp [flipI]
@[simp] theorem flipI_flipI : a.flipI (a.flipI I) = I := by ext <;> simp
@[simp] theorem flipI_flip : a.flip.flipI I = a.flipI I := rfl

theorem flipI_mono : Monotone a.flipI :=
  fun _ _ h => ⟨sub_le_sub_left h.2 _, sub_le_sub_left h.1 _⟩

@[simp] theorem flipI_span : a.flipI a.span = a.span := by ext <;> simp

@[simp] theorem flipI_le : a.flipI I ≤ a.span ↔ I ≤ a.span := by
  constructor <;> intro h <;> simpa using a.flipI_mono h

end Ori

end Marker

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
