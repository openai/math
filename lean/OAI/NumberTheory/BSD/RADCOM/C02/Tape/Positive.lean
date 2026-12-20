module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Positive lattice

Elementary algebraic structure needed from the positive-lattice model
to write the distance and realize the model.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Tape

/-- Positive lattice data (preordered). -/
class PosLat (L : Type*) extends Preorder L, OrderBot L, Max L, Min L where
  /-- Rate. -/
  rate (L) : ℝ
  /-- Length (colength in the ambient module). -/
  len : L → ℝ
  /-- Shift; used only for nonnegative times. -/
  shift : L → ℝ → L

namespace PosLat

variable {L : Type*} [PosLat L]

/-- Equivalence (not collapsing zero distance yet). -/
abbrev Same (x y : L) := AntisymmRel (· ≤ ·) x y

/-- Directed gap. -/
def gap (x y : L) := len x - len (x ⊓ y)

/-- Gap area. -/
def area (x y : L) := ∫ t in Set.Ioi (0 : ℝ), gap x (shift y t)

/-- Model squared distance. -/
def d2 (x y : L) := 2 * (area x y + area y x)

/-- Axioms of the preordered positive lattice. -/
class Laws (L : Type*) [PosLat L] : Prop where
  sup_le_iff (x y z : L) : x ⊔ y ≤ z ↔ x ≤ z ∧ y ≤ z
  le_inf_iff (x y z : L) : x ≤ y ⊓ z ↔ x ≤ y ∧ x ≤ z
  shift_zero (x : L) : Same (shift x 0) x
  shift_shift (x : L) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Same (shift (shift x s) t) (shift x (s+t))
  le_shift (x : L) {s : ℝ} (hs : 0 ≤ s) : x ≤ shift x s
  shift_mono {x y : L} (h : x ≤ y) {s : ℝ} (hs : 0 ≤ s) : shift x s ≤ shift y s
  shift_inf (x y : L) {s : ℝ} (hs : 0 ≤ s) :
    Same (shift (x ⊓ y) s) (shift x s ⊓ shift y s)
  bd (x : L) : ∃ s : ℝ, 0 ≤ s ∧ x ≤ shift ⊥ s
  len_bot : len (⊥ : L) = 0
  len_mono : Monotone (len (L := L))
  len_inf_add_sup (x y : L) : len (x ⊓ y) + len (x ⊔ y) = len x + len y
  len_shift (x : L) {s : ℝ} (hs : 0 ≤ s) : len (shift x s) = len x + s * rate L

export Laws (shift_zero shift_shift le_shift shift_mono shift_inf bd len_bot len_mono
  len_inf_add_sup len_shift)

end PosLat
end OAI.NumberTheory.BSD.RADCOM.Tape
