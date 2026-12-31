module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.GoodOfStrips

/-!
# Binary flag-product criterion

This records the alternative "star tensor" criterion in Specialization is
indeed equivalent to asking for the tensor identity amb:flagproduct even
just for two binary flags of equal width (in presence of subdivision, length
and arrow compatibility).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith} {v : R.Place} (s : Specialization v)

open Place

/-- Binary instance of amb:flagproduct. The flag on A has scores b-h and b,
upper-level cut X. Its lattice is the strip on this window. Similarly for B.
The tensor flag has scores b+d-2h, b+d-h, b+d; by inspection of its two-by-two
grid, its nontrivial cuts are the cross and rectangle as shown. So its lattice
according to the specialization rule is the right side. We allow trivial
steps (redundant with shorter flags by subdivision). -/
def BinaryProduct : Prop :=
  ∀ (b d h : ℝ), 0 ≤ h → ∀ (A B : R.Bundle) (X : A.Cut) (Y : B.Cut),
    (s.strip (b-h) b A X).tensor (s.strip (d-h) d B Y) =
      s.strip (b+d-h-h) (b+d-h) (A.tensor B)
        (X.tensor ⊤ ⊔ (⊤ : A.Cut).tensor Y) ⊔
      s.strip (b+d-h-h) (b+d) (A.tensor B) (X.tensor Y)

/-- The binary criterion alongside the elementary conditions of amb:ambient
(length; inclusions via arrows; subdivision in the strip formulation). -/
structure BinaryConditions : Prop where
  len : ∀ a b (A : R.Bundle) (X : A.Cut),
    v.len (s.sp a b A X).obj = width a b * R.rank X.obj
  push : ∀ a b (A B : R.Bundle) {X : A.Cut} {Y : B.Cut} (f : Mor A.obj B.obj),
    (A.map B f).push X ≤ Y → ((v.reduce a b).map f).push (s.sp a b A X) ≤ s.sp a b B Y
  inf : ∀ {a b c}, a ≤ b → b ≤ c → ∀ (A : R.Bundle) (X : A.Cut),
    s.strip a c A X ⊓ v.scalarLat A b = s.strip a b A X
  sup : ∀ {a b c}, a ≤ b → b ≤ c → ∀ (A : R.Bundle) (X : A.Cut),
    s.strip a c A X ⊔ v.scalarLat A b = s.strip b c A X
  product : s.BinaryProduct

theorem good_of_binary (h : s.BinaryConditions) : s.Good := by
  apply s.good_of_strips h.len h.push h.inf h.sup
  intro b d r hr A B X Y
  rw [h.product b d r hr, ← h.sup (sub_le_self _ hr) (sub_le_self (b+d) hr)]
  exact sup_le (le_sup_of_le_right (s.strip_upper _ _ _ _)) le_sup_left

section
variable [s.Good]

private theorem glue {L : Type} [Lattice L] [IsModularLattice L] {x m y z : L}
    (h : x ≤ y ⊔ z)
    (low : x ⊓ m = y)
    (high : x ⊔ m = z ⊔ m)
    (compat : z ⊓ m ≤ y) :
    x = y ⊔ z := by
  refine h.antisymm ?_
  have k : y ⊔ z ≤ x ⊔ m := by
    refine sup_le ((low ▸ inf_le_left : y ≤ x).trans le_sup_left) ?_
    rw [high]
    exact le_sup_left
  rw [← inf_eq_right.mpr k, sup_inf_assoc_of_le _ h, inf_comm m,
      sup_inf_assoc_of_le _ (low ▸ inf_le_right : y ≤ m), sup_eq_left.mpr compat, ← low]
  exact sup_le le_rfl inf_le_left

private theorem binary_zero {h : ℝ} (hh : 0 ≤ h) (A B : R.Bundle) (X : A.Cut) (Y : B.Cut) :
    (s.strip 0 h A X).tensor (s.strip 0 h B Y) =
      s.strip 0 h (A.tensor B) (X.tensor ⊤ ⊔ (⊤ : A.Cut).tensor Y) ⊔
      s.strip 0 (h+h) (A.tensor B) (X.tensor Y) := by
  have l := s.strip_nonneg hh B Y
  have u := s.strip_upper 0 h B Y
  have h₂ : h ≤ h + h := le_add_of_nonneg_right hh
  apply glue (m := v.scalarLat _ h)
  · rw [s.strip_cross, ← s.zero_tensor_strip, ← s.strip_tensor_zero]
    have lower (C : R.Bundle) (Z : C.Cut) :
        s.strip 0 h C Z = s.strip (-h) h C Z ⊔ 0 := by
      rw [← v.scalarLat_zero, s.strip_sup_scalar (neg_nonpos.mpr hh) hh]
    rw [lower A X, Lat.sup_tensor]
    refine sup_le ?_ (le_sup_right.trans le_sup_left)
    rw [lower B Y, Lat.tensor_sup]
    refine sup_le (le_sup_of_le_right ?_) (le_sup_of_le_left (le_sup_of_le_left
      (Lat.tensor_mono le_sup_left le_rfl)))
    simpa using s.strip_tensor_strip h h (h+h) A B X Y
  · rw [s.inf_tensor_strip hh A X l u, s.zero_tensor_strip, s.strip_tensor_zero, s.strip_cross]
  · rw [s.sup_tensor_strip hh A X l u, s.zero_tensor_strip, s.strip_tensor_zero,
      ← s.strip_rect, s.shift_strip, s.strip_sup_scalar hh h₂, zero_add]
  · rw [s.strip_inf_scalar hh h₂]
    exact s.monotone_strip _ _ _ ((Sb.tensor_mono le_rfl le_top).trans le_sup_left)

theorem binaryProduct : s.BinaryProduct := by
  intro b d h hh A B X Y
  have lower (c : ℝ) (C : R.Bundle) (Z : C.Cut) :
      s.strip (c-h) c C Z = BT.shift (s.strip 0 h C Z) (c-h) := by
    rw [s.shift_strip, zero_add, add_sub_cancel]
  rw [lower b, lower d, Lat.shift_tensor, Lat.tensor_shift, shift_shift,
    s.binary_zero hh, shift_sup, s.shift_strip, s.shift_strip]
  ring_nf

end

theorem good_iff_binary : s.Good ↔ s.BinaryConditions :=
  ⟨fun h => ⟨h.len_sp', h.push_sp_le', s.strip_inf_scalar, s.strip_sup_scalar,
    s.binaryProduct⟩, s.good_of_binary⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
