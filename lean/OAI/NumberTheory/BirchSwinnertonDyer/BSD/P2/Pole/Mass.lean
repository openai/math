module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistGeometry

/-! Poles as twist unary components: mass and apartness. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Pole

instance : Mass Pole ℝ where
  mass :=
  { toFun := width
    map_zero' := width_zero
    map_add' := width_add
    monotone' := strictMono_width.monotone }

@[simp] lemma mass_eq_width (p : Pole) : mass p = p.width := rfl

instance : Apart Pole where
  apart p q := ∀ x, p x = 0 ∨ q x = 0
  symm _ _ h x := (h x).symm
  zero_left _ _ := .inl rfl

variable {p q : Pole}

lemma apart_def : apart p q ↔ ∀ x, p x = 0 ∨ q x = 0 := Iff.rfl

lemma apart_mul : apart p q ↔ p * q = 0 := by
  rw [apart_def, Pole.ext_iff]
  simp

lemma apart_abs : apart p q ↔ |p| ⊓ |q| = 0 := by
  rw [apart_def, Pole.ext_iff]
  simp [le_antisymm_iff]

lemma apart_iff (hp : 0 ≤ p) (hq : 0 ≤ q) : apart p q ↔ p ⊓ q = 0 := by
  rw [apart_abs, abs_of_nonneg hp, abs_of_nonneg hq]

end Pole

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
