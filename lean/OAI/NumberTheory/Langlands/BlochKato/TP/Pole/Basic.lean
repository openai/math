module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Anchor
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Pole lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable (K) in
/-- Pole: pin and anchor coordinates. -/
abbrev Pole := Pin × Anchor K

namespace Pole

variable (K) in
/-- Pins alone. -/
def pin : Pin →ₗ[ℝ] Pole K := LinearMap.inl _ _ _

/-- Anchors alone. -/
def anchor : Anchor K →ₗ[ℝ] Pole K := LinearMap.inr _ _ _

/-- Total width. -/
def width : Pole K →ₗ[ℝ] ℝ := Pin.width.coprod Anchor.width

lemma width_eq (d : Pole K) : width d = Pin.width d.1 + Anchor.width d.2 := rfl

lemma width_mono : Monotone (width (K := K)) :=
  fun _ _ h ↦ add_le_add (Pin.width_mono h.1) (Anchor.width_mono h.2)

lemma width_nonneg {d : Pole K} (h : 0 ≤ d) : 0 ≤ width d :=
  add_nonneg (Pin.width_nonneg h.1) (Anchor.width_nonneg h.2)

variable (p q : Pin) (a b : Anchor K)

@[simp] lemma pin_fst : (pin K p).1 = p := rfl
@[simp] lemma pin_snd : (pin K p).2 = 0 := rfl
@[simp] lemma anchor_fst : (anchor a).1 = 0 := rfl
@[simp] lemma anchor_snd : (anchor a).2 = a := rfl
@[simp] lemma width_pin : width (pin K p) = Pin.width p := by simp [width_eq]
@[simp] lemma width_anchor : width (anchor a) = Anchor.width a := by simp [width_eq]

@[simp] lemma pin_le_pin : pin K p ≤ pin K q ↔ p ≤ q := and_iff_left le_rfl
@[simp] lemma anchor_le_anchor : anchor a ≤ anchor b ↔ a ≤ b := and_iff_right le_rfl
@[simp] lemma pin_nonneg : 0 ≤ pin K p ↔ 0 ≤ p := and_iff_left le_rfl
@[simp] lemma anchor_nonneg : 0 ≤ anchor a ↔ 0 ≤ a := and_iff_right le_rfl

@[simp] lemma pin_sup : pin K (p ⊔ q) = pin K p ⊔ pin K q := Prod.ext rfl (sup_idem _).symm
@[simp] lemma pin_inf : pin K (p ⊓ q) = pin K p ⊓ pin K q := Prod.ext rfl (inf_idem _).symm
@[simp] lemma anchor_sup : anchor (a ⊔ b) = anchor a ⊔ anchor b := Prod.ext (sup_idem _).symm rfl
@[simp] lemma anchor_inf : anchor (a ⊓ b) = anchor a ⊓ anchor b := Prod.ext (inf_idem _).symm rfl

lemma pin_add_anchor : pin K p + anchor a = (p, a) := Prod.ext (add_zero _) (zero_add _)

end Pole

end OAI.NumberTheory.Langlands.BlochKato.TP
