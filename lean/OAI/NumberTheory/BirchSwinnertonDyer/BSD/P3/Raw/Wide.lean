module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Rotate


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common P4
open _root_.CategoryTheory CategoryTheory Limits

namespace Sheet

variable {C : Context}

/-! Wiring -/

open SharedCat

/-- Wiring of arbitrary discrete coefficients at a sheet. -/
@[instance_reducible] def W (D : Sheet C) : ModuleCat.{0} ℤ ⥤ Curr C := (motor C).W D

instance (D : Sheet C) : D.W.Additive := (motor C).additive D
instance (D : Sheet C) : PreservesFiniteLimits D.W := (motor C).finiteLimits D
instance (D : Sheet C) : D.W.IsLeftAdjoint := (motor C).leftAdjoint D

/-- Wiring in Book. -/
abbrev PW (D : Sheet C) := D.W ⋙ Pro.const

section
variable {D E F : Sheet C} {i : ℝ}

/-- Inclusion of wirings. -/
def inc (d : D ≤ E) : D.W ⟶ E.W := (motor C).inc d

abbrev pinc (d : D ≤ E) : D.PW ⟶ E.PW := Functor.whiskerRight (inc d) _

@[simp] lemma inc_refl (D : Sheet C) : inc (le_refl D) = 𝟙 _ :=
  (motor C).inc_refl D

@[reassoc (attr := simp)] lemma inc_inc (d : D ≤ E) (e : E ≤ F) :
    inc d ≫ inc e = inc (d.trans e) :=
  (motor C).inc_inc d e

lemma Split.W (h : Split i D E F) : P2.Box.IsSum (inc h.left) (inc h.right) :=
  (motor C).split h

lemma Split.PW (h : Split i D E F) : P2.Box.IsSum (pinc h.left) (pinc h.right) :=
  h.W.post ((Functor.whiskeringRight ..).obj Pro.const)

end

/-! Wide systems -/

/-- Scalar wide system, at finite coefficients. -/
@[instance_reducible] def wide (D : Sheet C) (a : Spokes) (M : FAb) :
    Wide (Place ℚ) (Curr C) :=
  (motor C).wide D a M

variable (D E : Sheet C) (a b : Spokes) {M N : FAb}

/-- Change of coefficients. -/
def coeff (f : M ⟶ N) : D.wide a M ⟶ D.wide a N :=
  (motor C).coeff D a f

lemma coeff_fits (f : M ⟶ N) : (D.coeff a f).Fits 1 :=
  (motor C).coeff_fits D a f

@[simp] lemma coeff_id (M) : D.coeff a (𝟙 M) = 𝟙 _ :=
  (motor C).coeff_id D a M

@[reassoc (attr := simp)] lemma coeff_comp {K} (f : K ⟶ M) (g : M ⟶ N) :
    D.coeff a (f ≫ g) = D.coeff a f ≫ D.coeff a g :=
  (motor C).coeff_comp D a f g

lemma coeff_add (f g : M ⟶ N) : D.coeff a (f + g) = D.coeff a f + D.coeff a g :=
  (motor C).coeff_add D a f g

/-- Scalar restriction, for valid stars with a ≤ b and D ≤ E. -/
def shift (M : FAb) : D.wide a M ⟶ E.wide b M :=
  (motor C).shift D E a b M

@[reassoc] lemma coeff_shift (f : M ⟶ N) :
    D.coeff a f ≫ D.shift E a b N = D.shift E a b M ≫ E.coeff b f :=
  (motor C).coeff_shift D E a b f

@[simp] lemma wide_ceil (M) : (D.wide a M).ceil = (D.ribbon a).ceil C :=
  (motor C).ceil D a M
@[simp] lemma wide_floor (M) : (D.wide a M).floor = (D.ribbon a).floor C :=
  (motor C).floor D a M

lemma wide_high (M) (o) : (D.wide a M).High o ↔ (D.ribbon a).ceil C ≤ Wide.deg o := by
  rw [← D.wide_ceil a M]
lemma wide_low (M) (o) : (D.wide a M).Low o ↔ Wide.deg o ≤ (D.ribbon a).floor C := by
  rw [← D.wide_floor a M]

lemma high (M) {B} (h : ∀ i, a.Leaf i → D.width i ≤ B)
    (o) (ho : clearance a B ≤ Wide.deg o + D.width a.root) :
    (D.wide a M).High o :=
  (D.wide_high a M o).mpr (le_of_add_le_add_right ((D.ceil_le h).trans ho))

end Sheet

/-! Laws of scalar restriction. -/

variable {C : Context} {D E F : Sheet C} {a b c : Spokes}

lemma Sheet.shift_refl (D : Sheet C) (h : Valid C a) (M) :
    D.shift D a a M = 𝟙 _ :=
  (motor C).shift_refl D h M

namespace Pass

lemma fits (h : Pass D E a b) (M) :
    (D.shift E a b M).Fits (a.shiftFee b) :=
  (motor C).fits h M

@[reassoc] lemma shift_shift (h : Pass D E a b) (k : Pass E F b c) (M) :
    D.shift E a b M ≫ E.shift F b c M = D.shift F a c M :=
  (motor C).shift_shift h k M

lemma integral (h : Pass D E a b) (M) : (D.shift E a b M).Integral ∅ := by
  intro v _
  exact (h.fits M v).allows (by simp [Stars.Aster.shiftFee,Wide.Toll.edge])

lemma strict (h : Pass D E a b) (hr : a.root = b.root) (M) :
    (D.shift E a b M).Fits 1 :=
  Stars.Aster.shiftFee_same hr ▸ h.fits M

end Pass

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
