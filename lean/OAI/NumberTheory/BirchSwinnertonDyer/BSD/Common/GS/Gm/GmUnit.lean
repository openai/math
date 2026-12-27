module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine

/-!
# `Gm.unit`: transporting points of Gm to units for multiplicative notation
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {a : R →+* S} {b : R →+* T}

/-- Identify points of Gm with units. -/
def unit : (Gm R).pt a ≃ Sˣ := Additive.toMul

lemma ext_val {x y : (Gm R).pt a} (h : (unit x).val = (unit y).val) : x = y :=
  unit.injective (Units.ext h)

variable (x y : (Gm R).pt a)

@[simp] lemma unit_zero : unit (a := a) 0 = 1 := rfl
@[simp] lemma unit_add : unit (x + y) = unit x * unit y := rfl
@[simp] lemma unit_neg : unit (-x) = (unit x)⁻¹ := rfl
@[simp] lemma unit_sub : unit (x - y) = unit x / unit y := rfl
@[simp] lemma unit_nsmul (n : ℕ) : unit (n • x) = unit x ^ n := rfl
@[simp] lemma unit_zsmul (n : ℤ) : unit (n • x) = unit x ^ n := rfl

@[simp] lemma unit_sum {ι : Type*} (s : Finset ι) (x : ι → (Gm R).pt a) :
    unit (∑ i ∈ s, x i) = ∏ i ∈ s, unit (x i) := by
  classical
  induction s using Finset.induction_on <;> simp_all

@[simp] lemma unit_map (f : S →+* T) (h : f.comp a = b) :
    unit ((Gm R).map f h x) = Units.map f.toMonoidHom (unit x) := rfl

variable [Algebra R S] [Algebra R T]

@[simp] lemma unit_mapPts (x : (Gm R).pts S) (f : S →ₐ[R] T) :
    unit ((Gm R).mapPts f x) = Units.map f.toMonoidHom (unit x) := rfl

@[simp] lemma unit_galois (x : (Gm R).pts S) (σ : S ≃ₐ[R] S) :
    unit (σ • x) = Units.map σ.toMonoidHom (unit x) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm
