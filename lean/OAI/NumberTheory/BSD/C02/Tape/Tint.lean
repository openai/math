module
public import OAI.NumberTheory.BSD.C02.Base

/-!
# Tints (colors) on the Galois slots
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open C02

/-- A tint specifies a single color at the level of some coefficient field. -/
structure Tint where
  F : NF
  g : F.Gal

namespace C02.NF

variable {K F : NF}

lemma card_gal (K : NF) : Fintype.card K.Gal = K.deg := by
  rw [← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank _ _

/-- Restriction on Galois groups. -/
def res (h : F ≤ K) : K.Gal →* F.Gal :=
  letI := (inclusion h).toAlgebra
  AlgEquiv.restrictNormalHom F

lemma res_surjective (h : F ≤ K) : Function.Surjective (res h) := by
  let := (inclusion h).toAlgebra
  exact AlgEquiv.restrictNormalHom_surjective K

lemma res_inclusion (h : F ≤ K) (g : K.Gal) (x : F) :
    inclusion h (res h g x) = g (inclusion h x) := by
  let := (inclusion h).toAlgebra
  exact g.restrictNormal_commutes F x

@[simp] lemma coe_res (h : F ≤ K) (g : K.Gal) (x : F) :
    (res h g x : ℂ) = g (inclusion h x) :=
  congrArg Subtype.val (res_inclusion h g x)

@[simp] lemma res_refl (g : K.Gal) : res le_rfl g = g := by
  ext x
  exact coe_res le_rfl g x

@[simp] lemma res_trans {F' : NF} (h' : F' ≤ F) (h : F ≤ K) (g : K.Gal) :
    res h' (res h g) = res (h'.trans h) g := by
  ext x
  rw [coe_res, coe_res, coe_res]
  rfl

lemma card_fiber_res (h : F ≤ K) (x : F.Gal) :
    Nat.card {g // res h g = x} * F.deg = K.deg := by
  classical
  rw [← card_gal, ← card_gal]
  have key (y : F.Gal) :
      Fintype.card {g // res h g = y} = Nat.card (res h).ker := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective (res_surjective h) y)
  rw [Nat.card_eq_fintype_card, key, mul_comm]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, key] using Fintype.sum_fiberwise (res h) (fun _ ↦ (1 : ℕ))

end C02.NF

namespace Tint

open NF Classical

variable (c : Tint) {K : NF}

/-- Colors matching the tint in an extension. -/
def colors (h : c.F ≤ K) : Finset K.Gal :=
  Finset.univ.filter (fun g ↦ res h g = c.g)

@[simp] lemma mem_colors (h : c.F ≤ K) (g : K.Gal) :
    g ∈ c.colors h ↔ res h g = c.g := by
  simp [colors]

lemma card_colors (h : c.F ≤ K) :
    ((c.colors h).card : ℝ) = (K.deg : ℝ) / c.F.deg := by
  rw [eq_div_iff (by exact_mod_cast c.F.deg_pos.ne')]
  norm_cast
  simpa [colors, Nat.card_eq_fintype_card, Fintype.card_subtype]
    using card_fiber_res h c.g

@[simp] lemma colors_refl : c.colors le_rfl = {c.g} := by
  ext; simp

end Tint
end OAI.NumberTheory.BSD
