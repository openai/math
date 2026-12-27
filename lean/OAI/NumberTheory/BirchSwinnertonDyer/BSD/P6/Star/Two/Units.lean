module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Square
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.Algebra

/-! Square classes of units in a number field. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two
open NumberField

variable {K : Type} [Field K]

/-- Send units of the ring of integers (written additively) to square classes in K. -/
def unitClass : Additive (𝓞 K)ˣ →+ Sq K :=
  (Sq.mk K).comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom).toAdditive

lemma unitClass_apply (u : Additive (𝓞 K)ˣ) : unitClass u = sc (u.toMul : K) :=
  (sc_unit (Units.map (algebraMap (𝓞 K) K).toMonoidHom u.toMul)).symm

lemma unitClass_ker (u : Additive (𝓞 K)ˣ) :
    unitClass u = 0 ↔ ∃ z, (2 : ℕ) • z = u := by
  refine ⟨?_, by rintro ⟨z, rfl⟩; rw [map_nsmul, Sq.two_nsmul]⟩
  rw [unitClass_apply, sc_eq_zero, isSquare_iff_exists_sq]
  rintro ⟨x, hx⟩
  have hi : IsIntegral ℤ (x ^ 2) := hx ▸ (u.toMul : 𝓞 K).property
  let z : 𝓞 K := ⟨x, hi.of_pow (by decide)⟩
  have e : (u.toMul : 𝓞 K) = z ^ 2 := Subtype.ext hx
  have h : IsUnit (z ^ 2) := e ▸ u.toMul.isUnit
  have hz : IsUnit z := (IsUnit.mul_iff.mp (sq z ▸ h)).1
  exact ⟨.ofMul hz.unit, Additive.toMul.injective (Units.ext e.symm)⟩

open InfinitePlace

lemma unitClass_card (K : Type) [Field K] [NumberField K] :
    Nat.card (unitClass (K := K)).range = 2 ^ (nrRealPlaces K + nrComplexPlaces K) := by
  have tors : Nat.card (Common.ntors (Additive (𝓞 K)ˣ) 2) = 2 := by
    have eq : ((Common.ntors (Additive (𝓞 K)ˣ) 2) : Set (Additive (𝓞 K)ˣ)) = {0, .ofMul (-1)} := by
      ext u
      change u.toMul ^ 2 = 1 ↔ u.toMul = 1 ∨ u.toMul = -1
      apply Iff.trans (Units.ext_iff.trans sq_eq_one_iff)
      simp only [Units.ext_iff]; rfl
    have ne : (0 : Additive (𝓞 K)ˣ) ≠ .ofMul (-1) := by
      change (1 : (𝓞 K)ˣ) ≠ -1
      norm_num [Units.ext_iff]
    have e := Nat.card_coe_set_eq ((Common.ntors (Additive (𝓞 K)ˣ) 2) : Set (Additive (𝓞 K)ˣ))
    exact e.trans (by rw [eq, Set.ncard_pair ne])
  have h := P3.Spanning.card_ModPow ⟨2, Nat.prime_two⟩ 1 (Additive (𝓞 K)ˣ)
  simp only [Common.ModPow, pow_one] at h
  have eq : (unitClass (K := K)).ker = (nsmulAddMonoidHom 2).range :=
    AddSubgroup.ext unitClass_ker
  rw [← AddSubgroup.index_ker, eq, AddSubgroup.index, h, tors, ← pow_succ,
    NumberField.Units.finrank_eq, NumberField.Units.rank, Nat.sub_add_cancel Fintype.card_pos,
    card_eq_nrRealPlaces_add_nrComplexPlaces]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two
