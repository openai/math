module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Residue
public import Mathlib.RingTheory.Henselian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt.AdicLocal

/-!
# Elementary Hensel and roots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open IsLocalRing Polynomial

variable {R : Type*} [CommRing R]

section Complete

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

/-- Hensel for integers of a complete nonarchimedean field. -/
scoped instance [CompleteSpace F] : HenselianLocalRing (LocalInt F) where
  is_henselian f hm x hx hd := by
    let I := Ideal.span ({f.eval x} : Set (LocalInt F))
    have : IsAdicComplete I (LocalInt F) :=
      LocalInt.isAdicComplete _ (LocalInt.mem_maximalIdeal_iff.mp hx)
    obtain ⟨y, hy, hy'⟩ := HenselianRing.is_henselian (I := I) f hm x
      (Ideal.mem_span_singleton_self _) (hd.map _)
    exact ⟨y, hy, (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)) hy'⟩

end Complete

section Local
variable {K : Type*} [Field K]

lemma unit_iff_of_local [IsLocalRing R] (ρ : R →+* K) (hs : Function.Surjective ρ)
    (x : R) : IsUnit x ↔ ρ x ≠ 0 := by
  rw [← notMem_maximalIdeal, ← ker_eq_maximalIdeal ρ hs]
  rfl

lemma simple_lift [HenselianLocalRing R] (ρ : R →+* K) (hs : Function.Surjective ρ)
    (f : R[X]) (hf : f.Monic) (a : K) (ha : (f.map ρ).eval a = 0)
    (hd : (derivative (f.map ρ)).eval a ≠ 0) :
    ∃ x, ρ x = a ∧ f.eval x = 0 := by
  obtain ⟨x,rfl⟩ := hs a
  rw [derivative_map, eval_map_apply] at hd
  rw [eval_map_apply] at ha
  obtain ⟨y,hy,hy'⟩ := HenselianLocalRing.is_henselian f hf x
    (by rw [← ker_eq_maximalIdeal ρ hs]; exact ha) ((unit_iff_of_local ρ hs _).mpr hd)
  rw [← ker_eq_maximalIdeal ρ hs, RingHom.mem_ker, map_sub, sub_eq_zero] at hy'
  exact ⟨y, hy', hy⟩

lemma simple_unique [IsLocalRing R] (ρ : R →+* K) (hs : Function.Surjective ρ)
    (f : R[X]) {x y : R} (hd : (derivative (f.map ρ)).eval (ρ x) ≠ 0)
    (he : ρ x = ρ y) (hx : f.eval x = 0) (hy : f.eval y = 0) : x = y := by
  rw [derivative_map, eval_map_apply] at hd
  refine eq_of_eval_eq_zero_of_not_isUnit_sub hx hy ?_ ((unit_iff_of_local ρ hs _).mpr hd)
  rw [unit_iff_of_local ρ hs, map_sub, he, sub_self]
  exact not_not.mpr rfl

lemma root_lift [HenselianLocalRing R] (ρ : R →+* K) (hs : Function.Surjective ρ)
    (x : R) {a : K} (ha : a ≠ 0) {m : ℕ} (hm : (m : K) ≠ 0)
    (h : a ^ m = ρ x) :
    ∃ y, ρ y = a ∧ y ^ m = x := by
  have : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨y,hy,hy'⟩ := simple_lift ρ hs (X^m - C x) (monic_X_pow_sub_C x this)
    a (by simp [h]) (by simpa [derivative_X_pow] using mul_ne_zero hm (pow_ne_zero (m-1) ha))
  exact ⟨y, hy, by simpa [sub_eq_zero] using hy'⟩

lemma root_unique [IsLocalRing R] (ρ : R →+* K) (hs : Function.Surjective ρ)
    {m : ℕ} (hm : (m : K) ≠ 0) {x y : R} (ha : ρ x ≠ 0)
    (he : ρ x = ρ y) (h : x^m = y^m) : x = y :=
  simple_unique ρ hs (X^m - C (y^m))
    (by simpa [derivative_X_pow, derivative_pow] using mul_ne_zero hm (pow_ne_zero (m-1) ha))
    he (by simp [h]) (by simp)

end Local

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

lemma Red.root [CompleteSpace F] {m : ℕ} {a : Res F} {x : F}
    (h : Red x (a ^ m)) (hm : (m : Res F) ≠ 0) (ha : a ≠ 0) :
    ∃ y : F, Red y a ∧ y^m = x := by
  obtain ⟨y,hy,hy'⟩ := root_lift (redHom F) (redHom_surjective F)
    ⟨x,h.le⟩ ha hm (h.eq.symm.trans (red_def _ _))
  exact ⟨y, hy ▸ red_int y, congrArg Subtype.val hy'⟩

lemma Red.root_unique {m : ℕ} {a : Res F} {x y : F}
    (h : Red x a) (g : Red y a) (ha : a ≠ 0) (hm : (m : Res F) ≠ 0)
    (he : x^m = y^m) : x = y := by
  let x' : LocalInt F := ⟨x,h.le⟩
  let y' : LocalInt F := ⟨y,g.le⟩
  have hx : redHom F x' = a := (red_coe _).symm.trans h.eq
  have hy : redHom F y' = a := (red_coe _).symm.trans g.eq
  exact congrArg Subtype.val (Geo.root_unique (redHom F) (redHom_surjective F) hm
    (hx.symm ▸ ha) (hx.trans hy.symm) (Subtype.ext he))

lemma Red.primitiveRoot {m : ℕ} {a : Res F} {x : F} (h : Red x a)
    (hm : (m : Res F) ≠ 0) (hx : IsPrimitiveRoot x m) : IsPrimitiveRoot a m where
  pow_eq_one := (h.pow m).unique Red.one hx.pow_eq_one
  dvd_of_pow_eq_one l hl := hx.dvd_of_pow_eq_one l <|
    (show Red (x^l) 1 from hl ▸ h.pow l).root_unique Red.one one_ne_zero hm
      (by rw [← pow_mul, mul_comm, pow_mul, hx.pow_eq_one, one_pow, one_pow])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
