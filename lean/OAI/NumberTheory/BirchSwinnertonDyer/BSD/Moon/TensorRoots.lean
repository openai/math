module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandSections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Étale local roots at a geometric point

An invertible function admits étale local N-th roots, even with specified
value at one geometric point (N invertible there). Two such roots with the
same value agree locally.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open Land CategoryTheory

variable {X : Land} {x : X.Pt} {N : ℕ}

open Polynomial AlgebraicGeometry in
private theorem lift_root_aux {R : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
    (f : X ⟶ spec R) (a : R) {z : Ω x.color}
    (hz : z ≠ 0) (hn : (N : Ω x.color) ≠ 0) (h : z ^ N = x.eval (f.resSpec a)) :
    ∃ (Y : Land) (g : Y ⟶ X) (y : spec (Ω x.color) ⟶ Y) (b : Y.Sec),
      Et g ∧ y ≫ g = x.asArrow ∧ IsUnit b ∧ b ^ N = g.res (f.resSpec a) ∧ y.eval b = z := by
  -- Standard étale algebra: T^N − a, invert derivative times T.
  let pol := Polynomial.X ^ N - C a
  let P : StandardEtalePair R :=
    { f := pol
      g := derivative pol * Polynomial.X
      monic_f := monic_X_pow_sub_C _ (by rintro rfl; simp at hn)
      cond := ⟨Polynomial.X, 0, 1, by simp⟩ }
  have hp : P.X ^ N = algebraMap R P.Ring a := by
    have h' : aeval P.X pol = 0 := P.hasMap_X.1
    simpa [pol, sub_eq_zero] using h'
  have hu : IsUnit P.X := by
    have h' : IsUnit (aeval P.X (derivative pol * Polynomial.X)) := P.hasMap_X.2
    rw [map_mul, aeval_X] at h'
    exact isUnit_of_dvd_unit (dvd_mul_left _ _) h'
  let := (x.asArrow ≫ f).ring.toAlgebra
  have hm : P.HasMap z := by
    refine ⟨show aeval z pol = 0 from ?_,
      show IsUnit (aeval z (derivative pol * Polynomial.X)) from ?_⟩
    · have h' : z ^ N = algebraMap _ _ a := h.trans (eval_resSpec _ _ _)
      simp [pol, h']
    · simp [pol, derivative_X_pow, hn, hz]
  have : Countable P.Ring := countable_of_finiteType (algebraMap R P.Ring)
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsNoetherianRing P.Ring := Algebra.FiniteType.isNoetherianRing R _
  let q := specMap (algebraMap R P.Ring)
  have hq : Et q := by
    unfold q Et
    rw [specMap_scm, HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr (inferInstance : Algebra.Etale R P.Ring)
  let t := specMap (P.lift z hm).toRingHom
  have ht : t ≫ q = x.asArrow ≫ f := by
    apply ext_ring
    unfold t q
    rw [comp_ring, specMap_ring, specMap_ring]
    ext a'
    exact (P.lift z hm).commutes a'
  -- Base-change to X.
  obtain ⟨Y, i, g, s⟩ := hq.ft.pb f
  obtain ⟨y, hi, hg⟩ := s.exists_lift _ _ ht
  refine ⟨Y, g, y, i.resSpec P.X, hq.bc s, hg, hu.map _, ?_, ?_⟩
  · rw [← map_pow, hp, ← resSpec_comp_specMap, s.w, comp_resSpec]
  · rw [eval_resSpec, hi]
    unfold t
    rw [specMap_ring]
    exact P.lift_X z hm

/-- Étale local unit root with specified value, over residue characteristic not dividing N.
Here `y` is returned in Arrow form; the geometric point `⟨x.color, y⟩` maps to x. -/
theorem lift_root {a : X.Sec} {z : Ω x.color}
    (hz : z ≠ 0) (hn : (N : Ω x.color) ≠ 0) (h : z ^ N = x.eval a) :
    ∃ (Y : Land) (g : Y ⟶ X) (y : spec (Ω x.color) ⟶ Y) (b : Y.Sec),
      Et g ∧ y ≫ g = x.asArrow ∧ IsUnit b ∧ b ^ N = g.res a ∧ y.eval b = z := by
  have : Countable (Polynomial ℤ) := countable_of_finiteType (algebraMap ℤ _)
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  let f := toSpec (Polynomial.aeval (R := ℤ) a).toRingHom
  have e : f.resSpec Polynomial.X = a := by simp [f]
  rw [← e]
  exact lift_root_aux _ _ hz hn (by rwa [e])

theorem invert_section {a : X.Sec} (ha : x.eval a ≠ 0) :
    ∃ (Y : Land) (g : Y ⟶ X) (y : Y.Pt), Et g ∧ g y = x ∧ IsUnit (g.res a) := by
  obtain ⟨Y,g,y,b,hg,hy,hb,e,_⟩ := lift_root ha (by simp) (pow_one _)
  rw [pow_one] at e
  exact ⟨Y,g,⟨x.color,y⟩,hg,congrArg (Pt.mk x.color) hy,e ▸ hb⟩

/-- Two roots taking the same nonzero value at x agree locally there,
provided N is invertible there. -/
theorem eq_root {a b : X.Sec} (hn : (N : Ω x.color) ≠ 0)
    (h : a ^ N = b ^ N) (ha : x.eval a ≠ 0) (he : x.eval a = x.eval b) :
    ∃ (Y : Land) (g : Y ⟶ X) (y : Y.Pt), Et g ∧ g y = x ∧ g.res a = g.res b := by
  let c := ∑ i ∈ Finset.range N, a ^ i * b ^ (N - 1 - i)
  have hc : x.eval c ≠ 0 := by simp [c, ← he, geom_sum₂_self, ha, hn]
  obtain ⟨Y,g,y,hg,hy,hu⟩ := invert_section hc
  refine ⟨Y,g,y,hg,hy,sub_eq_zero.mp (hu.mul_left_cancel ?_)⟩
  rw [← map_sub, ← map_mul, geom_sum₂_mul, h, sub_self, map_zero, mul_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
