module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Chart
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# Edge of deformation diagram
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence AG PeriodBounds.MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} (W : AffineChart E) (z : ι → W.A) (b : Finset ι) (rate : ι → ℕ)

open Transport

variable {W z b rate} {S : AffineChart E} {κ : Type}
  (D : Delta W z b rate) (σ : Hom S.H D.R.H)
  (V : AffineChart.Away W (∏ i ∈ b, z i))

open Tangent

-- Adapted from Transport.BoundaryPair.smooth_X
section
attribute [local instance] Polynomial.algebra
open Polynomial in
lemma Charted.smooth_t [Finite ι] {y : Option ι → W.A}
    (c : Charted E y) :
    (eval₂RingHom (algebraMap ℚ W.A) (y none)).Smooth := by
  have : Algebra.FormallyEtale ℚ E := .of_isSeparable ..
  have : Algebra.FinitePresentation ℚ E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale ℚ E := .mk
  let M := MvPolynomial ι E
  have : Algebra.Smooth E M := .mk
  let f := algebraMap ℚ[X] M[X]
  have sf := RingHom.Smooth.isStableUnderBaseChange ℚ M ℚ[X] M[X]
    (RingHom.smooth_algebraMap.mpr (.comp ℚ E M))
  let g := (MvPolynomial.optionEquivLeft E ι).symm
  have sg := RingHom.Smooth.of_bijective
    (R := M[X]) (S := MvPolynomial (Option ι) E)
    (f := g.toAlgHom.toRingHom) g.bijective
  let h := (MvPolynomial.aeval (R := E) y).toRingHom
  have sh : h.Smooth := by
    let := h.toAlgebra
    have : Algebra.Etale (MvPolynomial (Option ι) E) W.A := c
    exact inferInstanceAs (Algebra.Smooth _ _)
  suffices eval₂RingHom (algebraMap ℚ W.A) (y none) =
      h.comp (g.toAlgHom.toRingHom.comp f) by
    rw [this]; exact (sf.comp sg).comp sh
  apply ringHom_ext' (Subsingleton.elim ..)
  rw [coe_eval₂RingHom, eval₂_X]
  have gx : g X = MvPolynomial.X none :=
    (g.symm_apply_eq.mp (MvPolynomial.optionEquivLeft_X_none ..)).symm
  change y none = h (g (X.map (algebraMap ℚ M)))
  rw [map_X,gx]
  exact (MvPolynomial.aeval_X ..).symm
end

lemma AffineChart.Away.unit {x : W.A} (u : AffineChart.Away W x) : IsUnit (u.loc.ψ x) := by
  let := u.loc.ψ.toAlgebra
  have := u.inlet.away
  exact IsLocalization.Away.algebraMap_isUnit (S := u.U.A) x

namespace Delta

abbrev edge [Finite ι] (h : σ.ψ D.t = 0) : Edge S.A D.star.U.A where
  A := D.R.A
  t := D.t
  base := σ.ψ
  loc := D.star.loc.ψ
  smooth := D.core.chart.smooth_t
  zero := h
  away := D.star.inlet.away
  conn := inferInstance

lemma proj_exists : ∃ j : Hom D.star.U.H V.U.H, V.loc.comp j = D.v.comp D.star.loc := by
  refine V.factor _ ?_
  rw [map_prod, IsUnit.prod_iff]
  intro i m
  change IsUnit (D.star.loc.ψ (D.v.ψ (z i)))
  rw [D.eqn,map_mul,map_pow]
  exact (D.star.unit.pow _).mul ((D.core.unit i m).map _)

def proj : Hom D.star.U.H V.U.H := (D.proj_exists V).choose

lemma loc_proj : V.loc.comp (D.proj V) = D.v.comp D.star.loc :=
  (D.proj_exists V).choose_spec

variable {A T : Type} [CommRing A] [CommRing T]

lemma ext {p q : D.R.A →+* A}
    (ev : ∀ x, p (D.v.ψ x) = q (D.v.ψ x))
    (et : p D.t = q D.t)
    (ew : ∀ i, p (D.w i) = q (D.w i)) : p = q := by
  let := (p.comp (algebraMap E D.R.A)).toAlgebra
  refine congrArg AlgHom.toRingHom (D.core.uniq ⟨p,fun _ => rfl⟩ ⟨q,fun x => ?_⟩ ev et ew)
  change q _ = p (algebraMap E D.R.A x)
  rw [← D.core.v.commutes]
  exact (ev _).symm

lemma adjust (a : D.R.A →+* A) {d : A} (u : IsUnit d)
    (f : A →+* T) (one : f d = 1) :
    ∃ p : D.R.A →+* A, (∀ x, p (D.v.ψ x) = a (D.v.ψ x)) ∧
      p D.t = a D.t * d ∧ (∀ y, f (p y) = f (a y)) := by
  obtain ⟨d,rfl⟩ := u
  let := (a.comp (algebraMap E D.R.A)).toAlgebra
  let c : D.R.A →ₐ[E] A := ⟨a,fun _ => rfl⟩
  refine Exists.elim (D.core.lift (c.comp D.core.v) (a D.t * d)
    (fun i => (↑d⁻¹ : A) ^ rate i * a (D.w i)) ?_ ?_) ?main
  case main =>
    rintro p ⟨v,t,w⟩
    have m : f ↑d⁻¹ = 1 := by simpa only [map_mul,map_one,one,one_mul] using congrArg f d.mul_inv
    refine ⟨p.toRingHom,v,t,RingHom.congr_fun (show f.comp p.toRingHom = f.comp a from
      D.ext (fun x => congrArg f (v x)) ?_ (fun i => ?_))⟩
    · change f (p D.core.t) = f (a D.t)
      rw [t,map_mul,one,mul_one]
    · change f (p (D.core.w i)) = f (a (D.w i))
      rw [w,map_mul,map_pow,m,one_pow,one_mul]
  · intro i
    change a (D.v.ψ _) = _
    rw [D.eqn,map_mul,map_pow,← mul_assoc,← mul_pow,mul_assoc,d.mul_inv,mul_one]
  · exact fun i m => ((d⁻¹).isUnit.pow _).mul ((D.core.unit i m).map a)

end Delta
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
