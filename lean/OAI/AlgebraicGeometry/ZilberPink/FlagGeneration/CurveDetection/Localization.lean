module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PuncturedLine
import Mathlib.RingTheory.LocalProperties.Reduced
import OAI.NumberTheory.Transcendence.Curves.Patching

/-!
# Localization via complex points

uses `Sol`, Curves.Patching.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Plain
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} {ι : Type} [FiniteDimensional ℚ E] [Finite ι]
  {P Q : Plain E ι}

private theorem chart_bijective {R : Type} [CommRing R] [Algebra E R] [Algebra.FiniteType E R]
    [IsReduced R] (f : R →+* P.A)
    (comm : ∀ k, f (algebraMap E R k) = algebraMap E P.A k)
    (coords : ∀ i, ∃ x, f x = P.X i)
    (surj : ∀ s : Sol (algebraMap E ℂ) R, ∃ t : P.H.Pt, ∀ x, t (f x) = s x) :
    Function.Bijective f := by
  constructor
  · intro a b h
    refine Sol.eq_of_forall (algebraMap E ℂ) (fun s => ?_)
    obtain ⟨t,m⟩ := surj s
    rw [← m, ← m, h]
  · choose x hx using coords
    let d := MvPolynomial.aeval x P.poly
    have eq : f d = P.alg P.poly := by
      let g : R →ₐ[E] P.A := { f with commutes' := comm }
      change g (MvPolynomial.aeval x P.poly) = _
      rw [MvPolynomial.comp_aeval_apply, P.alg_apply]
      exact congrArg (fun u => MvPolynomial.aeval u P.poly) (funext hx)
    have cp : IsCoprime (0 : R) d := by
      refine Sol.coprime_of_forall (algebraMap E ℂ) (fun s _ => ?_)
      obtain ⟨t,m⟩ := surj s
      rw [← m, eq]
      exact (P.unit.map t.toRingHom).ne_zero
    intro y
    induction y using P.induction with
    | base k => exact ⟨_, comm k⟩
    | X i => exact ⟨_, hx i⟩
    | add a b ha hb =>
      obtain ⟨u,rfl⟩ := ha
      obtain ⟨v,rfl⟩ := hb
      exact ⟨_, map_add f u v⟩
    | mul a b ha hb =>
      obtain ⟨u,rfl⟩ := ha
      obtain ⟨v,rfl⟩ := hb
      exact ⟨_, map_mul f u v⟩
    | inv =>
      obtain ⟨a,b,h⟩ := cp
      refine ⟨b,mul_right_cancel₀ P.unit.ne_zero ?_⟩
      rw [mul_zero,zero_add] at h
      rw [P.inv_mul, ← eq, ← map_mul, h, map_one]

theorem chart_loc {R : Type} [CommRing R] [Algebra E R] [Algebra.FiniteType E R]
    [IsReduced R] (f : R →+* P.A)
    (comm : ∀ k, f (algebraMap E R k) = algebraMap E P.A k)
    (coords : ∀ i, ∃ x, f x = P.X i)
    (d : R) (hd : IsUnit (f d))
    (surj : ∀ s : Sol (algebraMap E ℂ) R, s d ≠ 0 → ∃ t : P.H.Pt, ∀ x, t (f x) = s x) :
    letI := f.toAlgebra
    IsLocalization.Away d P.A := by
  let := f.toAlgebra
  let g : Localization.Away d →ₐ[R] P.A :=
    { (IsLocalization.Away.lift d hd) with
      commutes' := IsLocalization.Away.lift_eq d hd }
  let : Algebra.FiniteType E (Localization.Away d) :=
    Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  refine IsLocalization.isLocalization_of_algEquiv _ (AlgEquiv.ofBijective g ?_)
  change Function.Bijective g.toRingHom
  refine chart_bijective _ ?_ ?_ ?_
  · intro k
    rw [IsScalarTower.algebraMap_apply E R, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g.commutes]
    exact comm k
  · intro i
    obtain ⟨x,h⟩ := coords i
    exact ⟨_, (g.commutes x).trans h⟩
  · intro s
    let s₀ : Sol (algebraMap E ℂ) R :=
      ⟨s.toRingHom.comp (algebraMap _ _), fun k =>
        (congrArg s (IsScalarTower.algebraMap_apply E R _ k).symm).trans (s.commutes k)⟩
    obtain ⟨t,ht⟩ := surj s₀ (((IsLocalization.Away.algebraMap_isUnit d).map s.toRingHom).ne_zero)
    refine ⟨t, ?_⟩
    suffices t.toRingHom.comp g.toRingHom = s.toRingHom from DFunLike.congr_fun this
    refine IsLocalization.ringHom_ext (Submonoid.powers d) (RingHom.ext (fun x => ?_))
    change t (g (algebraMap _ _ x)) = _
    rw [g.commutes]
    exact ht x

theorem Shrinks.loc (a : Q.Shrinks P) :
    letI := a.incl.ψ.toAlgebra
    IsLocalization.Away (P.alg Q.poly) Q.A := by
  refine chart_loc a.incl.ψ a.incl.comm (fun i => ⟨_,a.incl_X i⟩) _
    ((a.incl_alg _).symm ▸ Q.unit) ?_
  intro s h
  rw [P.apply_alg] at h
  let t := Q.point (P.coord s) h
  refine ⟨t,fun x => ?_⟩
  change a.incl.pt t x = _
  rw [show _ = s from P.injective_coord ((a.incl_coord t).trans (Q.coord_point _ h))]

namespace Strip

variable (B : Strip P)

theorem loc :
    letI := B.ringMap.toAlgebra
    IsLocalization.Away B.poly B.total.A := by
  refine chart_loc _ ?_ ?_ _ B.unit ?_
  · intro k
    exact (B.ringMap_C _).trans (B.base.comm k)
  · rintro (_|i)
    · exact ⟨_,B.ringMap_X⟩
    · exact ⟨_,(B.ringMap_C _).trans (B.base_X i)⟩
  · intro s h
    let t : P.H.Pt := ⟨s.toRingHom.comp Polynomial.C, s.commutes⟩
    let z := s Polynomial.X
    have hmap : (Polynomial.eval₂RingHom t.toRingHom z) = s.toRingHom :=
      Polynomial.ringHom_ext (fun x => Polynomial.eval₂_C ..) (Polynomial.eval₂_X ..)
    have eq (p : Polynomial P.A) : (p.map t.toRingHom).eval z = s p := by
      rw [← Polynomial.eval₂_eq_eval_map]
      exact DFunLike.congr_fun hmap p
    rw [← eq] at h
    exact ⟨B.make t z h, fun p => by rw [B.ringMap_apply, B.make_base t z h, B.make_z t z h, eq]⟩

theorem ringMap_injective : Function.Injective B.ringMap := by
  let := B.ringMap.toAlgebra
  let : IsLocalization.Away B.poly B.total.A := B.loc
  exact IsLocalization.injective _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero B.ne))

theorem ringMap_ne_zero {p : Polynomial P.A} (h : p ≠ 0) : B.ringMap p ≠ 0 :=
  (map_ne_zero_iff _ B.ringMap_injective).mpr h

theorem base_injective : Function.Injective B.base.ψ := by
  intro x y h
  rw [← ringMap_C, ← ringMap_C] at h
  exact Polynomial.C_injective (B.ringMap_injective h)
