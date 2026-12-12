module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.VectorField
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.IntegralTest
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost.Duality
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Vertical
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex
import OAI.NumberTheory.Transcendence.Curves.Cover.Different

/-!
Generalize root healing argument to smooth pairs.
Includes direct adaptations (modified code) of the release,
in particular PeriodBounds.MarkedSystems.Puiseux.Root, PeriodBounds.MarkedSystems.Puiseux.IntegralTest, PeriodBounds.MarkedSystems.Puiseux.Purity.
Cf. those files also for prior credits.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Tangent
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Puiseux
open scoped PowerSeries LaurentSeries

variable {A L : Type} [CommRing A] [CommRing L] [Algebra A L]

public structure Sweep (A L : Type) [CommRing A] [CommRing L] [Algebra A L] where
  w : A
  away : IsLocalization.Away w L
  d : TaylorField A
  deriv : d w = 1
  Idx : Type
  jet : Idx → A →+* ℂ⟦X⟧
  jet_w (x : Idx) : jet x w = PowerSeries.X
  comm (x : Idx) (a : A) : PowerSeries.derivative (R := ℂ) (jet x a) = jet x (d a)
  dense (a) : (∀ x : Idx, PowerSeries.constantCoeff (jet x a) = 0) → w ∣ a

attribute [local instance] Sweep.away

namespace Sweep

variable (D : Sweep A L)

lemma z_unit : IsUnit (algebraMap A L D.w) := IsLocalization.Away.algebraMap_isUnit _

@[expose] public def mer (x : D.Idx) : L →+* ℂ⸨X⸩ :=
  IsLocalization.Away.lift D.w (g := (algebraMap _ _).comp (D.jet x)) (by
    rw [RingHom.comp_apply, D.jet_w]
    exact IsLocalization.Away.algebraMap_isUnit _)

public lemma mer_R (x : D.Idx) (a : A) :
    D.mer x (algebraMap A L a) = algebraMap _ _ (D.jet x a) :=
  IsLocalization.Away.lift_eq ..

lemma mer_range (b : L)
    (hb : ∀ x, IsIntegral ℂ⟦X⟧ (D.mer x b)) :
    b ∈ (algebraMap A L).range := by
  obtain ⟨⟨a, _, n, rfl⟩, h⟩ := IsLocalization.surj (.powers D.w) b
  change b * algebraMap _ _ (D.w ^ n) = algebraMap _ _ a at h
  induction n generalizing a with
  | zero =>
    rw [pow_zero,map_one,mul_one] at h
    exact ⟨_,h.symm⟩
  | succ n ih =>
    rw [pow_succ',map_mul] at h
    have : D.w ∣ a := D.dense _ (by
      intro x
      have e := congrArg (D.mer x) h
      obtain ⟨p,hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hb x)
      rw [map_mul, ← hp, map_mul, mer_R, jet_w, mer_R, mer_R, ← map_mul, ← map_mul] at e
      rw [← IsFractionRing.injective _ _ e]
      simp)
    obtain ⟨a', rfl⟩ := this
    apply ih (a := a')
    apply D.z_unit.mul_right_inj.mp
    rw [map_mul, mul_left_comm] at h
    exact h

variable (F : Type) [CommRing F] [Algebra L F] [Algebra A F] [IsScalarTower A L F]

attribute [local instance] Tab.psAlg

lemma of_isIntegral {a : F} (ha : IsIntegral A a) (x : D.Idx)
    (u : Sol ((Series.send 1).comp (D.mer x)) F) :
    IsIntegral ℂ⟦X⟧ (u a) := by
  apply ha.map_of_comp_eq (D.jet x) u.toRingHom
  ext r
  change _ = u (algebraMap A F r)
  rw [IsScalarTower.algebraMap_apply A L F, u.commutes, RingHom.comp_apply, RingHom.comp_apply, mer_R]
  rfl

/-- Elements testing integral. -/
def skin : Subalgebra A F where
  carrier := {a | ∀ x, ∀ u : Sol ((Series.send 1).comp (D.mer x)) F,
    IsIntegral ℂ⟦X⟧ (u a)}
  mul_mem' ha hb x u := (map_mul u ..).symm ▸ (ha x u).mul (hb x u)
  add_mem' ha hb x u := (map_add u ..).symm ▸ (ha x u).add (hb x u)
  algebraMap_mem' _ x u := D.of_isIntegral F isIntegral_algebraMap x u

variable [Module.Finite L F] [Algebra.Etale L F]

open OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost

lemma scale (f : F →ₗ[L] L) : ∃ v : Lˣ, ∀ b : D.skin F,
    ↑v * f b ∈ (algebraMap A L).range := by
  obtain ⟨a, ha⟩ := (IsIntegral.of_finite L (shadow f))
    |>.exists_multiple_integral_of_isLocalization (.powers D.w) (shadow f)
  obtain ⟨v,hv⟩ := IsLocalization.map_units L a
  refine ⟨v, fun b => D.mer_range _ (fun x => ?_)⟩
  let j : ℂ⸨X⸩ →ₐ[ℂ⟦X⟧] Series ℂ := { Series.send 1 with commutes' := fun _ => rfl }
  let σ := (Series.send 1).comp (D.mer x)
  apply (isIntegral_algHom_iff j j.injective).mp
  change IsIntegral _ (σ _)
  have : Finite (Sol σ F) := finite_sol _
  let := Fintype.ofFinite (Sol σ F)
  rw [map_mul, mirror σ f, Finset.mul_sum]
  apply (integralClosure ℂ⟦X⟧ (Series ℂ)).sum_mem
  intro u _
  rw [mul_left_comm, hv, ← u.map_smul, IsScalarTower.algebraMap_smul]
  exact (b.2 x u).mul (D.of_isIntegral F ha x u)

section
variable [IsNoetherianRing A]

lemma finite_skin : Module.Finite A (D.skin F) := by
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing (.powers D.w) _ inferInstance
  have := Module.finitePresentation_of_finite L F
  have : Module.Projective L F := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, _, g, _, hg, _⟩ := Module.Finite.exists_comp_eq_id_of_projective L F
  let r i := (LinearMap.proj i).comp g
  choose v hv using fun i => D.scale F (r i)
  let N := LinearMap.range (Algebra.linearMap A L)
  let f : D.skin F →ₗ[A] (Fin n → N) :=
    .pi fun i => LinearMap.codRestrict N ((((v i).val • r i).restrictScalars A).comp
      (D.skin F).toSubmodule.subtype) (hv i)
  refine Module.Finite.of_injective f fun x y h => Subtype.ext (hg (funext (fun i => ?_)))
  exact (v i).isUnit.mul_right_inj.mp (congrArg Subtype.val (congrFun h i))

public lemma integral_test :
    Module.Finite A (integralClosure A F) ∧ ∀ a : F, IsIntegral A a ↔
      ∀ x, ∀ u : Sol ((Series.send 1).comp (D.mer x)) F, IsIntegral ℂ⟦X⟧ (u a) := by
  have := D.finite_skin F
  have e : integralClosure A F = D.skin F := le_antisymm
    (fun _ ha x u => D.of_isIntegral F ha x u)
    (fun a ha => (IsIntegral.of_finite A
      (⟨a,ha⟩ : D.skin F)).map (D.skin F).val)
  refine ⟨by rwa [e], fun a => ?_⟩
  change a ∈ integralClosure A F ↔ a ∈ D.skin F
  rw [e]
end
omit [Algebra.Etale L F] in
lemma away_cap :
    IsLocalization.Away (algebraMap A (integralClosure A F) D.w) F := by
  apply IsLocalization.Away.mk
  · rw [← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A L F]
    exact D.z_unit.map _
  · intro b
    obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsIntegral.of_finite L b)
      |>.exists_multiple_integral_of_isLocalization (.powers D.w) b
    refine ⟨n, ⟨_, h⟩, ?_⟩
    change _ = D.w ^ n • b
    rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def, map_pow, mul_comm]
  · intro a b h
    exact ⟨0, by rw [show a = b from Subtype.ext h]⟩

variable [Algebra ℚ A] [Algebra.Smooth ℚ A]

open LaurentSeries RingHom

/-- Across the boundary a finite étale cover extends if at a dense
family of formal disks its formal fibers split in Laurent series. -/
public lemma heal (h : ∀ x, ∀ p : Sol ((Series.send 1).comp (D.mer x)) F,
      ∃ u : Sol (D.mer x) F, ∀ a, p a = Series.send 1 (u a)) :
    Module.Finite A (integralClosure A F) ∧
    Algebra.Etale A (integralClosure A F) ∧ Algebra.IsPushout A L (integralClosure A F) F := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℚ _
  obtain ⟨fin,t⟩ := D.integral_test F
  have := D.away_cap F
  refine ⟨fin, ?_, ?_⟩
  case refine_2 =>
    rw [Algebra.IsPushout.comm, ← Algebra.isLocalization_iff_isPushout (.powers D.w) L,
      Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact D.away_cap F
  have : Algebra.Etale A L := .of_isLocalizationAway D.w
  have : Algebra.Etale A F := .comp A L _
  obtain ⟨e, he⟩ := D.d.extend (RingHom.formallySmooth_algebraMap.mpr
    (inferInstance : Algebra.FormallySmooth A F))
  let C := integralClosure A F
  have dC (a : F) (ha : a ∈ C) : e a ∈ C := by
    refine (t _).mpr (fun x p => ?_)
    have inta := (t _).mp ha x p
    obtain ⟨u,hu⟩ := h x p
    have val (r : A) : u (algebraMap A F r) = algebraMap _ _ (D.jet x r) := by
      rw [IsScalarTower.algebraMap_apply A L, u.commutes, mer_R]
    let v : (algebraMap ℤ F).Tangent u.toRingHom :=
      .mk (fun b => derivative (R := ℂ) (u b)) (by simp) (by
        intro b c
        rw [map_mul, derivative_leibniz]
        change _ = u b * _ + u c * _
        ring)
        (by intro n; simpa using (derivative_complex_coe (n : ℂ⟦X⟧)))
    have de : derivative (R := ℂ) (u a) = u (e a) := by
      change v a = u.toRingHom _
      rw [← e.along_apply]
      refine TaylorField.all_of_unram (f := algebraMap A F)
        (formallyUnramified_algebraMap.mpr inferInstance)
        _ v _ (fun r => ?_) a
      rw [TaylorField.along_apply]
      change derivative (R := ℂ) (u _) = u (e _)
      rw [val, he, val, ← D.comm]
      exact derivative_complex_coe _
    let j : ℂ⸨X⸩ →ₐ[ℂ⟦X⟧] Series ℂ := { Series.send 1 with commutes' := fun _ => rfl }
    change ∀ b, p b = j (u b) at hu
    rw [hu,isIntegral_algHom_iff j j.injective] at inta ⊢
    obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp inta
    rw [← de, ← hb]
    exact IsIntegrallyClosed.isIntegral_iff.mpr ⟨_,(derivative_complex_coe b).symm⟩
  let : Algebra ℚ C := Algebra.compHom _ (algebraMap ℚ A)
  let δ : TaylorField C :=
    .mk (fun a => ⟨_, dC _ a.2⟩)
      (fun _ _ => Subtype.ext (map_add ..))
      (fun _ _ => Subtype.ext (e.leibniz ..))
      (fun n => Subtype.ext (by
        change e (algebraMap ℤ C n : C) = 0
        simpa using e.base n))
  let Dδ := Tangent.derivationEquiv ℤ C C δ
  have : Algebra.FormallyUnramified A C := by
    apply unramified_vertical Dδ _ (algebraMap A _ D.w) _ F
    · exact fun r => ⟨_,Subtype.ext (he r)⟩
    · exact Subtype.ext ((he D.w).trans (by rw [D.deriv,map_one]; rfl))
  have : Algebra.FinitePresentation A C := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact etale_guard C.toSubmodule.subtype Subtype.val_injective

end Sweep
end OAI.AlgebraicGeometry.ZilberPink.Tangent
