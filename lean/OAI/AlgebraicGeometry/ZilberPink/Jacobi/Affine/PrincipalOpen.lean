module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Basic
public import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.Bases
import OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodBase.Bases
import OAI.AlgebraicGeometry.ZilberPink.AG.Birational

/-!
# Principal opens of huts

Packaging GeometricPeriods Tin and some useful geometric properties.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence AG PeriodBounds.MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

attribute [local instance] GeometricPeriods.Tin.of_prerequisites

lemma ext_hall (H : Hall) {x y : H.A} (h : ∀ p : H.Pt, p x = p y) : x = y :=
  GeometricPeriods.Tin.see_ext H none fun _ => h _

lemma unit_hall (H : Hall) {x : H.A} (h : ∀ p : H.Pt, p x ≠ 0) : IsUnit x :=
  Ideal.span_singleton_eq_top.mp (GeometricPeriods.Tin.see_span H none {x} fun _ => ⟨_,rfl,h _⟩)

namespace AffineChart

/-- A principal open. -/
structure Away (X : AffineChart E) (t : X.A) where
  U : AffineChart E
  loc : Hom U.H X.H
  inlet : loc.Inlet t

lemma of_field (H : Hall) (eq : H.E = E) : ∃ U : AffineChart E, U.H = H := by
  subst E
  exact ⟨{ A := H.A, geometric := H.geometric, a := H.a }, rfl⟩

variable {X : AffineChart E} {t : X.A}

lemma away (ne : t ≠ 0) : Nonempty (Away X t) := by
  obtain ⟨H,f,h⟩ := GeometricPeriods.Tin.inlet X.H t ne
  obtain ⟨U,rfl⟩ := of_field H h.field
  exact ⟨⟨_,_,h⟩⟩

namespace Away
variable (a : Away X t)

/-- Right cancellation out of a localization. -/
lemma surj {R : Type*} [CommRing R] (f g : a.U.A →+* R)
    (eq : f.comp a.loc.ψ = g.comp a.loc.ψ) : f = g := by
  let := a.loc.ψ.toAlgebra
  have := a.inlet.away
  exact IsLocalization.ringHom_ext (Submonoid.powers t) eq

lemma etale : a.loc.ψ.Etale := by
  let := a.loc.ψ.toAlgebra
  have := a.inlet.away
  exact Algebra.Etale.of_isLocalizationAway t

lemma range_pt : Set.range a.loc.pt = {x | x t ≠ 0} := a.inlet.range_pt

lemma inj : Function.Injective a.loc.pt :=
  fun _ _ e => by have := DFunLike.congr_fun (a.surj _ _ (congrArg Sol.toRingHom e)); exact Sol.ext this

open Set
lemma openImm : OpenImm a.loc.pt := by
  refine (qmorph_hall_hom _).morph.openImm_of_normal a.inj ?_
    (zi_univ_of_smooth inferInstance) (normalVar_of_smooth inferInstance)
  have h : ZO (range a.loc.pt) := by
    rw [a.range_pt]
    exact zc_singleton.compl.preimage (morph_hall _ _)
  simpa using (zi_univ_of_smooth inferInstance).zcl_inter h
    (by rw [univ_inter]; exact range_nonempty _)

lemma hom_inj {Y : Hall} : Function.Injective (a.loc.comp (H := Y)) :=
  fun _ _ e => Hom.ext (a.surj _ _ (congrArg Hom.ψ e))

-- As GeometricPeriods Core Bases Locally private theorem factor (as PeriodSystems.MarkedBase)
lemma factor {Y : Hall} (f : Hom Y X.H) (h : IsUnit (f.ψ t)) :
    ∃ g : Hom Y a.U.H, a.loc.comp g = f := by
  let := a.loc.ψ.toAlgebra
  have := a.inlet.away
  let g : a.U.A →+* Y.A := IsLocalization.Away.lift t h
  have e (x) : g (a.loc.ψ x) = f.ψ x := IsLocalization.Away.lift_eq ..
  refine ⟨⟨g,f.le,fun x => ?_⟩,Hom.ext (RingHom.ext e)⟩
  exact ((congrArg g (a.loc.comm x).symm).trans (e _)).trans (f.comm _)

end Away
end AffineChart
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
