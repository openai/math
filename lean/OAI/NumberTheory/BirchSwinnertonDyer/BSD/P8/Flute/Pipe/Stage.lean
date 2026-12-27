module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.LaurentSeries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ResolveAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Component
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# Curves of function fields

Geometry for the modular-curve construction. We need a smooth
proper curve of a one-variable function field in characteristic
zero, given also a rational Laurent-series embedding. And we need
the extension property into proper targets.

The last lemmas see what happens with a point that remains
nonconstant after extension of constants.

For `curve_of_field`, first take an initial smooth affine open.
Compactify it by `exists_snc` (don't need the boundary property).
Then use trdeg for the dimension; properness gives a rational
point by specialization, hence also geometric connectedness.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe

open Common CategoryTheory AlgebraicGeometry
open scoped LaurentSeries

variable {k : Type} [Field k]

attribute [local instance] Sch.integral_curve Sch.smooth_dim_curve

theorem stretch (X : Sch k) [X.IsCurve] (Y : Sch k) [IsProper Y.scheme.hom]
    (y : Y.pts X.ff) :
    ∃ f : X ⟶ Y, f.onPts _ X.eta = y := by
  have : Smooth X.scheme.hom :=
    SmoothOfRelativeDimension.smooth 1 _
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  apply Sch.Rat.exists_hom
  intro p
  have := krullDimLE_of_coheight_le (X.coheight_le_smooth 1 p)
  have := (SmoothIntegral.normal_stalk X.scheme.hom p).2
  let S := X.scheme.left.presheaf.stalk p
  have : ValuationRing (X.stalk p) := by
    have : Ring.DimensionLEOne S := ⟨fun h hp => hp.isMaximal_of_ne_bot h⟩
    have : IsDedekindRing S := .mk
    have hr : IsDedekindDomain S := .mk
    exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain S).out 3 2).mp hr
  exact Y.map_surjective_valuation (X.stalkFF _).comp_algebraMap y

variable [CharZero k]

private lemma affine_start (K : Type) [Field K] [Algebra k K] [Algebra.EssFiniteType k K] :
    ∃ B : Subalgebra k K, Algebra.Smooth k B ∧ IsFractionRing B K := by
  let A := Algebra.EssFiniteType.subalgebra k K
  have : IsFractionRing A K := by
    have h : nonZeroDivisors A = Algebra.EssFiniteType.submonoid k K := by
      ext a
      rw [mem_nonZeroDivisors_iff_ne_zero]
      change _ ↔ IsUnit (a : K)
      simp
    rw [IsFractionRing, h]
    infer_instance
  let p : Ideal A := ⊥
  have : IsLocalization p.primeCompl K := by
    have h : p.primeCompl = nonZeroDivisors A := by
      ext a; rw [mem_nonZeroDivisors_iff_ne_zero]; rfl
    rw [h]; infer_instance
  have : Algebra.IsSmoothAt k p :=
    (Algebra.FormallySmooth.iff_of_equiv
      ((IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) K).restrictScalars k)).mpr
        Algebra.FormallySmooth.of_perfectField
  have : Algebra.FinitePresentation k A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f,hf,h⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k p
  have hf' : Submonoid.powers f ≤ nonZeroDivisors A :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hf)
  let B := Localization.subalgebra K (Submonoid.powers f) hf'
  have : Algebra.Smooth k B :=
    Algebra.Smooth.of_equiv
      ((IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) B).restrictScalars k)
  exact ⟨B.restrictScalars k, this, inferInstanceAs (IsFractionRing B K)⟩

open Plate in
private lemma complete (S : Type) [CommRing S] [Algebra k S] [Algebra.Smooth k S] [IsDomain S] :
    ∃ X : Sch k, Smooth X.scheme.hom ∧ IsProper X.scheme.hom ∧
      AlgebraicGeometry.IsIntegral X.scheme.left ∧
      ∃ p : X.pts S, IsOpenImmersion (X.probe p) := by
  let a := algebraMap k S
  let U := QP.spec a (RingHom.smooth_algebraMap.mpr inferInstance)
  obtain ⟨Y,hY,D,j,hj,-⟩ := U.exists_snc (Y := fun _ : Empty => U)
    (fun _ => 𝟙 U) (fun x => x.elim)
  let X := Y.space
  let p := j.hom.app _ (Sch.specId a)
  have := hj.isOpen
  have := hj.dense
  have : IsIso (U.space.probe (Sch.specId a)) :=
    inferInstanceAs (IsIso ((Sch.spec a).probe (Sch.specId a)))
  have e : X.probe p = U.space.probe (Sch.specId a) ≫ j.hom.scheme.left :=
    Sch.probe_app ..
  have : IsSchemeTheoreticallyDominant (X.probe p) := by rw [e]; infer_instance
  have := (X.probe p).denseRange.preconnectedSpace (X.probe p).continuous
  have : ConnectedSpace X.scheme.left :=
    ⟨⟨(X.probe p) (Classical.ofNonempty)⟩⟩
  exact ⟨X,inferInstance,hY,SmoothIntegral.integral X.scheme.hom,p,by rw [e]; infer_instance⟩

variable (K : Type) [Field K] [Algebra k K]

private lemma start [Algebra.EssFiniteType k K] :
    ∃ (X : Sch k) (_ : AlgebraicGeometry.IsIntegral X.scheme.left),
      Smooth X.scheme.hom ∧ IsProper X.scheme.hom ∧ Nonempty (X.ff ≃ₐ[k] K) := by
  obtain ⟨B,_,_⟩ := affine_start (k:=k) K
  obtain ⟨X,hx,hy,hz,p,hp⟩ := complete (k:=k) B
  let c : X.AffChart := ⟨B, algebraMap k B, p,hp⟩
  have : Nontrivial c.S := inferInstanceAs (Nontrivial B)
  let : Algebra B X.ff := c.toFF.toAlgebra
  have : IsFractionRing B X.ff := c.isFractionRing
  have : IsScalarTower k B X.ff :=
    IsScalarTower.of_algebraMap_eq' c.toFF_a.symm
  exact ⟨X,hz,hx,hy,⟨(IsLocalization.algEquiv (nonZeroDivisors B) X.ff K).restrictScalars k⟩⟩

omit [CharZero k] in
private lemma fixed_dim (X : Sch k) [AlgebraicGeometry.IsIntegral X.scheme.left]
    [Smooth X.scheme.hom] : ∃ n, SmoothOfRelativeDimension n X.scheme.hom := by
  use Module.finrank X.ff (X.Tangent X.eta)
  apply Sch.smooth_dim_of_finrank_tangent
  intro L _ a x
  obtain ⟨c,n,t,hx,h⟩ := X.exists_etale_chart x
  have := c.nontrivial ((c.contains_iff x).mp hx)
  exact (c.finrank_tangent hx t h).trans (c.finrank_tangent c.contains_eta t h).symm

open scoped PowerSeries

omit [CharZero k] in
theorem power_field_map :
    (algebraMap k⟦X⟧ k⸨X⸩).comp (algebraMap k k⟦X⟧) = algebraMap k k⸨X⸩ := by
  symm
  apply RingHom.ext
  intro c
  rw [LaurentSeries.algebraMap_apply]
  exact (PowerSeries.coe_C _).symm

omit [CharZero k] in
private lemma specialize (X : Sch k) [AlgebraicGeometry.IsIntegral X.scheme.left]
    [IsProper X.scheme.hom] (j : X.ff →ₐ[k] k⸨X⸩) :
    Nonempty (X.pts k) := by
  obtain ⟨x,-⟩ := X.map_surjective_valuation
    power_field_map (X.mapPts j X.eta)
  exact ⟨X.map PowerSeries.constantCoeff (by ext; simp) x⟩

private theorem model [Algebra.EssFiniteType k K] (hd : Algebra.trdeg k K = 1)
    (j : K →ₐ[k] k⸨X⸩) :
    ∃ (X : Sch k) (_ : X.IsCurve) (_ : X.pts k), Nonempty (X.ff ≃ₐ[k] K) := by
  obtain ⟨X,hx,hy,hz,⟨e⟩⟩ := start (k:=k) K
  obtain ⟨o⟩ := specialize X (j.comp e.toAlgHom)
  obtain ⟨n,hn⟩ := fixed_dim X
  have h := X.dim_eq_trdeg.2
  rw [e.trdeg_eq,hd,X.dim_eq n] at h
  obtain rfl : n = 1 := by exact_mod_cast h.symm
  have := Sch.geomConnected_of_rat o
  have : X.IsCurve := ⟨X.model,hn,hz,SmoothIntegral.geomIntegral _⟩
  exact ⟨X,inferInstance,o,⟨e⟩⟩

section
variable [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FiniteDimensional (RatFunc k) K]

omit [CharZero k] in
lemma field_props : Algebra.EssFiniteType k K ∧ Algebra.trdeg k K = 1 := by
  have : Algebra.EssFiniteType (Polynomial k) (RatFunc k) :=
    .of_isLocalization _ (nonZeroDivisors (Polynomial k))
  have := Algebra.EssFiniteType.comp k (Polynomial k) (RatFunc k)
  refine ⟨Algebra.EssFiniteType.comp k (RatFunc k) K, ?_⟩
  have : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := RatFunc k)).mpr inferInstance
  rw [Dimension.trdeg_invariant k (RatFunc k) K,
    Dimension.trdeg_invariant k (Polynomial k) (RatFunc k)]
  exact Polynomial.trdeg_of_isDomain

/-- A function field as a pointed curve. -/
theorem curve_of_field (j : K →ₐ[k] k⸨X⸩) :
    ∃ (X : Sch k) (_ : X.IsCurve) (_ : X.pts k), Nonempty (X.ff ≃ₐ[k] K) := by
  obtain ⟨_,h⟩ := field_props (k:=k) K
  exact model K h j

end

variable {L M : Type} [Field L] [Field M]

private lemma gen_support (Y : Sch L) [AlgebraicGeometry.IsIntegral Y.scheme.left]
    {f : L →+* M} (y : Y.pt f) :
    Y.Generic y ↔ Y.support y = genericPoint Y.scheme.left :=
  ⟨fun h => h _, fun h _ => (congrArg (Y.probe y) (Subsingleton.elim ..)).trans h⟩

theorem gen_or_const [IsAlgClosed L] (Y : Sch L) [Y.IsCurve]
    {f : L →+* M} (y : Y.pt f) :
    Y.Generic y ∨ ∃ o : Y.pts L, Y.map f rfl o = y := by
  rw [gen_support]
  refine or_iff_not_imp_left.mpr fun h => ?_
  have := Y.proper_curve
  let p := Y.support y
  obtain ⟨o,ho⟩ := (Sch.range_support (X:=Y)).ge (show p ∈ closedPoints _ from
    Sch.closed_of_ne_generic h)
  refine ⟨o, ?_⟩
  obtain ⟨i,hi,hio,_⟩ := Sch.exists_map_localPt_of_eq ho
  obtain ⟨j,hj,hjy,_⟩ := Sch.exists_map_localPt_of_eq (x:=y) (p:=p) rfl
  have e : f.comp i = j := by
    ext a
    have hi' : i (algebraMap L _ (i a) - a) = 0 := by
      rw [map_sub, ←RingHom.comp_apply, hi, RingHom.id_apply, sub_self]
    have hj' : j (algebraMap L _ (i a) - a) = 0 := by
      rw [←not_ne_iff, ←isUnit_iff_ne_zero, isUnit_map_iff j, ←isUnit_map_iff i, hi']; simp
    rw [map_sub, ←RingHom.comp_apply, hj] at hj'
    exact sub_eq_zero.mp hj'
  rw [←hio, Sch.map_map]
  subst j
  exact hjy

omit [CharZero k] in
private lemma sees (X : Sch k) [X.IsCurve]
    {f : k →+* L} {g : k →+* M} (y : X.pt f) (j : L →+* M) (hj : j.comp f = g)
    (i : X.ff →+* M) (hi : i.comp (algebraMap k X.ff) = g)
    (h : X.map j hj y = X.map i hi X.eta) (r : X.ff) : ∃ b, j b = i r := by
  have hg : X.Generic y := by
    rw [gen_support, ←Sch.support_map j hj y, h, Sch.support_map, Sch.support_eta]
  obtain ⟨t,ht,rfl⟩ := hg.exists_map_eta
  rw [Sch.map_map] at h
  rw [←X.eta_inj h]
  exact ⟨t r,rfl⟩

variable [IsAlgClosed L] [Algebra L M]

omit [CharZero k] in
/-- If a function-field point remains nonconstant on extension of constants,
it remains generic; the curve's new function field embeds compatibly. -/
theorem raised (X : Sch k) [X.IsCurve] (a : k →+* L) (i : X.ff →+* M)
    (hi : i.comp (algebraMap k X.ff) = (algebraMap L M).comp a)
    (h : ∃ r, i r ∉ Set.range (algebraMap L M)) :
    ∃ b : (X.bc a).ff →ₐ[L] M,
      (X.bc a).mapPts b (X.bc a).eta = X.map i hi X.eta ∧
      ∀ r, ∃ t, b t = i r := by
  let Y := X.bc a
  let x : Y.pts M := X.map i hi X.eta
  have hg : Y.Generic x := by
    rcases gen_or_const Y x with g | ⟨o,ho⟩
    · exact g
    · obtain ⟨r,hr⟩ := h
      exact (hr (sees X (f:=a) o (algebraMap L M) rfl i hi ho r)).elim
  obtain ⟨b,hb⟩ := hg.exists_mapPts_eta
  refine ⟨b,hb,sees X (f:= (algebraMap L Y.ff).comp a) Y.eta b.toRingHom ?_ i hi hb⟩
  exact congrArg (·.comp a) b.comp_algebraMap

/-- With algebraically closed constants, every nonconstant point of a
curve (over an algebraically closed extension) is induced from a generic one.
Here we can also use a point over a larger field M of trdeg one: since
M is algebraic over the function field, we can extend the embedding. -/
theorem all_seen (Y : Sch L) [Y.IsCurve] (b : Y.ff →ₐ[L] M)
    (hd : Algebra.trdeg L M = 1)
    {P : Type} [Field P] [Algebra L P] [IsAlgClosed P] (y : Y.pts P) :
    (∃ j : M →ₐ[L] P, Y.mapPts j (Y.mapPts b Y.eta) = y) ∨
    ∃ o : Y.pts L, Y.map (algebraMap L P) rfl o = y := by
  rcases gen_or_const Y y with hg|ho
  swap
  · exact Or.inr ho
  left
  obtain ⟨i,rfl⟩ := hg.exists_mapPts_eta
  let := b.toRingHom.toAlgebra
  have : IsScalarTower L Y.ff M := .of_algebraMap_eq' b.comp_algebraMap.symm
  have : Algebra.IsAlgebraic Y.ff M := by
    have := Y.proper_curve
    rw [←trdeg_add_eq L Y.ff,Y.dim_eq_trdeg.2,Y.dim_eq 1,Nat.cast_one] at hd
    rw [←trdeg_eq_zero_iff]
    by_contra h
    have : (1:Cardinal.{0}) + 1 ≤ 1 :=
      (add_le_add le_rfl (Cardinal.one_le_iff_ne_zero.mpr h)).trans hd.le
    norm_num at this
  let := i.toRingHom.toAlgebra
  have : IsScalarTower L Y.ff P := .of_algebraMap_eq' i.comp_algebraMap.symm
  let j : M →ₐ[Y.ff] P := IsAlgClosed.lift
  exact ⟨j.restrictScalars L,by
    rw [Sch.mapPts_mapPts]
    congr 1
    exact AlgHom.ext j.commutes⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe
