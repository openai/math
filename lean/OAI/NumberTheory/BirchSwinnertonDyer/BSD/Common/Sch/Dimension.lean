module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Order
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Dimension of smooth schemes; finite closed subsets on a curve
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.Common

namespace Sch

open Order Topology

lemma strictMono_of_locallyQuasiFinite {X Y : Scheme} (f : X ⟶ Y)
    [LocallyQuasiFinite f] : StrictMono f := by
  intro x y h
  have hs : y ⤳ x := h.le
  rw [lt_iff_le_not_ge]
  refine ⟨hs.map f.continuous, fun he => ?_⟩
  have e := ((hs.map f.continuous).antisymm he).symm.eq
  let D := f ⁻¹' {f y}
  have : DiscreteTopology D := (f.isDiscrete_preimage_singleton _).to_subtype
  have h' : (⟨y,rfl⟩ : D) ⤳ ⟨x,e⟩ := IsInducing.subtypeVal.specializes_iff.mp hs
  exact h.ne (congrArg Subtype.val h'.eq.symm)

variable {K : Type} [Field K]

lemma coheight_affineSpace_le (n : ℕ) (x : (affineSpace K (Fin n)).scheme.left) :
    coheight x ≤ n := by
  let α := (affineSpace K (Fin n)).probe (AffineSpace.generic K (Fin n))
  obtain ⟨y,rfl⟩ := α.surjective x
  rw [coheight_eq_of_isOpenImmersion, ← idealHeight_eq_coheight]
  have h := Ideal.height_le_ringKrullDim_of_ne_top y.isPrime.ne_top
  change _ ≤ ringKrullDim (MvPolynomial (Fin n) K) at h
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing] at h
  apply WithBot.coe_le_coe.mp
  simpa [ringKrullDim_eq_zero_of_field] using h


lemma locallyQuasiFinite_of_etale {X Y : Scheme} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f where
  quasiFinite_appLE := by
    intro U hU V hV e
    suffices ∀ {A B : Type _} [CommRing A] [CommRing B] (g : A →+* B),
        g.Etale → g.QuasiFinite from
      this _ (HasRingHomProperty.appLE (@Etale) f inferInstance ⟨U,hU⟩ ⟨V,hV⟩ e)
    intro A B _ _ g hg
    let := g.toAlgebra
    have : Algebra.Etale A B := RingHom.etale_algebraMap.mp hg
    exact (RingHom.quasiFinite_algebraMap (R := A) (S := B)).mpr inferInstance

attribute [local instance] locallyQuasiFinite_of_etale

lemma coheight_le_smooth (X : Sch K) (n : ℕ)
    [SmoothOfRelativeDimension n X.scheme.hom] (p : X.scheme.left) :
    coheight p ≤ n := by
  obtain ⟨F,_,i,x,rfl⟩ := exists_support_field p
  obtain ⟨c,v,hc,hv⟩ := X.exists_etale_chart_dim n x
  obtain ⟨y,rfl⟩ := (c.contains_iff_range _).mp hc
  rw [support_app, coheight_eq_of_isOpenImmersion]
  exact (coheight_le_coheight_apply_of_strictMono _ (strictMono_of_locallyQuasiFinite
    (c.toAffine v).scheme.left) _).trans (coheight_affineSpace_le ..)

variable {X : Sch K} [SmoothOfRelativeDimension 1 X.scheme.hom]
    [IrreducibleSpace X.scheme.left]

lemma coheight_eq_one {p : X.scheme.left} (hp : p ≠ genericPoint X.scheme.left) :
    coheight p = 1 := by
  have hlt : p < genericPoint X.scheme.left := by
    have s := genericPoint_specializes p
    exact lt_iff_le_not_ge.mpr ⟨s, fun t => hp (s.antisymm t).eq.symm⟩
  have : 0 < coheight p :=
    lt_of_le_of_lt bot_le (coheight_strictAnti hlt
      ((X.coheight_le_smooth 1 _).trans_lt (by decide)))
  exact le_antisymm (X.coheight_le_smooth 1 p) (Order.one_le_iff_ne_zero.mpr this.ne')

lemma closed_of_ne_generic {p : X.scheme.left} (hp : p ≠ genericPoint X.scheme.left) :
    IsClosed ({p} : Set X.scheme.left) := by
  rw [← closure_subset_iff_isClosed]
  intro q hq
  have s : p ⤳ q := specializes_iff_mem_closure.mpr hq
  by_contra hne
  have hlt : q < p := lt_iff_le_not_ge.mpr ⟨s,fun t => hne (s.antisymm t).eq.symm⟩
  exact (coheight_strictAnti hlt (by rw [coheight_eq_one hp]; decide)).not_ge
    ((X.coheight_le_smooth 1 q).trans (le_of_eq (coheight_eq_one hp).symm))


open TopologicalSpace in
lemma finite_of_closed [QuasiCompact X.scheme.hom]
    {S : Set X.scheme.left} (h : IsClosed S) (hne : S ≠ Set.univ) :
    S.Finite := by
  have : Smooth X.scheme.hom := SmoothOfRelativeDimension.smooth 1 _
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  have : CompactSpace X.scheme.left := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  have : AlgebraicGeometry.IsNoetherian X.scheme.left := ⟨⟩
  obtain ⟨T,ht,hc,hi,rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible h
  apply ht.sUnion
  intro s hs
  let p := (hi s hs).genericPoint
  have e : closure {p} = s := (hi s hs).isGenericPoint_genericPoint (hc s hs)
  have hp : p ≠ genericPoint X.scheme.left := by
    intro he
    apply hne
    refine Set.eq_univ_iff_forall.mpr fun x => ⟨s,hs,?_⟩
    rw [← e, he]
    exact specializes_iff_mem_closure.mp (genericPoint_specializes x)
  rw [← e, (closed_of_ne_generic hp).closure_eq]
  exact Set.finite_singleton _

lemma finite_compl_range_smooth [IsAlgClosed K] [QuasiCompact X.scheme.hom]
    {V : Sch K} (j : V ⟶ X) [IsOpenImmersion j.scheme.left] (x : V.pts K) :
    (Set.range (j.onPts K))ᶜ.Finite := by
  have hx : X.support (j.onPts K x) ∈ j.scheme.left.opensRange :=
    (j.range_app_local _).mp ⟨_,rfl⟩
  have hs := finite_of_closed j.scheme.left.opensRange.isOpen.isClosed_compl
    (fun he => (he.ge (Set.mem_univ _)) hx)
  have := SmoothOfRelativeDimension.smooth 1 X.scheme.hom
  have inj : Function.Injective (X.support (f := algebraMap K K)) :=
    fun x y h => X.probe_injective (ext_of_apply_closedPoint_eq X.scheme.hom
      ((probe_over x).trans spMap_id) ((probe_over y).trans spMap_id) h)
  exact (hs.preimage inj.injOn).subset fun y => (j.range_app_local y).not.mp


lemma proper_curve (X : Sch K) [h : X.IsCurve] : IsProper X.scheme.hom := by
  obtain ⟨m,_,hm,_⟩ := h.exists_model
  exact (prop_model_iff (@IsProper) m X.model).mp hm

lemma geomIntegral_curve (X : Sch K) [h : X.IsCurve] :
    GeometricallyIntegral X.scheme.hom := by
  obtain ⟨m,_,_,hm⟩ := h.exists_model
  exact (prop_model_iff (@GeometricallyIntegral) m X.model).mp hm

lemma integral_curve (X : Sch K) [X.IsCurve] :
    AlgebraicGeometry.IsIntegral X.scheme.left := by
  have := X.geomIntegral_curve
  exact GeometricallyIntegral.isIntegral_of_subsingleton X.scheme.hom

lemma finite_compl_range [IsAlgClosed K] {X : Sch K} [X.IsCurve]
    {V : Sch K} (j : V ⟶ X) [IsOpenImmersion j.scheme.left] (x : V.pts K) :
    (Set.range (j.onPts K))ᶜ.Finite := by
  have := X.smooth_dim_curve
  have := X.proper_curve
  have := X.integral_curve
  exact finite_compl_range_smooth j x

end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
