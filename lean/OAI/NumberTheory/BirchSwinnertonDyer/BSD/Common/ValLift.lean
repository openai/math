module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExtResidue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl

/-!
# Lifting through flat locally quasi-finite maps
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open IsLocalRing
open scoped TensorProduct

variable [IsDomain R] [ValuationRing R]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]


include K in
lemma val_lift_ring (S : Type) [CommRing S] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Module.Flat R S] [Algebra.QuasiFinite R S] : Nonempty (S →ₐ[R] R) := by
  have : Module.FaithfullyFlat R S := .of_flat_of_isLocalHom
  have : Module.Finite K (K ⊗[R] S) := .of_quasiFinite
  obtain ⟨I,hI⟩ := Ideal.exists_maximal (K ⊗[R] S)
  let g : K ⊗[R] S →ₐ[K] K := IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ K I)
  let f := (g.restrictScalars R).comp Algebra.TensorProduct.includeRight
  let e := AlgEquiv.ofInjective (Algebra.ofId R K) (IsFractionRing.injective R K)
  refine ⟨e.symm.toAlgHom.comp (f.codRestrict _ fun x => ?_)⟩
  change ∃ a, algebraMap R K a = f x
  by_cases hx : f x = 0
  · exact ⟨0,by rw [hx,map_zero]⟩
  obtain h|⟨a,r⟩ := ValuationRing.isInteger_or_isInteger R (f x)
  · exact h
  obtain h|h := isUnit_or_isUnit_one_sub_self (algebraMap R S a * x)
  · obtain ⟨b,rfl⟩ := isUnit_of_map_unit (algebraMap R S) a (IsUnit.mul_iff.mp h).1
    refine ⟨↑b⁻¹, ?_⟩
    rw [← inv_inv (f x), ← r]
    simp
  · have := h.map f
    simp [r,hx] at this


include K in
set_option backward.isDefEq.respectTransparency false in
lemma val_lift_scheme {X : Scheme} (u : X ⟶ Spec (.of R)) [Flat u] [LocallyQuasiFinite u]
    (x : X) (hx : u x = closedPoint R) :
    ∃ s, s ≫ u = 𝟙 _ ∧ s (closedPoint R) = x := by
  let S := X.presheaf.stalk x
  let i : Spec S ⟶ X := X.fromSpecStalk x
  let a : R →+* S := spPreimage (R:=R) (S:=S) (i ≫ u)
  let := a.toAlgebra
  have h : spMap a = i ≫ u := spMap_spPreimage _
  have e : i (closedPoint S) = x := Scheme.fromSpecStalk_closedPoint
  have : IsLocalHom (algebraMap R S) := by
    rw [isLocalHom_iff_comap_closedPoint]
    change spMap a _ = _
    rw [h, Scheme.Hom.comp_apply]
    exact (congrArg u e).trans hx
  have : Module.Flat R S := by
    change a.Flat
    apply (HasRingHomProperty.Spec_iff (P := @Flat) (φ := CommRingCat.ofHom a)).mp
    change Flat (spMap a)
    rw [h]
    unfold i
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
    have : Flat (Spec.map (u.stalkMap x)) := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (Flat.stalkMap u x)
    have : IsIso ((Spec (.of R)).fromSpecStalk (u x)) := by
      rw [hx, ← Spec_stalkClosedPointIso]
      infer_instance
    infer_instance
  have : Algebra.QuasiFinite R S := by
    rw [← RingHom.quasiFinite_algebraMap]
    apply (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite) (φ := CommRingCat.ofHom a)).mp
    change LocallyQuasiFinite (spMap a)
    rw [h]
    exact Scheme.Hom.quasiFiniteAt_iff.mp (u.quasiFiniteAt x)
  obtain ⟨g⟩ := val_lift_ring (R := R) K S
  have : IsLocalHom g.toRingHom := .of_surjective _ fun b => ⟨_,g.commutes b⟩
  refine ⟨spMap g.toRingHom ≫ i, ?_,?_⟩
  · rw [Category.assoc, ← h, ← spMap_comp,show g.toRingHom.comp a = .id R from g.comp_algebraMap, spMap_id]
  · rw [Scheme.Hom.comp_apply, show spMap g.toRingHom _ = _ from comap_closedPoint g.toRingHom]
    exact e


lemma openImmersion_of_section {X Y : Scheme} (u : X ⟶ Y)
    [FormallyUnramified u] [LocallyOfFiniteType u] (s : Y ⟶ X) (h : s ≫ u = 𝟙 _) :
    IsOpenImmersion s := by
  let P : MorphismProperty Scheme := @IsOpenImmersion
  have : P.HasOfPostcompProperty P.diagonal := by
    unfold P
    rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
  apply P.of_postcomp (W' := P.diagonal) s u
  · exact inferInstanceAs (IsOpenImmersion (pullback.diagonal u))
  · rw [h]; exact inferInstanceAs (IsOpenImmersion (𝟙 Y))


namespace Sch.NatHom

variable {X Y : Sch S} {f : S →+* R}

omit [IsDomain R] [ValuationRing R] in
private lemma of_section (u : X ⟶ Y) (y : Y.pt f)
    (s : Spec (.of R) ⟶ pullback (Y.probe y) u.scheme.left)
    (hs : s ≫ pullback.fst _ _ = 𝟙 _) :
    ∃ x : X.pt f, u.app f x = y ∧ X.probe x = s ≫ pullback.snd _ _ := by
  have e : (s ≫ pullback.snd _ _) ≫ u.scheme.left = Y.probe y := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc,hs, Category.id_comp]
  obtain ⟨x,hx⟩ := exists_probe_of_over (f:=f) (s ≫ pullback.snd _ _)
    (by rw [← Over.w u.scheme, ← Category.assoc,e,probe_over])
  exact ⟨x, Y.probe_injective (by rw [probe_app,hx,e]),hx⟩

include K in
lemma val_lift_of_mem (u : X ⟶ Y)
    [Flat u.scheme.left] [LocallyQuasiFinite u.scheme.left]
    (y : Y.pt f) (hy : Y.support y ∈ Set.range u.scheme.left) :
    ∃ x, u.app f x = y := by
  have hz : closedPoint R ∈ Set.range (pullback.fst (Y.probe y) u.scheme.left) := by
    rw [Scheme.Pullback.range_fst]
    exact hy
  obtain ⟨z,hz⟩ := hz
  obtain ⟨s,hs,_⟩ := val_lift_scheme K _ z hz
  obtain ⟨x,hx,_⟩ := of_section u y s hs
  exact ⟨x,hx⟩


include K in
lemma val_lift (u : X ⟶ Y) [Etale u.scheme.left]
    [IsLocalRing T] (i : R →+* T) [IsLocalHom i] {g : S →+* T} (hi : i.comp f = g)
    (y : Y.pt f) (z : X.pt g) (h : Y.map i hi y = u.app g z) :
    ∃ x, u.app f x = y ∧ X.map i hi x = z := by
  have w := congrArg Y.probe h
  rw [probe_map,probe_app] at w
  let t := pullback.lift _ _ w
  have ht : t ≫ pullback.fst _ _ = spMap i := pullback.lift_fst ..
  have := Krull.lqf_unramified u.scheme.left
  obtain ⟨s,hs,he⟩ := val_lift_scheme (R:=R) K (pullback.fst (Y.probe y) u.scheme.left)
    (t (closedPoint T)) (by rw [← Scheme.Hom.comp_apply,ht]; exact comap_closedPoint i)
  obtain ⟨x,hx,r⟩ := of_section u y s hs
  refine ⟨x,hx,X.probe_injective ?_⟩
  rw [probe_map,r, ← Category.assoc]
  suffices spMap i ≫ s = t by rw [this]; exact pullback.lift_snd ..
  have := openImmersion_of_section _ s hs
  have hh : Set.range t ⊆ Set.range s := by
    rintro _ ⟨a,rfl⟩
    exact ((specializes_closedPoint a).map t.continuous).mem_open
      s.isOpenEmbedding.isOpen_range ⟨_,he⟩
  have eq := IsOpenImmersion.lift_fac s t hh
  rw [← eq, Category.assoc, hs,Category.comp_id] at ht
  rw [← ht,eq]

end Sch.NatHom

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
