/-
Credits below for short Mathlib adaptations. Notices are for source files only
(not authors of this file); license copy: `LICENSE` at the repository root.

`eventually_empty` adapts a proof fragment (with changes) from
Mathlib.Topology.Constructible as noted in situ:

Copyright (c) 2024 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies

`formallySmooth_of_retractions` adapts a proof fragment (with changes) from
Mathlib.RingTheory.Smooth.Basic as noted in situ:

Copyright (c) 2022 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadProper
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Infinitesimal criteria and spreading out smoothness
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace LiftTest

def infinitesimal : LiftTest where
  good f := Function.Surjective f ∧ RingHom.ker f ^ 2 = ⊥

lemma infinitesimal_stable : infinitesimal.Stable :=
  fun _ _ _ _ _ _ _ _ _ hf =>
    ⟨Ultra.map_surjective _ _ (fun i => (hf i).1), Ultra.map_ker_sq _ _ (fun i => (hf i).2)⟩

open IsLocalRing

lemma infinitesimal_isLocalHom {g : R →+* S} (h : infinitesimal.good g) : IsLocalHom g := by
  constructor
  intro x hx
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
  obtain ⟨y,rfl⟩ := h.1 y
  have e : 1 - x * y ∈ RingHom.ker g := by rw [RingHom.mem_ker, map_sub, map_one, map_mul, hy, sub_self]
  have p := Ideal.pow_mem_pow e 2
  rw [h.2] at p
  have q := (IsNilpotent.mk _ _ p).isUnit_one_sub
  rw [sub_sub_cancel] at q
  exact isUnit_of_mul_isUnit_left q

lemma ring_lift {f : R →+* S} (hf : f.FormallySmooth)
    {g : T →+* U} (hg : infinitesimal.good g)
    (x : S →+* U) (y : R →+* T) (w : x.comp f = g.comp y) :
    ∃ z : S →+* T, g.comp z = x ∧ z.comp f = y := by
  let := f.toAlgebra
  let := y.toAlgebra
  let := (g.comp y).toAlgebra
  let x' : S →ₐ[R] U := ⟨x, RingHom.congr_fun w⟩
  let g' : T →ₐ[R] U := ⟨g, fun _ => rfl⟩
  have : Algebra.FormallySmooth R S := hf
  obtain ⟨z,hz⟩ : ∃ z : S →ₐ[R] T, g'.comp z = x' :=
    ⟨_,Algebra.FormallySmooth.comp_liftOfSurjective x' g' hg.1 ⟨2,hg.2⟩⟩
  exact ⟨_, congrArg AlgHom.toRingHom hz, RingHom.ext z.commutes⟩


/-- Detect formal smoothness with square-zero extensions of the algebra itself. -/
lemma formallySmooth_of_retractions [IsLocalRing S] (f : R →+* S)
    (h : ∀ (A : Type) [CommRing A] [IsLocalRing A] (g : A →+* S),
      infinitesimal.good g → ∀ y : R →+* A, g.comp y = f →
      ∃ z : S →+* A, g.comp z = RingHom.id S ∧ z.comp f = y) :
    f.FormallySmooth := by
  let := f.toAlgebra
  have split {A : Type} [CommRing A] [Algebra R A] (g : A →ₐ[R] S)
      (hg : infinitesimal.good g.toRingHom) : ∃ z, g.comp z = AlgHom.id R S := by
    have := infinitesimal_isLocalHom hg
    have := g.toRingHom.domain_isLocalRing
    obtain ⟨z,hz,hz'⟩ := h A _ hg (algebraMap R A) (RingHom.ext g.commutes)
    exact ⟨⟨z,RingHom.congr_fun hz'⟩,AlgHom.ext (RingHom.congr_fun hz)⟩
  -- As in mathlib Algebra.FormallySmooth.of_comp_surjective,
  -- test on a square-zero thickening in a polynomial algebra.
  let E := Algebra.Generators.self R S
  let p : E.Ring →ₐ[R] S := IsScalarTower.toAlgHom R _ _
  apply (Algebra.FormallySmooth.iff_split_surjection p E.algebraMap_surjective).mpr
  refine split _ ⟨?_,?_⟩
  · exact Ideal.Quotient.lift_surjective_of_surjective _ _ E.algebraMap_surjective
  · rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]


variable {X Y : Scheme.{0}} (f : X ⟶ Y) {p : X}

lemma exists_stalk_factor [IsLocalRing R] (x : Spec (.of R) ⟶ X)
    (hp : x (closedPoint R) = p) :
    ∃ z : X.presheaf.stalk p →+* R, spMap z ≫ X.fromSpecStalk p = x := by
  subst p
  have : IsLocalRing (CommRingCat.of R) := inferInstanceAs (IsLocalRing R)
  exact ⟨(Scheme.stalkClosedPointTo x).hom, Scheme.Spec_stalkClosedPointTo_fromSpecStalk x⟩

lemma stalk_comp (z : X.presheaf.stalk p →+* R) :
    spMap (z.comp (f.stalkMap p).hom) ≫ Y.fromSpecStalk (f p) =
      (spMap z ≫ X.fromSpecStalk p) ≫ f := by
  rw [spMap_comp, Category.assoc, Category.assoc]
  exact congrArg _ (Scheme.SpecMap_stalkMap_fromSpecStalk f)

lemma infinitesimal_existence (h : ∀ p, (f.stalkMap p).hom.FormallySmooth) :
    infinitesimal.existence f := by
  intro A B _ _ _ _ g hg x y sq
  let p := x (closedPoint B)
  have := infinitesimal_isLocalHom hg
  have e : (spMap g) (closedPoint B) = closedPoint A := comap_closedPoint g
  have hy : y (closedPoint A) = f p := by
    rw [← e, ← Scheme.Hom.comp_apply, ← sq.w]; rfl
  obtain ⟨x',hx⟩ := exists_stalk_factor (p := p) x rfl
  obtain ⟨y',hy'⟩ := exists_stalk_factor y hy

  have w : x'.comp (f.stalkMap p).hom = g.comp y' := by
    apply spMap_injective
    rw [← cancel_mono (Y.fromSpecStalk (f p)), stalk_comp, hx, sq.w,
      spMap_comp, Category.assoc, hy']
  obtain ⟨z,hz₁,hz₂⟩ := ring_lift (h p) hg x' y' w
  refine ⟨⟨⟨spMap z ≫ X.fromSpecStalk p, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, ← spMap_comp, hz₁, hx]
  · rw [← stalk_comp, hz₂, hy']

set_option backward.isDefEq.respectTransparency false in
lemma infinitesimal_existence_iff :
    infinitesimal.existence f ↔ ∀ p, (f.stalkMap p).hom.FormallySmooth := by
  refine ⟨?_, infinitesimal_existence f⟩
  intro h p
  apply formallySmooth_of_retractions
  intro A _ _ g hg y hy
  have sq : CommSq (X.fromSpecStalk p) (spMap g) f (spMap y ≫ Y.fromSpecStalk (f p)) := by
    constructor
    rw [← Category.assoc, ← spMap_comp, hy]
    exact (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm
  obtain ⟨z,hz₁,hz₂⟩ := (h A _ g hg sq).exists_lift
  have := infinitesimal_isLocalHom hg
  have e : (spMap g) (closedPoint _) = closedPoint A := comap_closedPoint g
  obtain ⟨z,rfl⟩ := exists_stalk_factor (p := p) z
    (by rw [← e, ← Scheme.Hom.comp_apply, hz₁]; exact Scheme.fromSpecStalk_closedPoint)

  refine ⟨z, spMap_injective ?_, spMap_injective ?_⟩
  · rw [← cancel_mono (X.fromSpecStalk p), spMap_comp, Category.assoc, hz₁,
      spMap_id, Category.id_comp]
  · rw [← cancel_mono (Y.fromSpecStalk (f p)), stalk_comp, hz₂]

lemma infinitesimal_smooth [LocallyOfFinitePresentation f] :
    infinitesimal.existence f ↔ Smooth f := by
  rw [infinitesimal_existence_iff, ← Scheme.Hom.smoothLocus_eq_top_iff, ← top_le_iff]
  exact ⟨fun h x _ => h x, fun h x => h (Set.mem_univ x)⟩


end LiftTest

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

/-- Cancellation criterion for local finite presentation. -/
lemma lfp_of_comp {Z : Scheme.{0}} (g : Y ⟶ Z) [LocallyOfFiniteType g]
    (h : LocallyOfFinitePresentation (f ≫ g)) : LocallyOfFinitePresentation f := by
  wlog hZ : IsAffine Z generalizing X Y Z
  · refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top _
      (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top Z))).mpr (fun U =>
      this _ (g ∣_ U.1) ?_ U.2)
    rw [← morphismRestrict_comp]
    exact IsZariskiLocalAtTarget.restrict h _
  refine ⟨fun {V} hV {W} hW e => RingHom.FinitePresentation.of_comp_finiteType
    (g.appLE ⊤ V (by simp)).hom ?_ (g.finiteType_appLE (isAffineOpen_top _) hV _)⟩
  rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
  exact Scheme.Hom.finitePresentation_appLE _ (isAffineOpen_top _) hW _

lemma lfp_diagonal [LocallyOfFiniteType f] :
    LocallyOfFinitePresentation (pullback.diagonal f) :=
  lfp_of_comp _ (pullback.fst f f) (by rw [pullback.diagonal_fst]; infer_instance)


namespace LiftTest

lemma uniqueness_iff_existence_diagonal (P : LiftTest) :
    P.uniqueness f ↔ P.existence (pullback.diagonal f) := by
  constructor
  · intro h A B _ _ _ _ g hg x y sq
    let p := pullback.fst f f
    let q := pullback.snd f f
    have hp : spMap g ≫ y ≫ pullback.fst f f = x := by
      rw [← sq.w_assoc, pullback.diagonal_fst, Category.comp_id]
    have hq : spMap g ≫ y ≫ pullback.snd f f = x := by
      rw [← sq.w_assoc, pullback.diagonal_snd, Category.comp_id]
    have sq' : CommSq x (spMap g) f ((y ≫ p) ≫ f) := ⟨by rw [← Category.assoc, hp]⟩
    have e : y ≫ p = y ≫ q := congrArg CommSq.LiftStruct.l ((h A B g hg sq').allEq
      ⟨_,hp,rfl⟩ ⟨_,hq,by rw [Category.assoc, ← pullback.condition, Category.assoc]⟩)
    refine ⟨⟨⟨y ≫ p, hp, pullback.hom_ext ?_ ?_⟩⟩⟩
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]; exact e
  · intro h A B _ _ _ _ g hg x y sq
    constructor
    rintro ⟨l,p,q⟩ ⟨l',p',q'⟩
    let z := pullback.lift l l' (q.trans q'.symm)

    have pfst : z ≫ pullback.fst f f = l := pullback.lift_fst _ _ _
    have psnd : z ≫ pullback.snd f f = l' := pullback.lift_snd _ _ _
    have s : CommSq x (spMap g) (pullback.diagonal f) z := by
      refine ⟨pullback.hom_ext ?_ ?_⟩
      · rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id, pfst, p]
      · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id, psnd, p']
    obtain ⟨v,_,hv⟩ := (h A B g hg s).exists_lift
    have e : l = l' := by
      rw [← pfst, ← psnd, ← hv, Category.assoc, Category.assoc,
        pullback.diagonal_fst, pullback.diagonal_snd]
    cases e
    rfl

lemma infinitesimal_unramified [LocallyOfFiniteType f] :
    infinitesimal.uniqueness f ↔ FormallyUnramified f := by
  have := lfp_diagonal f
  rw [uniqueness_iff_existence_diagonal, infinitesimal_smooth]
  constructor
  · intro _
    have := IsOpenImmersion.of_flat_of_mono (pullback.diagonal f)
    infer_instance
  · intro _
    have : IsOpenImmersion (pullback.diagonal f) := inferInstance
    infer_instance

end LiftTest

open LiftTest

lemma spreadable_smooth : Spreadable @Smooth :=
  infinitesimal_stable.existence.congr (fun f _ _ _ => infinitesimal_smooth f)

lemma spreadable_formallyUnramified : Spreadable @FormallyUnramified :=
  infinitesimal_stable.uniqueness.congr (fun f _ _ _ => infinitesimal_unramified f)


lemma spreadable_etale : Spreadable @Etale := by
  apply (spreadable_smooth.inf spreadable_formallyUnramified).congr
  intro _ _ f _ _ _
  change Smooth f ∧ FormallyUnramified f ↔ Etale f
  constructor
  · rintro ⟨_,_⟩; exact Etale.of_formallyUnramified_of_flat f
  · intro _; exact ⟨inferInstance,inferInstance⟩


/-! ## Some other spreadable properties -/

open Filter Sch

section

variable {X' Y' Z' : Sch R}

lemma Sch.FP.fiberProd (hX : X'.FP) (hY : Y'.FP) (hZ : Z'.FP)
    (u : X' ⟶ Z') (v : Y' ⟶ Z') :
    (X'.fiberProd u v).FP := by
  have s := (fiberSquare u v).scheme
  obtain ⟨l,q,r⟩ := hX.map_fp hZ u
  have := MorphismProperty.of_isPullback s l
  have := MorphismProperty.of_isPullback s q
  have := MorphismProperty.of_isPullback s r
  exact hY.of_map (fiberSnd u v)

lemma RingNet.Base.eventually_bc_eq {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {D : RingNet I S} {a : R →+* S} (b : D.Base a)
    [QuasiCompact X'.scheme.hom] [LocallyOfFiniteType Y'.scheme.hom]
    {u v : X' ⟶ Y'} (h : u.bc a = v.bc a) :
    ∀ᶠ i in atTop, u.bc (b.of i) = v.bc (b.of i) := by
  obtain ⟨i,hi⟩ := b.exists_bc_eq h
  exact eventually_atTop.mpr ⟨i, fun _ e => by
    rw [← b.map_of e]; exact congrArg (fun f => NatHom.bc f (D.map e)) hi⟩

end


lemma spreadable_mono : Spreadable (MorphismProperty.monomorphisms _) := by
  constructor
  intro R S I _ _ _ _ _ D a b X Y hX hY u hu
  have := (mono_scheme_iff _).mp hu
  have := (hX.fiberProd hX hY u u).qc
  have := hX.lfp
  have e := (cancel_mono _).mp (((fiberSquare u u).bc a).pb.w)
  refine (b.eventually_bc_eq e).mono (fun i ei => (mono_scheme_iff _).mpr ⟨?_⟩)
  intro _ x y h
  obtain ⟨l,rfl,rfl⟩ := ((fiberSquare u u).bc (b.of i)).pb.exists_lift x y h
  rw [ei]

lemma spreadable_isOpenImmersion : Spreadable @IsOpenImmersion := by
  apply (spreadable_mono.inf spreadable_smooth).congr
  intro _ _ f _ _ _
  change Mono f ∧ Smooth f ↔ _
  constructor
  · rintro ⟨_,_⟩; exact IsOpenImmersion.of_flat_of_mono f
  · intro _; exact ⟨inferInstance,inferInstance⟩


namespace RingNet.Base

open Opposite Topology

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
variable {D : RingNet I S} {a : R →+* S} (b : D.Base a) {V : Sch R}

set_option backward.isDefEq.respectTransparency false in
lemma eventually_le_open (P Q : V.scheme.left.Opens) (hp : IsCompact (P : Set V.scheme.left))
    (h : V.bcProj a ⁻¹ᵁ P ≤ V.bcProj a ⁻¹ᵁ Q) :
    ∀ᶠ i in atTop, V.bcProj (b.of i) ⁻¹ᵁ P ≤ V.bcProj (b.of i) ⁻¹ᵁ Q := by
  let i : I := Classical.arbitrary _
  have : QuasiCompact (V.bcProj (b.of i)) :=
    MorphismProperty.of_isPullback (V.isPullback_bc (b.of i)).flip inferInstance
  rw [← V.bcProjMap_proj _ (b.ι_of i)] at h
  obtain ⟨j,g,hj⟩ := exists_map_preimage_le_map_preimage _ _ (b.isLimit V) (i := op i)
    (U := V.bcProj (b.of i) ⁻¹ᵁ P) (V := V.bcProj (b.of i) ⁻¹ᵁ Q)
    (QuasiCompact.isCompact_preimage _ P.2 hp) h
  have ej : V.bcProj (b.of j.unop) ⁻¹ᵁ P ≤ V.bcProj (b.of j.unop) ⁻¹ᵁ Q := by
    rw [← V.bcProjMap_proj _ (b.map_of g.unop.le)]
    exact hj
  exact eventually_atTop.mpr ⟨j.unop, fun k hjk => by
    rw [← V.bcProjMap_proj _ (b.map_of hjk)]
    exact (V.bcProjMap _ (b.map_of hjk)).preimage_mono ej⟩


lemma eventually_empty [CompactSpace V.scheme.left] {s : Set V.scheme.left}
    (hs : IsConstructible s) (h : V.bcProj a ⁻¹' s = ∅) :
    ∀ᶠ i in atTop, V.bcProj (b.of i) ⁻¹' s = ∅ := by
  -- Normal form also used in IsConstructible.induction_of_isTopologicalBasis.
  induction s, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    constructor
    · rintro x ⟨o,c⟩ y ⟨p,d⟩; exact ⟨o.union p,c.union d⟩
    · rintro x ⟨o,c⟩ y ⟨p,d⟩; exact ⟨o.inter p,c.inter_isOpen d p⟩
  | bot_mem => exact ⟨isOpen_empty,.empty⟩
  | top_mem => exact ⟨isOpen_univ,.univ⟩
  | sdiff s hs t ht =>
    rw [Set.preimage_sdiff, Set.sdiff_eq_empty] at h
    exact (b.eventually_le_open ⟨s,hs.1⟩ ⟨t,ht.1⟩ hs.2.isCompact h).mono
      (fun _ hi => by rw [Set.preimage_sdiff, Set.sdiff_eq_empty]; exact hi)
  | sup s _ t _ hs ht =>
    have h₁ : V.bcProj a ⁻¹' s = ∅ ∧ V.bcProj a ⁻¹' t = ∅ := sup_eq_bot_iff.mp h
    exact ((hs h₁.1).and (ht h₁.2)).mono (fun _ hi => sup_eq_bot_iff.mpr hi)

end RingNet.Base


lemma Sch.range_bc {X Y : Sch R} (u : X ⟶ Y) (a : R →+* S) :
    Set.range (u.bc a).scheme.left = Y.bcProj a ⁻¹' Set.range u.scheme.left := by
  have e := Scheme.image_preimage_eq_of_isPullback (isPullback_bcProj u a).flip Set.univ
  rwa [Set.preimage_univ, Set.image_univ, Set.image_univ] at e

lemma Sch.surj_bc_iff {X Y : Sch R} (u : X ⟶ Y) (a : R →+* S) :
    Surjective (u.bc a).scheme.left ↔ Y.bcProj a ⁻¹' (Set.range u.scheme.left)ᶜ = ∅ := by
  rw [surjective_iff, ← Set.range_eq_univ, Set.preimage_compl, Set.compl_empty_iff, range_bc]

open Topology

lemma spreadable_surjective : Spreadable @Surjective := by
  constructor
  intro R S I _ _ _ _ _ D a b X Y hX hY u hu
  obtain ⟨_,_,_⟩ := hX.map_fp hY u
  have := hY.compact
  have := hY.qsSpace
  have c := u.scheme.left.isConstructible_image IsConstructible.univ
  rw [Set.image_univ] at c
  exact (b.eventually_empty c.compl ((surj_bc_iff u a).mp hu)).mono
    (fun _ => (surj_bc_iff u _).mpr)

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
