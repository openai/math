module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadHom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.BinaryGlue
public import Mathlib.RingTheory.Extension.Presentation.Core

/-!
# Spreading out schemes of finite presentation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open Sch Filter

namespace Sch

section

variable {a : R →+* S} {b : R →+* T} {c : S →+* U}

/-- A map to the base changed affine from a commuting ring square. -/
def specSquare (d : T →+* U) (e : c.comp a = d.comp b) : spec c ⟶ (spec b).bc a where
  app f x := ⟨x.val.comp d, by rw [RingHom.comp_assoc, ← e, ← RingHom.comp_assoc, x.property]⟩
  naturality _ _ _ := rfl

def specBcPushout {d : T →+* U}
    (h : IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom b)
      (CommRingCat.ofHom c) (CommRingCat.ofHom d)) :
    spec c ≅ (spec b).bc a :=
  isoOfBijective (specSquare d (congrArg (·.hom) h.w)) (by
    intro V _ f
    constructor
    · intro x y e
      have : CommRingCat.ofHom x.val = CommRingCat.ofHom y.val := h.hom_ext
        (congrArg CommRingCat.ofHom (x.property.trans y.property.symm))
        (congrArg CommRingCat.ofHom (congrArg Subtype.val e))
      exact Subtype.ext (congrArg (·.hom) this)
    · intro x
      obtain ⟨k,hk,ek⟩ := h.exists_desc (CommRingCat.ofHom f) (CommRingCat.ofHom x.val)
        (congrArg CommRingCat.ofHom x.property.symm)
      exact ⟨⟨k.hom, congrArg (·.hom) hk⟩, Subtype.ext (congrArg (·.hom) ek)⟩)

end

open scoped TensorProduct in
def specBcTensor [Algebra R S] [Algebra R T] [Algebra S U]
    (e : S ⊗[R] T ≃ₐ[S] U) :
    (spec (algebraMap R T)).bc (algebraMap R S) ≅ spec (algebraMap S U) := by
  let d : T →+* U := e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  symm
  refine specBcPushout (d := d) ?_
  refine (CommRingCat.isPushout_tensorProduct R S T).of_iso (.refl _) (.refl _) (.refl _)
    e.toRingEquiv.toCommRingCatIso rfl rfl ?_ rfl
  ext x
  exact e.commutes x

end Sch

namespace RingNet

variable {I : Type} [Preorder I] (D : RingNet I S)

def Descends (X : Sch S) : Prop :=
  ∃ i, ∃ Y : Sch (D.obj i), Y.FP ∧ Nonempty (Y.bc (D.ι i) ≅ X)

lemma Descends.iso {D : RingNet I S} {X X' : Sch S}
    (h : D.Descends X) (e : X ≅ X') : D.Descends X' := by
  obtain ⟨i,Y,hy,⟨f⟩⟩ := h
  exact ⟨i,Y,hy,⟨f ≪≫ e⟩⟩

variable [IsDirectedOrder I] [Nonempty I]

lemma Descends.eventually {D : RingNet I S} {X : Sch S} (h : D.Descends X) :
    ∀ᶠ i in atTop, ∃ Y : Sch (D.obj i), Y.FP ∧ Nonempty (Y.bc (D.ι i) ≅ X) := by
  obtain ⟨i,Y,hy,e⟩ := h
  refine eventually_atTop.mpr ⟨i,fun j hij => ⟨_,hy.bc (D.map hij),?_⟩⟩
  change Nonempty (Y.bc ((D.ι j).comp (D.map hij)) ≅ X)
  rwa [D.ι_map]

omit [Nonempty I] in
lemma descends_of_tail (i) {X : Sch S} (h : (D.tail i).Descends X) :
    D.Descends X := by
  obtain ⟨j,h⟩ := h
  exact ⟨j.val,h⟩

lemma eventually_subset_range {A : Set S} (hA : A.Finite) :
    ∀ᶠ i in atTop, A ⊆ Set.range (D.ι i) := by
  have := hA.fintype
  have h : ∀ᶠ i in atTop, ∀ x : A, x.val ∈ Set.range (D.ι i) := by
    refine eventually_all.mpr (fun x => ?_)
    obtain ⟨i,y,e⟩ := D.surj x.val
    exact eventually_atTop.mpr ⟨i,fun _ hij => ⟨_,(D.ι_map_apply hij y).trans e⟩⟩
  exact h.mono (fun _ hi x hx => hi ⟨x,hx⟩)

private lemma descend_presentation [Algebra S T] {σ τ : Type} [Finite σ] [Finite τ]
    (P : Algebra.Presentation S T σ τ) :
    D.Descends (spec (algebraMap S T)) := by
  obtain ⟨i,h⟩ := (D.eventually_subset_range P.finite_coeffs).exists
  let := (D.ι i).toAlgebra
  let := ((algebraMap S T).comp (D.ι i)).toAlgebra
  have : IsScalarTower (D.obj i) S T := .of_algebraMap_eq fun _ => rfl
  have : P.HasCoeffs (D.obj i) := ⟨h⟩
  exact ⟨i,spec (algebraMap (D.obj i) (P.ModelOfHasCoeffs (D.obj i))),
    fp_spec _ (RingHom.finitePresentation_algebraMap.mpr inferInstance),
    ⟨specBcTensor (P.tensorModelOfHasCoeffsEquiv (D.obj i))⟩⟩

lemma spec_descends (f : S →+* T) (hf : f.FinitePresentation) :
    D.Descends (spec f) := by
  let := f.toAlgebra
  have : Algebra.FinitePresentation S T := hf
  exact D.descend_presentation (Algebra.Presentation.ofFinitePresentation S T)

end RingNet

namespace Sch.OpenSub

variable {X : Sch R} {a : R →+* S} {b : R →+* T} {c : R →+* U}

def bcMap (P : (X.bc a).OpenSub) (i : S →+* T) (h : i.comp a = b) :
    (X.bc b).OpenSub :=
  h ▸ (show (X.bc (i.comp a)).OpenSub from P.bc i)

variable (P : (X.bc a).OpenSub) (i : S →+* T) (h : i.comp a = b)

lemma opens_bcMap : (P.bcMap i h).opens = X.bcProjMap i h ⁻¹ᵁ P.opens := by
  subst b
  exact P.opens_bc i

lemma bcMap_bcMap (j : T →+* U) (k : j.comp b = c) :
    (P.bcMap i h).bcMap j k = P.bcMap (j.comp i) (ringHom_triangle h k) := by
  subst b c; rfl

lemma bcMap_congr {i j : S →+* T} {hi : i.comp a = b} {hj : j.comp a = b} (e : i = j) :
    P.bcMap i hi = P.bcMap j hj := by subst j; rfl

def QC (P : X.OpenSub) : Prop := IsCompact (P.opens : Set X.scheme.left)

lemma QC.bc {P : X.OpenSub} (hp : P.QC) (a : R →+* S) : (P.bc a).QC := by
  have : QuasiCompact (X.bcProj a) :=
    MorphismProperty.of_isPullback (X.isPullback_bc a).flip inferInstance
  rw [QC,opens_bc]
  exact QuasiCompact.isCompact_preimage _ P.opens.isOpen hp

lemma qc_bcMap (hp : P.QC) : (P.bcMap i h).QC := by subst b; exact hp.bc i

end Sch.OpenSub

namespace RingNet

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]

namespace Base

variable {D : RingNet I S} {a : R →+* S} (b : D.Base a) {X Y : Sch R}

lemma eventually_open {P : (X.bc a).OpenSub} (hp : P.QC) :
    ∀ᶠ i in atTop, ∃ Q : (X.bc (b.of i)).OpenSub, Q.QC ∧ Q.bcMap _ (b.ι_of i) = P := by
  obtain ⟨i,V,hV,e⟩ := exists_preimage_eq _ _ (b.isLimit X) P.opens hp
  let Q : (X.bc (b.of i.unop)).OpenSub := OpenSub.ofOpens V
  have hq : Q.QC := by
    rw [OpenSub.QC, show Q.opens = V from OpenSub.opens_ofOpens _]
    exact hV
  have eq : Q.bcMap _ (b.ι_of i.unop) = P := by
    apply OpenSub.opens_injective
    rw [OpenSub.opens_bcMap, show Q.opens = V from OpenSub.opens_ofOpens _]
    exact e
  refine eventually_atTop.mpr ⟨i.unop,fun j hij =>
    ⟨_,Q.qc_bcMap _ (b.map_of hij) hq,?_⟩⟩
  rw [OpenSub.bcMap_bcMap]
  exact (Q.bcMap_congr (D.ι_map hij)).trans eq

end Base
end RingNet

namespace SpreadGlue

-- Successively descend more of the gluing diagram.
variable {X Y : Sch R} (Z : Sch R)

/-- Glued by a specified isomorphism of open subschemes. -/
private def By (P : X.OpenSub) (Q : Y.OpenSub) (e : P.obj ⟶ Q.obj) : Prop :=
  ∃ (f : X ⟶ Z) (g : Y ⟶ Z), BinaryCover f g ∧ IsPullback P.ι (e ≫ Q.ι) f g

private def Along (P : X.OpenSub) (Q : Y.OpenSub) : Prop :=
  ∃ e : P.obj ≅ Q.obj, By Z P Q e.hom

variable {Z} {W : Sch R}

private lemma along_of_square {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsOpenImmersion p.scheme.left] [IsOpenImmersion q.scheme.left]
    (h : BinaryCover f g) (sq : IsPullback p q f g) :
    Along Z (OpenSub.ofHom p) (OpenSub.ofHom q) := by
  let e := OpenSub.isoOfHom p
  let d := OpenSub.isoOfHom q
  refine ⟨e.symm ≪≫ d,f,g,h,sq.of_iso e (.refl _) (.refl _) (.refl _) ?_ ?_ (by simp) (by simp)⟩
  · rw [Iso.refl_hom, Category.comp_id]; rfl
  · rw [Iso.refl_hom, Category.comp_id, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc]
    rfl

private lemma along_exists {f : X ⟶ Z} {g : Y ⟶ Z} (h : BinaryCover f g)
    (hx : X.FP) (hy : Y.FP) (hz : Z.FP) :
    ∃ (P : X.OpenSub) (Q : Y.OpenSub), P.QC ∧ Q.QC ∧ Along Z P Q := by
  have := h.left
  have := h.right
  have := hx.compact
  have := hy.compact
  have := hz.qsSpace
  let p := fiberFst f g
  let q := fiberSnd f g
  have sq : IsPullback p q f g := (fiberSquare f g).pb
  have : QuasiCompact p.scheme.left :=
    MorphismProperty.of_isPullback (pb_scheme sq).flip inferInstance
  have := QuasiCompact.compactSpace_of_compactSpace p.scheme.left
  have : IsOpenImmersion p.scheme.left :=
    MorphismProperty.of_isPullback (pb_scheme sq).flip inferInstance
  have : IsOpenImmersion q.scheme.left :=
    MorphismProperty.of_isPullback (pb_scheme sq) inferInstance
  refine ⟨_,_,?_,?_,along_of_square h sq⟩
  · rw [OpenSub.QC, OpenSub.opens_ofHom]
    exact isCompact_range p.scheme.left.continuous
  · rw [OpenSub.QC, OpenSub.opens_ofHom]
    exact isCompact_range q.scheme.left.continuous

private lemma descended {Z : Sch S} {a : R →+* S}
    (hx : X.FP) (hy : Y.FP)
    {P : X.OpenSub} {Q : Y.OpenSub} (hp : P.QC) (e : P.obj ≅ Q.obj)
    (hz : By Z (P.bc a) (Q.bc a) (e.hom.bc a)) :
    ∃ Z' : Sch R, Z'.FP ∧ Nonempty (Z'.bc a ≅ Z) := by
  obtain ⟨f,g,hz,sq⟩ := hz
  have : IsIso e.hom.scheme.left := (isIso_scheme_iff _).mpr inferInstance
  have : IsOpenImmersion (e.hom ≫ Q.ι).scheme.left := by
    rw [scheme_comp, Over.comp_left]; infer_instance
  obtain ⟨Z',f',g',h',sq'⟩ := BinaryCover.exists_glue P.ι (e.hom ≫ Q.ι)
  refine ⟨Z',h'.fp sq' hx hy (P.compactSpace_iff.mpr hp), ⟨?_⟩⟩
  have po := (h'.bc a).pushout ((PtPullback.of sq').bc a).pb
  exact po.isoIsPushout _ _ (hz.pushout sq)

section

-- Two transport lemmas to manage equality of the base ring maps.
variable {Z : Sch S} {a : R →+* T} {b : R →+* S} (i : T →+* S) (h : i.comp a = b)

private lemma by_transport {P : X.OpenSub} {Q : Y.OpenSub}
    (e : P.obj.bc a ⟶ Q.obj.bc a)
    (hz : By Z (P.bc b) (Q.bc b) (e.bcMap i h)) :
    By Z ((P.bc a).bc i) ((Q.bc a).bc i) (e.bc i) := by
  subst b; exact hz

private lemma along_transport {P : (X.bc a).OpenSub} {Q : (Y.bc a).OpenSub}
    (hz : Along Z (P.bcMap i h) (Q.bcMap i h)) :
    Along Z (P.bc i) (Q.bc i) := by
  subst b; exact hz

end

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
variable {D : RingNet I S} {a : R →+* S} (b : D.Base a)

include b
private lemma fixed_opens {Z : Sch S} (hx : X.FP) (hy : Y.FP)
    {P : X.OpenSub} {Q : Y.OpenSub} (hp : P.QC) (hq : Q.QC)
    (hz : Along Z (P.bc a) (Q.bc a)) : D.Descends Z := by
  obtain ⟨e,hz⟩ := hz
  rcases hx.openSub P hp with ⟨⟩
  rcases hy.openSub Q hq with ⟨⟩
  obtain ⟨i,e',he⟩ := (b.eventually_iso (X := P.obj) (Y := Q.obj) e).exists
  refine ⟨i, descended (hx.bc _) (hy.bc _) (P := P.bc (b.of i))
    (Q := Q.bc (b.of i)) (hp.bc _) e' ?_⟩
  apply by_transport (P := P) (Q := Q) _ (b.ι_of i) e'.hom
  rw [he]
  exact hz

private lemma fixed_charts {Z : Sch S} {f : X.bc a ⟶ Z} {g : Y.bc a ⟶ Z}
    (hx : X.FP) (hy : Y.FP) (hz : Z.FP) (h : BinaryCover f g) : D.Descends Z := by
  obtain ⟨P,Q,hp,hq,hpq⟩ := along_exists h (hx.bc _) (hy.bc _) hz
  obtain ⟨i,⟨P₀,hp₀,rfl⟩,Q₀,hq₀,rfl⟩ := ((b.eventually_open hp).and (b.eventually_open hq)).exists
  apply D.descends_of_tail i
  exact fixed_opens (D.tailBase i) (hx.bc _) (hy.bc _) hp₀ hq₀
    (along_transport _ (b.ι_of i) hpq)

end SpreadGlue

namespace RingNet

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]

/-- Any finitely presented scheme over the colimit descends to some level. -/
lemma descend_obj (D : RingNet I S) (Z : Sch S) (hz : Z.FP) :
    ∃ i, ∃ Z₀ : Sch (D.obj i), Z₀.FP ∧ Nonempty (Z₀.bc (D.ι i) ≅ Z) := by
  refine FP.induction D.Descends Descends.iso (fun f h => D.spec_descends f h) ?_ hz
  intro X Y Z f g h _ _ hz dx dy
  obtain ⟨i,⟨X₀,hx,⟨e⟩⟩,Y₀,hy,⟨d⟩⟩ := (dx.eventually.and dy.eventually).exists
  apply D.descends_of_tail i
  exact SpreadGlue.fixed_charts (D.tailBase i) hx hy hz (h.iso e d)

end RingNet
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
