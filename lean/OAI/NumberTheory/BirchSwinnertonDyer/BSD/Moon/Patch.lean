module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
Constructible loci on geometric points.

Note the image theorem `Patch.image`: no infinite transcendence
degree relative to residue fields is needed for existential
quantification over a constructible set.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry TopologicalSpace

set_option autoImplicit false

@[expose] public noncomputable section

namespace BSD.Moon

open Land

variable {X Y : Land} {f : X ⟶ Y}

abbrev Generic (x : X.Pt) := IsGenericPoint x.top Set.univ

theorem generic_exists (X : Land) [IrreducibleSpace X.scm] :
    ∃ x : X.Pt, Generic x := by
  obtain ⟨x,e⟩ := X.top_surjective (genericPoint X.scm)
  exact ⟨x, by rw [Generic, e]; exact genericPoint_spec _⟩

theorem Generic.mem_open {x : X.Pt} (h : Generic x) (U : X.scm.Opens)
    {y : X.Pt} (m : y.top ∈ U) : x.top ∈ U :=
  (h.mem_open_set_iff U.isOpen).mpr ⟨_,trivial,m⟩

private theorem image_dom {U V : Scheme.{0}} (f : U ⟶ V) :
    IsSchemeTheoreticallyDominant f.toImage := by
  have hi : IsIso f.toImage.imageι := by
    apply IsClosedImmersion.isIso_of_ker_eq (_ ≫ f.imageι) f.imageι _ rfl
    refine le_antisymm ?_ (Scheme.Hom.le_ker_comp _ _)
    rw [show f.imageι.ker = f.ker from Scheme.IdealSheafData.ker_subschemeι _]
    simpa using Scheme.Hom.le_ker_comp f.toImage.toImage (f.toImage.imageι ≫ f.imageι)
  exact ⟨(Scheme.isIso_subschemeι_iff_eq_bot _).mp hi⟩

/-- Zariski closure of a geometric point, as a pointed integral land. -/
theorem Land.Pt.envelope (x : X.Pt) :
    ∃ (Y : Land) (g : Y ⟶ X) (y : Y.Pt), AlgebraicGeometry.IsIntegral Y.scm ∧
      Cl g ∧ Generic y ∧ g y = x := by
  let Y := X.over x.scm.imageι
  let g : Y ⟶ X := arrow x.scm.imageι
  let y : Y.Pt := ⟨x.color, arrow x.scm.toImage⟩
  have e : y.scm = x.scm.toImage := arrow_scm _
  have : QuasiCompact x.scm := inferInstanceAs (QuasiCompact x.asArrow.scm)
  have h : Generic y := by
    rw [Generic, Pt.top, e]
    have hc : Set.range x.scm.toImage = {x.scm.toImage (IsLocalRing.closedPoint _)} :=
      Set.range_eq_singleton fun _ => congrArg _ (Subsingleton.elim _ _)
    exact (congrArg closure hc.symm).trans x.scm.toImage.denseRange.closure_eq
  have : IrreducibleSpace Y.scm := (irreducibleSpace_def _).mpr h.isIrreducible
  have := image_dom x.scm
  have : AlgebraicGeometry.IsReduced Y.scm :=
    IsSchemeTheoreticallyDominant.isReduced x.scm.toImage
  refine ⟨Y, g, y, isIntegral_of_irreducibleSpace_of_isReduced _, ?_, h, ?_⟩
  · unfold Cl g; rw [arrow_scm]; infer_instance
  · exact congrArg (Pt.mk x.color) (show y.asArrow ≫ g = x.asArrow from
      arrow_ext (by
        rw [comp_scm, asArrow_scm, e, show g.scm = _ from arrow_scm _, x.scm.toImage_imageι]; rfl))

open Topology

/-- Preimage of a constructible subset on underlying scheme. -/
def Patch (s : Set X.Pt) : Prop :=
  ∃ t : Set X.scm, IsConstructible t ∧ Pt.top ⁻¹' t = s

namespace Patch

variable {s s' : Set X.Pt}

protected theorem univ : Patch (Set.univ : Set X.Pt) :=
  ⟨_, .univ, rfl⟩

theorem compl (h : Patch s) : Patch sᶜ := by
  obtain ⟨_,h,rfl⟩ := h
  exact ⟨_,h.compl,rfl⟩

theorem union (h : Patch s) (h' : Patch s') : Patch (s ∪ s') := by
  obtain ⟨_,h,rfl⟩ := h; obtain ⟨_,h',rfl⟩ := h'
  exact ⟨_,h.union h',rfl⟩

theorem inter (h : Patch s) (h' : Patch s') : Patch (s ∩ s') := by
  obtain ⟨_,h,rfl⟩ := h; obtain ⟨_,h',rfl⟩ := h'
  exact ⟨_,h.inter h',rfl⟩

theorem opens (U : X.scm.Opens) : Patch {x : X.Pt | x.top ∈ U} :=
  ⟨_,(NoetherianSpace.isCompact _).isConstructible U.isOpen,rfl⟩

theorem iUnion {I : Type*} [Finite I] {s : I → Set X.Pt} (h : ∀ i, Patch (s i)) :
    Patch (⋃ i, s i) := by
  choose t c e using h
  exact ⟨_, .iUnion c, by simp only [Set.preimage_iUnion, e]⟩

theorem preimage (h : Patch s) (f : Y ⟶ X) : Patch (f ⁻¹' s) := by
  obtain ⟨t,h,rfl⟩ := h
  refine ⟨_, f.scm.isConstructible_preimage h, ?_⟩
  ext; simp

variable {x : X.Pt}

theorem spread (h : Patch s) (g : Generic x) (hx : x ∈ s) :
    ∃ U : X.scm.Opens, x.top ∈ U ∧ {y : X.Pt | y.top ∈ U} ⊆ s := by
  obtain ⟨t,h,rfl⟩ := h
  suffices h : ∃ U : X.scm.Opens, x.top ∈ U ∧ ∀ y ∈ U, x.top ∈ t ↔ y ∈ t by
    obtain ⟨U,m,h⟩ := h
    exact ⟨U,m,fun _ hy => (h _ hy).mp hx⟩
  clear hx
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact t o _ =>
    by_cases m : x.top ∈ t
    · exact ⟨⟨t,o⟩,m,fun _ hy => iff_of_true m hy⟩
    · exact ⟨⊤,trivial,fun _ _ => iff_of_false m fun hy =>
        m ((g.mem_open_set_iff o).mpr ⟨_,trivial,hy⟩)⟩
  | union s _ t _ hs ht =>
    obtain ⟨U,m,h⟩ := hs; obtain ⟨V,n,k⟩ := ht
    exact ⟨U ⊓ V, ⟨m,n⟩, fun _ hy => or_congr (h _ hy.1) (k _ hy.2)⟩
  | compl _ _ ih =>
    obtain ⟨U,m,h⟩ := ih
    exact ⟨U,m,fun _ hy => not_congr (h _ hy)⟩

theorem cut (h : Patch s) (g : Generic x) (hx : x ∈ s) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt), Op f ∧ f y = x ∧ Set.range f ⊆ s := by
  obtain ⟨U,m,h⟩ := h.spread g hx
  obtain ⟨y,e⟩ : x ∈ Set.range (X.ι U) := by simpa
  exact ⟨_,_,y,X.op_ι _,e, by rwa [range_ι]⟩

theorem refine (h : Patch s) (hx : x ∈ s) :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt), Imm f ∧ f y = x ∧ Set.range f ⊆ s := by
  obtain ⟨_,f,p,_,hf,g,rfl⟩ := x.envelope
  obtain ⟨_,g,q,hg,rfl,r⟩ := (h.preimage f).cut g hx
  refine ⟨_,_,q,hg.imm.comp hf.imm,rfl,?_⟩
  rintro _ ⟨_,rfl⟩
  exact r ⟨_,rfl⟩

theorem image (h : Patch s) (hf : Ft f) : Patch (f '' s) := by
  obtain ⟨t,ct,e⟩ := h
  refine ⟨_, f.scm.isConstructible_image ct, ?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,w⟩
    obtain ⟨x,rfl⟩ := X.top_surjective x
    obtain ⟨_,i,z,hi,rfl,r⟩ := (show Patch s from ⟨_,ct,e⟩).refine (x := x) (by rwa [← e])
    obtain ⟨z,e⟩ : y ∈ Set.range (i ≫ f) :=
      ((hi.ft.comp hf).mem_range y).mpr
        ⟨z.top,by rw [← apply_top, comp_apply, apply_top, w]⟩
    exact ⟨_,r ⟨_,rfl⟩,e⟩
  · rintro ⟨x,hx,rfl⟩
    rw [← e] at hx
    exact ⟨_,hx,(apply_top ..).symm⟩

theorem range (hf : Ft f) : Patch (Set.range f) := by
  simpa using Patch.univ.image hf

private theorem clopen {t : Set X.scm} (h : IsConstructible t) :
    IsClopen (X := WithConstructibleTopology X.scm) (WithTopology.ofTopology ⁻¹' t) := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact t o _ =>
    have c := NoetherianSpace.isCompact t
    constructor
    · rw [← isOpen_compl_iff, WithConstructibleTopology.isOpen_iff]
      exact (NoetherianSpace.isCompact _).isOpen_constructibleTopology_of_isClosed
        o.isClosed_compl
    · rw [WithConstructibleTopology.isOpen_iff]
      exact c.isOpen_constructibleTopology_of_isOpen o
  | union _ _ _ _ hs ht => exact hs.union ht
  | compl _ _ ih => exact ih.compl

variable {I : Type*}

theorem subcover {t : I → Set X.Pt} (h : ∀ i, Patch (t i)) (cov : ∀ x, ∃ i, x ∈ t i) :
    ∃ S : Finset I, ∀ x, ∃ i ∈ S, x ∈ t i := by
  choose U c e using h
  have cover : (Set.univ : Set (WithConstructibleTopology X.scm)) ⊆
      ⋃ i, WithTopology.ofTopology ⁻¹' U i := by
    rintro ⟨x⟩ -
    obtain ⟨x,rfl⟩ := X.top_surjective x
    obtain ⟨i,m⟩ := cov x
    rw [← e] at m
    exact Set.mem_iUnion.mpr ⟨i,m⟩
  obtain ⟨S,k⟩ := isCompact_univ.elim_finite_subcover _ (fun i => (clopen (c i)).isOpen) cover
  refine ⟨S,fun x => ?_⟩
  obtain ⟨i,m,r⟩ := Set.mem_iUnion₂.mp (@k (WithTopology.toTopology _ x.top) trivial)
  exact ⟨i,m,by rw [← e]; exact r⟩

theorem bound [Nonempty I] (t : I → X.Pt → Prop) (d : Directed (· ≤ ·) t)
    (cov : ∀ x, ∃ (s : Set X.Pt) (i : I), Patch s ∧ x ∈ s ∧ ∀ y ∈ s, t i y) :
    ∃ i, ∀ x, t i x := by
  choose s i c m k using cov
  obtain ⟨S,h⟩ := subcover c (fun x => ⟨_,m x⟩)
  obtain ⟨j,hj⟩ := d.finite_le (fun x : S => i x)
  refine ⟨j,fun x => ?_⟩
  obtain ⟨y,my,m⟩ := h x
  exact hj ⟨y,my⟩ x (k y x m)

end Patch
end BSD.Moon

end
end OAI.NumberTheory.BirchSwinnertonDyer
