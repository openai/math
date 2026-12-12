module

import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
public import OAI.AlgebraicGeometry.ZilberPink.AG.ImmZ
import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots
import OAI.NumberTheory.Transcendence.Geo.An.SFT

/-!
# Locally closed subvarieties

For `s : Set X` locally closed, get a variety structure on `↥s`
by providing `[Fact (ZLC s)]`.

Following `OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.Subtype`, in particular the subscheme
construction.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

theorem exists_reduced_sub {K : Type} [Field K] (A : SchFT K) (t : Set A.X)
    (ht : IsLocallyClosed t) :
    ∃ (B : SchFT K) (i : B ⟶ A), IsReduced B.X ∧ IsImmersion i.hom ∧ range i.hom = t := by
  obtain ⟨u,v,hu,hv,rfl⟩ := ht
  let U : A.X.Opens := ⟨u, hu⟩
  let V : TopologicalSpace.Closeds U.toScheme := ⟨_, hv.preimage U.ι.continuous⟩
  let I := Scheme.IdealSheafData.vanishingIdeal V
  let i := I.subschemeι ≫ U.ι
  have : QuasiCompact U.ι := by infer_instance
  have : IsSFT i := {}
  refine ⟨⟨_, i ≫ A.π⟩, ⟨i,rfl⟩, ?_, show IsImmersion i from inferInstance, ?_⟩
  · change IsReduced I.subscheme; infer_instance
  · change range (U.ι ∘ I.subschemeι) = _
    rw [range_comp, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    change _ '' (_ ⁻¹' v) = u ∩ v
    rw [image_preimage_eq_inter_range, Scheme.Opens.range_ι, inter_comm]
    rfl

variable {X Y : Type} [Var X] [Var Y]

structure SubData (s : Set X) where
  A : SchFT ℂ
  i : A ⟶ model X
  e : s ≃ A.ratPt
  red : IsReduced A.X
  imm : IsImmersion i.hom
  ipt (x : s) : i.pt (e x) = points X x.val

lemma SubData.exists (s : Set X) (hs : ZLC s) : Nonempty (SubData s) := by
  obtain ⟨A,i,r,h,hi⟩ := exists_reduced_sub _ _ hs.sch_lc
  let f (x : A.ratPt) := (points X).symm (i.pt x)
  have hf (x) : points X (f x) = i.pt x := (points X).apply_symm_apply _
  have hfs (x) : f x ∈ s := by
    apply hs.zk.preimage_sch.subset
    rw [← hi, mem_preimage, supp, hf]
    exact ⟨x.val.support, rfl⟩
  let e : A.ratPt ≃ s := Equiv.ofBijective (fun x => ⟨f x, hfs x⟩) ⟨by
      intro x y hxy
      exact (i.isEmbedding_pt _).injective (by
        rw [← hf, ← hf, show f x = f y from congrArg Subtype.val hxy]),
    by
      rintro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := (i.ratPt_mem_range (points X x)).mpr (hi.symm.subset
        (hs.zk.preimage_sch.symm.subset hx))
      exact ⟨y, Subtype.ext ((points X).injective ((hf y).trans hy))⟩⟩
  refine ⟨A, i, e.symm, r, h, fun x => ?_⟩
  rcases e.surjective x with ⟨x,rfl⟩
  rw [Equiv.symm_apply_apply]
  exact (hf x).symm

def subData (s : Set X) [h : Fact (ZLC s)] : SubData s :=
  Classical.choice (SubData.exists s h.out)

instance subtypeVar (s : Set X) [Fact (ZLC s)] : Var ↥s :=
  let d := subData s
  { model := d.A
    points := d.e
    model_reduced := d.red
    hol_points := fun x => by
      have := d.imm
      apply d.i.regAt_pt_comp_iff.mp
      simp_rw [d.ipt]
      exact (regAt_points _).comp regAt_subtype_val
    hol_points_symm := fun x => by
      apply regAt_subtype.mpr
      apply points_regAt_comp_iff.mp
      simp_rw [← d.ipt, Equiv.apply_symm_apply]
      exact d.i.regAt_pt _ }

variable {s : Set X} [Fact (ZLC s)]

lemma imm_val : Imm (Subtype.val : s → X) :=
  .mk (subData s).i (subData s).ipt (subData s).imm

@[fun_prop] lemma morph_val : Morph (Subtype.val : s → X) := imm_val.morph

lemma morph_subtype_iff {f : Y → s} : Morph f ↔ Morph (fun y => (f y).val) :=
  imm_val.morph_comp_iff.symm

@[fun_prop] lemma Morph.subtype_mk {f : Y → X} (hf : Morph f) (h : ∀ y, f y ∈ s) :
    Morph (fun y => (⟨f y,h y⟩ : s)) := morph_subtype_iff.mpr hf

lemma ZO.openImm_val (h : ZO s) : OpenImm (Subtype.val : s → X) :=
  imm_val.openImm (by rwa [Subtype.range_val])

lemma ZC.closedImm_val (h : ZC s) : ClosedImm (Subtype.val : s → X) :=
  imm_val.closedImm (by rwa [Subtype.range_val])

lemma ZLC.image {t : Set Y} (h : ZLC t) {f : Y → X} (hf : Imm f) : ZLC (f '' t) := by
  have : Fact (ZLC t) := ⟨h⟩
  rw [← Subtype.range_val (s := t), ← range_comp]
  exact (hf.comp imm_val).zlc_range

end OAI.AlgebraicGeometry.ZilberPink.AG
