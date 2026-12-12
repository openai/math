import OAI.Geometry.ExoticSphere.VertexCharge.MarkedPoints
import OAI.Geometry.ExoticSphere.VertexCharge.PeripheralClasses
import OAI.Geometry.Skein.TorusSlopes.LayerIsotopies

/-!
The product framing on a page bundle and the annular model determine the charge of an axial ribbon.
-/

/-! Axial wires and charge. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
open Skein
open scoped _root_.Manifold ContDiff
open Decomposition Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve
  OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

open scoped CohomologyCharts

variable {Y : Manifold.Collars.OrientedManifold 2}

private local instance : T2Space (body Y).X := (body Y).hausdorff

def productFrame (p : Configuration Y) : Frame (body Y).toOpenManifold :=
  pullFrame _ Prod.snd p.w

lemma productFrame_supp (p : Configuration Y) :
    TangleCategory.support (productFrame p) = univ ×ˢ (p.sites : Set Y.X) := by
  rw [← spot_support p]
  ext x
  simp only [productFrame, TangleCategory.support, pullFrame_snd, mem_ofPred_eq]
  change _ ↔ True ∧ p.w x.2 ≠ 0
  rw [true_and]
  apply not_congr
  constructor
  · intro h
    exact DFunLike.ext _ _ (fun v => DFunLike.congr_fun h (0, v))
  · intro h
    rw [h]
    rfl

lemma productFrame_tidy (p : Configuration Y) :
    CompactFraming _ (productFrame p) where
  frameRegularity x := (regularFrameAt_spot p _).pull_submersion smoothAt_snd (by rw [d_snd]; exact fun v => ⟨(0, v), rfl⟩)
  compact := by
    rw [productFrame_supp]
    exact isCompact_univ.prod (p.sites.finite_toSet.isCompact)

lemma charge_pull {m n : ℕ} {M : OpenManifold m} {N : OpenManifold n}
    [T2Space M.X] [T2Space N.X] {w : Frame N} (t : CompactFraming N w)
    {f : M.X → N.X} (hf : IsProperMap f) (sm : ∀ x, SmoothAt M N f x)
    (tr : ∀ x, f x ∈ TangleCategory.support w → Surjective (pullFrame M f w x)) :
    cohomologyClass M (pullFrame M f w) = pull hf 2 (cohomologyClass N w) := by
  have h : (phaseLine N w).pull f = phaseLine M (pullFrame M f w) :=
    Line.eqOn_univ.mp fun x _ => (t.frameRegularity _).phaseLine_pull (sm x) (tr x) .rfl
  exact of_pic (h ▸ t.pic.pull hf)

lemma productFrame_charge (p : Configuration Y) :
    cohomologyClass _ (productFrame p) =
      pull isProperMap_snd_of_compactSpace 2 (cohomologyClass _ p.w) := by
  exact charge_pull (tidy_spots p) isProperMap_snd_of_compactSpace
    (fun _ => smoothAt_snd) (fun _ hx => by
      rw [pullFrame_snd]
      exact ((regularFrameAt_spot p _).surjective hx).comp (fun v => ⟨(0, v), rfl⟩))

lemma productFrame_fits {a : Y.X} {l : Y.atlas.E ≃L[ℝ] Skein.Euclidean 2}
    {v : Y.atlas.E} {hv : v ≠ 0} (h : 0 < l v 0) :
    (Ribbon.axial _ a v hv).CompatibleFrame (productFrame (markedPoint a l)) where
  supp := by rw [productFrame_supp,Ribbon.axial_s]; ext; simp [markedPoint]; rfl
  good := by
    intro x hx
    rw [Ribbon.axial_v hx, productFrame, pullFrame_snd]
    have eq : x.2 = a := by rw [Ribbon.axial_s] at hx; exact hx
    rw [eq, markedPoint_at]
    exact h

lemma productFrame_exists (e : Manifold.Collars.OrientedEmbedding Y complexPlane) (a : Y.X)
    (v : Y.atlas.E)
    (hv : v ≠ 0) (n : ℤ) (hn : n = 1 ∨ n = -1) :
    ∃ p : Configuration Y, charge p = n ∧ (Ribbon.axial _ a v hv).CompatibleFrame
      (productFrame p) := by
  obtain ⟨l, h, k⟩ := markedPoint_choose e a v hv n hn
  exact ⟨markedPoint a l, (spots_degree e _).symm.trans k, productFrame_fits h⟩

def diskComplexPlane : Manifold.Collars.OrientedEmbedding orientedOpenDisk complexPlane :=
  ⟨Subtype.val, positive_disk, Subtype.val_injective⟩

variable {m : ℕ}

lemma twiceFree_of_coords {X A : Type} [TopologicalSpace X] [T2Space X]
    [AddCommGroup A] [IsAddTorsionFree A] (e : Hc X 2 ≃+ A) :
    NoTwoTorsion X := by
  intro x h
  apply e.injective
  rw [map_zero]
  have : (2 : ℕ) • e x = 0 := by rw [two_smul, ← map_add,h,map_zero]
  exact (smul_eq_zero.mp this).resolve_left (by decide)

lemma VertexModel.twiceFree {Z : Manifold.Collars.OrientedManifold 3} {b} (T : VertexModel Z b) :
    NoTwoTorsion Z.X := by
  cases b
  · exact twiceFree_of_coords (T.prodChargeClass rfl)
  · exact twiceFree_of_coords (T.cableChargeClass rfl)

end VertexCharge

end

end OAI.Geometry.ExoticSphere

/-! Charge of slopes. -/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
open Skein
open scoped _root_.Manifold ContDiff
open ExoticSphere.Decomposition Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve
  OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

open Skein.TorusSlopes ExoticSphere.Charge.Collar Manifold.TorusGluing
open scoped ExoticSphere.VertexCharge.CohomologyCharts

namespace ExoticSphere.VertexCharge

lemma drum_dir : thickenedTorus.orientation = oriTorusBand := by
  rw [Manifold.Collars.cylinder_orientation, AnnularWords.models.torus_dir]; rfl

abbrev annulus := AnnularWords.models.annulus

private local instance : T2Space VertexCharge.annulus.X := VertexCharge.annulus.hausdorff
private local instance : T2Space (body VertexCharge.annulus).X := (body VertexCharge.annulus).hausdorff
private local instance : T2Space smoothCircle.X := inferInstanceAs (T2Space Circle)
private local instance : CompactSpace smoothCircle.X := inferInstanceAs (CompactSpace Circle)
attribute [local instance] annulusBandLoc

def polarPlacement : Manifold.Collars.OrientedEmbedding VertexCharge.annulus orientedOpenDisk where
  f := polarInclusion
  preservesOrientation := by rw [AnnularWords.models.annulus_dir]; exact polarInclusion_pos
  inj := polarInclusion_open.injective

def annulusComplexPlane : Manifold.Collars.OrientedEmbedding VertexCharge.annulus complexPlane :=
  polarPlacement.comp diskComplexPlane

def annularPlacement :
    Manifold.Collars.OrientedEmbedding (body VertexCharge.annulus) thickenedTorus where
  f := reassociate
  inj := inj_reassociate
  preservesOrientation := by
    rw [drum_dir]
    change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.circleOrientation VertexCharge.annulus.orientation) _ _
    rw [AnnularWords.models.annulus_dir]
    exact (Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
        Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation).inverse
      (fun _ => rfl) (fun x => ⟨reassociate x, rfl⟩)

lemma annularPlacement_snd (z : Hc AnnulusBand 2) :
    torusBandChargeClass (push annularPlacement.embedding 2
        (pull isProperMap_snd_of_compactSpace 2 z)) =
      (annulusBandChargeClass z, 0) := by
  have e := torusBandChargeClass_angular 0 z
  rw [angular_apply, map_zero, map_zero, zero_add, map_zero] at e
  exact e

lemma annulusBandChargeClass_spots (p : Configuration VertexCharge.annulus) :
    annulusBandChargeClass (cohomologyClass _ p.w) = charge p := by
  have e := spots_degree annulusComplexPlane p
  have h :
      Manifold.Orientation.PreservesOrientation oriAnnulusBand complexPlane.orientation
        annulusComplexPlane.f :=
    polarInclusion_pos.comp positive_disk
  exact (annulusBandChargeClass_to_plane h (ef := annulusComplexPlane.embedding) _).symm.trans e

lemma torusBandChargeClass_productFrame (p : Configuration VertexCharge.annulus) :
    torusBandChargeClass (cohomologyClass _ (pushFrame annularPlacement (productFrame p))) =
      (charge p, 0) := by
  rw [(PushesFrame.canonical _ _).cohomologyClass_eq (productFrame_tidy p), productFrame_charge]
  exact (annularPlacement_snd _).trans (congrArg (fun z => (z, 0)) (annulusBandChargeClass_spots p))

lemma pen_annularPlacement {a : FramedSlope} (ha : a.slope = firstSlope) :
    a.axial.place annularPlacement = a.link :=
  FramedSlope.link_firstSlope ha

lemma torusBandChargeClass_turn_drum (t : TorusMatrix) (z : Hc TorusBand 2) :
    torusBandChargeClass (push (turn t).embedding 2 z) = transform t (torusBandChargeClass z) :=
  torusBandChargeClass_form t (fun _ _ => turn_chart t _) z

end ExoticSphere.VertexCharge

namespace Skein.TorusSlopes.FramedSlope

lemma existsFramingWithCharge_x {a : FramedSlope} (ha : a.slope = firstSlope) :
    ∃ w, CompactFraming _ w ∧ a.link.CompatibleFrame w ∧
      ExoticSphere.VertexCharge.torusBandChargeClass (cohomologyClass _ w) = firstSlope := by
  obtain ⟨p, h, k⟩ :=
    ExoticSphere.VertexCharge.productFrame_exists ExoticSphere.VertexCharge.annulusComplexPlane
      (a.base.2, a.height) (0, a.normalSpeed)
    (fun e => a.nonzero (congrArg Prod.snd e)) 1 (Or.inl rfl)
  refine ⟨_, (ExoticSphere.VertexCharge.productFrame_tidy p).pushesFrame
      ExoticSphere.VertexCharge.annularPlacement, ?_,
      (ExoticSphere.VertexCharge.torusBandChargeClass_productFrame p).trans ?_⟩
  · rw [← ExoticSphere.VertexCharge.pen_annularPlacement ha]
    exact k.place ExoticSphere.VertexCharge.annularPlacement
  · rw [h]; rfl

lemma exists_framing_with_charge (a : FramedSlope) :
    ∃ w, CompactFraming _ w ∧ a.link.CompatibleFrame w ∧
      ExoticSphere.VertexCharge.torusBandChargeClass (cohomologyClass _ w) = a.slope := by
  obtain ⟨t, _, r⟩ := a.primitive.turn
  have h : (a.twisted t⁻¹).slope = firstSlope :=
    show transform t⁻¹ a.slope = _ by rw [← r,move_inv]
  obtain ⟨w, hw, hwf, q⟩ := existsFramingWithCharge_x h
  refine ⟨_, hw.pushesFrame (turn t), ?_, ?_⟩
  · have e : (a.twisted t⁻¹).link.place (turn t) = a.link :=
      (turn_link ..).trans (congrArg link (twisted_inv t a))
    exact e ▸ hwf.place (turn t)
  · rw [(PushesFrame.canonical _ _).cohomologyClass_eq hw]
    exact (ExoticSphere.VertexCharge.torusBandChargeClass_turn_drum ..).trans
      ((congrArg (transform t) q).trans r)

end Skein.TorusSlopes.FramedSlope

namespace Skein.TorusSlopes.OrderedSlopes

lemma exists_framing_with_charge (s : OrderedSlopes) :
    ∃ w, CompactFraming _ w ∧ s.link.CompatibleFrame w ∧
      ExoticSphere.VertexCharge.torusBandChargeClass (cohomologyClass _ w) = s.slopes.sum := by
  induction s using OrderedSlopes.induction with
  | base =>
    rw [link_nil]
    exact ⟨0, CompactFraming.zero _, Ribbon.compatibleFrame_empty, by rw [cohomologyClass_zero, map_zero]; rfl⟩
  | step a t h ih =>
    obtain ⟨w, tw, fw, qw⟩ := a.exists_framing_with_charge
    obtain ⟨v, tv, fv, qv⟩ := ih
    rw [← link_one a] at fw
    have d : Disjoint (TangleCategory.support w) (TangleCategory.support v) := by rw [fw.supp,fv.supp]; exact h.disjoint
    rw [link_join]
    exact ⟨_, tw.add tv d, fw.union fv _, by rw [tw.cohomologyClass_add tv d, map_add, qw, qv]; rfl⟩

lemma accept (s : OrderedSlopes) :
    s.link.AdmitsFraming (ExoticSphere.VertexCharge.torusBandChargeClass.symm s.slopes.sum) := by
  obtain ⟨w, h, k, e⟩ := s.exists_framing_with_charge
  rw [← e, AddEquiv.symm_apply_apply]
  exact k.accept h

end Skein.TorusSlopes.OrderedSlopes

end

end OAI.Geometry
