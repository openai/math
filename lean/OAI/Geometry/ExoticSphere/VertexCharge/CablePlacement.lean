import OAI.Geometry.ExoticSphere.VertexCharge.ProductFraming

/-!
A disk in an annulus gives a cable placement with an explicit map on torus charge.
-/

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

open Skein.TorusSlopes
open scoped CohomologyCharts
attribute [local instance] annulusBandLoc

variable {Y Z : Manifold.Collars.OrientedManifold 2}

private local instance : T2Space (body Y).X := (body Y).hausdorff
private local instance : T2Space VertexCharge.annulus.X := VertexCharge.annulus.hausdorff

private local instance : T2Space (body VertexCharge.annulus).X := (body VertexCharge.annulus).hausdorff

def productPlacement (p : Manifold.Collars.OrientedEmbedding Y Z) :
    Manifold.Collars.OrientedEmbedding (body Y) (body Z) where
  f := Prod.map id p.f
  inj := injective_id.prodMap p.inj
  preservesOrientation := (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod p.preservesOrientation

lemma productPlacement_snd (p : Manifold.Collars.OrientedEmbedding Y Z) (z : Hc Y.X 2) :
    push (productPlacement p).embedding 2 (pull isProperMap_snd_of_compactSpace 2 z) =
      pull isProperMap_snd_of_compactSpace 2 (push p.embedding 2 z) :=
  push_snd p.embedding _

lemma productPlacement_d (p : Manifold.Collars.OrientedEmbedding Y Z) (z : (body Y).X)
    (x : smoothCircle.atlas.E) (v : Y.atlas.E) :
    derivAt (body Y).toOpenManifold (body Z).toOpenManifold (productPlacement p).f z (x, v) =
      (x, derivAt _ _ p.f z.2 v) := by
  change derivAt (smoothCircle.prod Y.toOpenManifold) (smoothCircle.prod Z.toOpenManifold)
    (fun q => (q.1, (p.f ∘ Prod.snd) q)) z _ = _
  rw [smoothAt_fst.d_pair ((placeHere p _).smoothAt.comp smoothAt_snd),
      (placeHere p _).smoothAt.d_comp smoothAt_snd, d_fst, d_snd]
  rfl

lemma productPlacement_axial (p : Manifold.Collars.OrientedEmbedding Y Z) (a : Y.X) {v : Y.atlas.E}
    {hv : v ≠ 0}
    {w : Z.atlas.E} {hw : w ≠ 0}
    (h : derivAt _ _ p.f a v = w) :
    (Ribbon.axial _ a v hv).place (productPlacement p) = Ribbon.axial _ (p.f a) w hw := by
  have hs :
      (productPlacement p).f '' (Ribbon.axial _ a v hv).s = (Ribbon.axial _ (p.f a) w hw).s := by
    rw [Ribbon.axial_s, Ribbon.axial_s]
    ext ⟨x, b⟩
    constructor
    · rintro ⟨⟨_, _⟩, rfl, e⟩
      exact congrArg Prod.snd e.symm
    · rintro (k : b = p.f a)
      exact ⟨(x, a), rfl, Prod.ext rfl k.symm⟩
  apply Ribbon.ext hs
  rintro _ ⟨z, hz, rfl⟩
  rw [Ribbon.place_v _ hz, Ribbon.axial_v hz, productPlacement_d, Ribbon.axial_v]
  · rw [Ribbon.axial_s] at hz
    rw [show z.2 = a from hz, h]
  · rw [← hs]
    exact ⟨z, hz, rfl⟩

lemma diskChargeClass_to_plane (p : Manifold.Collars.OrientedEmbedding orientedOpenDisk complexPlane)
    (z : Hc orientedOpenDisk.X 2) :
    planeDegree (push p.embedding 2 z) = diskChargeClass z := by
  have k : Surjective (push polarInclusion_open 2) := by
    intro v
    exact ⟨annulusBandChargeClass.symm (diskChargeClass v), diskChargeClass.injective
      ((diskChargeClass_polarInclusion _).trans (annulusBandChargeClass.apply_symm_apply _))⟩
  obtain ⟨x, rfl⟩ := k z
  rw [diskChargeClass_polarInclusion, ← push_comp]
  exact annulusBandChargeClass_to_plane (polarInclusion_pos.comp p.preservesOrientation) x

lemma annulusBandChargeClass_from_disk (p : Manifold.Collars.OrientedEmbedding orientedOpenDisk
      VertexCharge.annulus) (z : Hc orientedOpenDisk.X 2) :
    annulusBandChargeClass (push p.embedding 2 z) = diskChargeClass z := by
  rw [← annulusBandChargeClass_to_plane (polarInclusion_pos.comp positive_disk)
      (ef := annulusComplexPlane.embedding)]
  refine (congrArg planeDegree (push_comp p.embedding annulusComplexPlane.embedding z).symm).trans
    ?_
  exact diskChargeClass_to_plane (p.comp annulusComplexPlane) z

def diskPlacement (p : Manifold.Collars.OrientedEmbedding orientedOpenDisk VertexCharge.annulus) :
    Manifold.Collars.OrientedEmbedding diskBundle thickenedTorus :=
  (productPlacement p).comp annularPlacement

lemma torusBandChargeClass_diskPlacement (p : Manifold.Collars.OrientedEmbedding orientedOpenDisk
      VertexCharge.annulus) (z : Hc diskBundle.X 2) :
    torusBandChargeClass (push (diskPlacement p).embedding 2 z) = (diskBundleChargeClass z, 0) := by
  obtain ⟨x, rfl⟩ := (bijective_snd (by decide) diskPhaseClass).2 z
  rw [diskBundleChargeClass_snd, push_comp_eq (productPlacement p).embedding
      annularPlacement.embedding rfl, productPlacement_snd]
  exact (annularPlacement_snd _).trans (congrArg (fun k => (k, 0))
      (annulusBandChargeClass_from_disk p x))

private lemma diskInAnnulus_re (z : orientedOpenDisk.X) : -z.val.re ∈ Band :=
  abs_lt.mp (by rw [abs_neg]; exact lt_of_le_of_lt (Complex.abs_re_le_norm _) z.property)

def imagHeight (z : orientedOpenDisk.X) : Band :=
  ⟨z.val.im, abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm _) z.property)⟩

def diskInAnnulus : Manifold.Collars.OrientedEmbedding orientedOpenDisk VertexCharge.annulus where
  f z := (Circle.exp (-z.val.re), imagHeight z)
  inj := by
    intro z y h
    exact Subtype.ext (Complex.ext
      (neg_inj.mp (Manifold.Orientation.injectiveOn_circleExp (diskInAnnulus_re _) (diskInAnnulus_re _) (congrArg Prod.fst h)))
      (congrArg Subtype.val (congrArg Prod.snd h)))
  preservesOrientation := by
    rw [AnnularWords.models.annulus_dir]
    apply ((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.circleOrientation).prod
        Manifold.Orientation.positive_band_val).of_comp_left
      (injective_id.prodMap Subtype.val_injective)
    let e := Complex.equivRealProdCLM
    have hp :
        Manifold.Orientation.PreservesOrientation orientedOpenDisk.orientation xy
          (fun z => (z.val.im, -z.val.re)) := by
      have cx := Manifold.Orientation.positive_complex.inverse e.apply_symm_apply e.symm.surjective
      have rot := Manifold.Orientation.positive_complex_mul (neg_ne_zero.mpr Complex.I_ne_zero)
      have eq : (fun z : orientedOpenDisk.X => (z.val.im, -z.val.re)) =
          (e ∘ ((-Complex.I) * ·)) ∘ Subtype.val := by
        ext z
        · change _ = (-Complex.I * z.val).re
          simp
        · change _ = (-Complex.I * z.val).im
          simp
      rw [eq]
      exact positive_disk.comp (rot.comp cx)
    exact hp.comp ((Manifold.Orientation.positive_swap_head_tail
          Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation).comp
      (Manifold.Orientation.positive_circ.prod (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.realOrientation)))

def cablePlacement : Manifold.Collars.OrientedEmbedding diskBundle thickenedTorus :=
  diskPlacement diskInAnnulus

lemma d_diskInAnnulus (z : orientedOpenDisk.X) :
    derivAt orientedOpenDisk.toOpenManifold VertexCharge.annulus.toOpenManifold diskInAnnulus.f z
      Complex.I = (0, (1 : ℝ)) := by
  have s := (placeHere diskComplexPlane z).smoothAt
  have u :
      derivAt orientedOpenDisk.toOpenManifold complexPlane.toOpenManifold diskComplexPlane.f z =
        ContinuousLinearMap.id ℝ ℂ :=
    mfderiv_extChartAt_self (I := orientedOpenDisk.atlas.I) (x := z)
  have cl (L : ℂ →L[ℝ] ℝ) :
      SmoothAt orientedOpenDisk.toOpenManifold R (L ∘ Subtype.val) z ∧
      derivAt orientedOpenDisk.toOpenManifold R (L ∘ Subtype.val) z = L := by
    have k : SmoothAt complexPlane.toOpenManifold R L (diskComplexPlane.f z) :=
      smoothAt_of_global L.contDiff.contMDiff _
    have dk : derivAt complexPlane.toOpenManifold R L (diskComplexPlane.f z) = L :=
      mfderiv_eq_fderiv.trans L.fderiv
    exact ⟨k.comp s, (k.d_comp s).trans (by rw [dk, u]; rfl)⟩
  have r := cl (-Complex.reCLM)
  have t : SmoothAt orientedOpenDisk.toOpenManifold openBand imagHeight z :=
    (placeHere diskInAnnulus z).smoothAt.snd
  have dt := (localDiffeoAt_band _).smoothAt.d_comp t
  rw [d_band] at dt
  have i : derivAt orientedOpenDisk.toOpenManifold openBand imagHeight z = Complex.imCLM :=
    dt.symm.trans (cl Complex.imCLM).2
  have x : SmoothAt R smoothCircle Circle.exp (-z.val.re) :=
    LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_circ.pointwise _).regular
  have q := (x.comp r.1).d_pair t
  rw [x.d_comp r.1, r.2, i] at q
  change derivAt _ _ diskInAnnulus.f _ = _ at q
  rw [q]
  apply Prod.ext
  · change derivAt R smoothCircle Circle.exp (-z.val.re) (-Complex.I.re) = 0
    rw [Complex.I_re, neg_zero]
    exact map_zero _
  · rfl

def axialRibbon (z : orientedOpenDisk.X) : FramedSlope where
  slope := firstSlope
  base := (1, (diskInAnnulus.f z).1)
  height := imagHeight z
  normalSpeed := 1
  primitive := primitive_firstSlope
  nonzero := one_ne_zero

lemma cablePlacement_axial (z : orientedOpenDisk.X) :
    (Ribbon.axial _ z Complex.I Complex.I_ne_zero).place cablePlacement =
      (axialRibbon z).link := by
  rw [cablePlacement, diskPlacement, Ribbon.place_then, ← pen_annularPlacement
      (a := axialRibbon z) rfl]
  exact congrArg (fun q => Ribbon.place q annularPlacement) (productPlacement_axial diskInAnnulus z
      (d_diskInAnnulus z))

lemma torusBandChargeClass_cablePlacement (z : Hc diskBundle.X 2) :
    torusBandChargeClass (push cablePlacement.embedding 2 z) = (diskBundleChargeClass z, 0) :=
  torusBandChargeClass_diskPlacement diskInAnnulus _

end VertexCharge

end

end OAI.Geometry.ExoticSphere
