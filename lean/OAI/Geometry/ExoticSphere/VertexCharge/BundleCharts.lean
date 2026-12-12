import OAI.Geometry.ExoticSphere.VertexCharge.Models
import OAI.Geometry.ExoticSphere.VertexCharge.PlanarCollars

/-!
Coordinates for the disk and planar-page bundles compute the phase and charge maps of their collars.
-/

/-! Tube. `diskCollar` standard torus layers, coordinates (longitude, meridian, radial).
`diskBundleChargeClass` reads longitude component. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Set Function Filter TopologicalSpace _root_.Topology

open Decomposition Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
  Manifold.TorusGluing
open Incidence
attribute [local instance] annulusBandLoc

namespace CohomologyCharts

scoped instance orientedManifold_locallyCompact {n : ℕ} (Y : Manifold.Collars.OrientedManifold n) : LocallyCompactSpace Y.X :=
  have := Y.atlas.I.locallyCompactSpace
  ChartedSpace.locallyCompactSpace Y.atlas.H Y.X

scoped instance diskLoc : LocallyCompactSpace orientedOpenDisk.X := orientedManifold_locallyCompact orientedOpenDisk
scoped instance diskSep : T2Space orientedOpenDisk.X := orientedOpenDisk.hausdorff
scoped instance diskSec : SecondCountableTopology orientedOpenDisk.X := orientedOpenDisk.secondCountable

scoped instance diskBundleLoc : LocallyCompactSpace diskBundle.X := orientedManifold_locallyCompact diskBundle
scoped instance diskBundleSep : T2Space diskBundle.X := diskBundle.hausdorff
scoped instance diskBundleSec : SecondCountableTopology diskBundle.X := diskBundle.secondCountable

scoped instance pageBundleLoc (n) : LocallyCompactSpace (body (Pages.PlanarCurves.page n)).X :=
  orientedManifold_locallyCompact (body (Pages.PlanarCurves.page n))
scoped instance pageBundleSep (n) : T2Space (body (Pages.PlanarCurves.page n)).X :=
  (body (Pages.PlanarCurves.page n)).hausdorff
scoped instance pageBundleSec (n) : SecondCountableTopology (body (Pages.PlanarCurves.page n)).X :=
  (body (Pages.PlanarCurves.page n)).secondCountable

end CohomologyCharts
open scoped CohomologyCharts

def radius (w : Band) := (w.val + 1) / 2

lemma radius_mem (w : Band) : radius w ∈ Ioo 0 1 := by
  constructor <;> unfold radius <;> linarith [w.property.1, w.property.2]

lemma positive_radius :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.realOrientation radius :=
  Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real
      (f := fun x => (x+1)/2) (by fun_prop)
    (fun x => by rw [(((hasDerivAt_id' x).add_const 1).div_const 2).deriv]; norm_num))

def polarInclusion (z : AnnulusBand) : orientedOpenDisk.X :=
  ⟨radius z.2 • (z.1 : ℂ), by
    change ‖radius z.2 • (z.1 : ℂ)‖ < 1
    simpa [abs_of_pos (radius_mem _).1] using (radius_mem z.2).2⟩

lemma polarInclusion_norm (z : AnnulusBand) : ‖(polarInclusion z).val‖ = radius z.2 := by
  simp [polarInclusion, abs_of_pos (radius_mem _).1]

lemma polarInclusion_pos :
    Manifold.Orientation.PreservesOrientation oriAnnulusBand orientedOpenDisk.orientation
      polarInclusion := by
  apply positive_disk.of_comp_left Subtype.val_injective
  exact Manifold.Orientation.positive_of fun z =>
    (((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod positive_radius).pointwise z).comp
      (Manifold.Orientation.positiveAt_polar z.1 (radius_mem _).1)

lemma polarInclusion_open : IsOpenEmbedding polarInclusion := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun z => Skein.FramedFamily.LocalDiffeoAt.continuous (polarInclusion_pos.pointwise z).regular)
    ?_ (fun s hs => Skein.FramedFamily.LocalDiffeoAt.isOpen_image s hs fun z _ => (polarInclusion_pos.pointwise z).regular)
  rintro ⟨x, w⟩ ⟨y, u⟩ e
  have h : w = u := by
    have d := (polarInclusion_norm (x, w)).symm.trans (e ▸ polarInclusion_norm (y, u))
    change (w.val+1)/2 = (u.val+1)/2 at d
    exact Subtype.ext (by linarith)
  subst u
  have d : radius w • (x : ℂ) = radius w • (y : ℂ) :=
    congrArg Subtype.val e
  exact Prod.ext (Subtype.ext (smul_right_injective ℂ (radius_mem w).1.ne' d)) rfl

lemma polarInclusion_range (z : orientedOpenDisk.X) : z ∈ range polarInclusion ↔ z ≠ diskCenter := by
  constructor
  · rintro ⟨p, rfl⟩ e
    have d := polarInclusion_norm p
    rw [e, show diskCenter.val = 0 from rfl, norm_zero] at d
    exact (radius_mem _).1.ne d
  intro h
  obtain ⟨⟨lo, hi⟩, w, e⟩ := radial h
  refine ⟨(w, ⟨2*‖z.val‖ - 1, by constructor <;> linarith⟩), Subtype.ext ?_⟩
  unfold polarInclusion radius
  simpa using e.symm

private lemma polarInclusion_pair : OpenClosedPair polarInclusion (fun _ : Unit => diskCenter) :=
  ⟨polarInclusion_open, continuous_const.isClosedEmbedding
    (fun _ _ _ => Subsingleton.elim _ _), by
      ext z
      rw [polarInclusion_range, mem_compl_iff]
      exact not_congr ⟨fun h => ⟨(),h.symm⟩,by rintro ⟨a,rfl⟩; rfl⟩⟩

def diskChargeClass : Hc orientedOpenDisk.X 2 ≃+ ℤ :=
  (AddEquiv.ofBijective (push polarInclusion_open 2)
    ⟨polarInclusion_pair.push_injective (by decide)
      (fun _ => ⟨0, (Hc.discrete 0).allEq _ _⟩),
     polarInclusion_pair.push_surjective (Hc.discrete 1)⟩).symm.trans annulusBandChargeClass

lemma diskChargeClass_polarInclusion (z : Hc AnnulusBand 2) :
    diskChargeClass (push polarInclusion_open 2 z) = annulusBandChargeClass z :=
  congrArg annulusBandChargeClass ((AddEquiv.ofBijective (push polarInclusion_open 2)
    ⟨polarInclusion_pair.push_injective (by decide)
      (fun _ => ⟨0, (Hc.discrete 0).allEq _ _⟩),
     polarInclusion_pair.push_surjective (Hc.discrete 1)⟩).symm_apply_apply z)

lemma disk_open : IsOpenEmbedding (Subtype.val : orientedOpenDisk.X → ℂ) :=
  disk.isOpen.isOpenEmbedding_subtypeVal

lemma diskChargeClass_val (z : Hc orientedOpenDisk.X 2) :
    diskChargeClass z = planeDegree (push disk_open 2 z) := by
  obtain ⟨z, rfl⟩ := polarInclusion_pair.push_surjective (Hc.discrete 1) z
  rw [diskChargeClass_polarInclusion]
  exact ((annulusBandChargeClass_to_plane (ef := disk_open.comp polarInclusion_open)
    (polarInclusion_pos.comp positive_disk) z).symm).trans (congrArg planeDegree (push_comp polarInclusion_open disk_open z))

lemma diskZero : Subsingleton (Hc orientedOpenDisk.X 0) :=
  ⟨fun _ _ => push_injective_zero disk_open (zero_noncompact.allEq _ _)⟩

lemma diskPhaseClass : Subsingleton (Hc orientedOpenDisk.X 1) := by
  have eq : Metric.ball (0 : ℂ) 1 = (disk : Set ℂ) := by
    ext z
    change dist z 0 < 1 ↔ ‖z‖ < 1
    rw [dist_zero_right]
  let e : ℂ ≃ₜ orientedOpenDisk.X := Homeomorph.unitBall.trans (Homeomorph.setCongr eq)
  exact ⟨fun _ _ => (homeomorphEquiv e 1).symm.injective (complexPhaseClass.allEq _ _)⟩

def diskCollar : TorusBand → diskBundle.X := productChart polarInclusion

lemma diskCollar_open : IsOpenEmbedding diskCollar := productChart_open polarInclusion_open

lemma diskCollar_range (p : diskBundle.X) : p ∈ range diskCollar ↔ p.2 ≠ diskCenter := by
  rw [← polarInclusion_range]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z.1.2, z.2), rfl⟩
  rintro ⟨q, hq⟩
  exact ⟨((p.1, q.1), q.2), Prod.ext rfl hq⟩

def oriTorusBand :=
  Manifold.Orientation.rightFirst (Manifold.Orientation.rightFirst
      Manifold.Orientation.circleOrientation Manifold.Orientation.circleOrientation)
    Manifold.Orientation.bandOrientation

lemma productChart_pos {Y : Manifold.Collars.OrientedManifold 2} {a : AnnulusBand → Y.X}
    (h : Manifold.Orientation.PreservesOrientation oriAnnulusBand Y.orientation a) :
    Manifold.Orientation.PreservesOrientation oriTorusBand (body Y).orientation (productChart a) :=
  (Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
      Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation).comp
    ((Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.circleOrientation).prod h)

lemma diskCollar_pos :
    Manifold.Orientation.PreservesOrientation oriTorusBand diskBundle.orientation diskCollar :=
  productChart_pos polarInclusion_pos

lemma diskBundlePhaseClass : Subsingleton (Hc diskBundle.X 1) :=
  ⟨fun _ _ => (restrict (by decide) diskZero).injective (diskPhaseClass.allEq _ _)⟩

def diskBundleChargeClass : Hc diskBundle.X 2 ≃+ ℤ :=
  (restrict (by decide) diskPhaseClass).trans diskChargeClass

lemma diskBundleChargeClass_snd (x : Hc orientedOpenDisk.X 2) :
    diskBundleChargeClass (pull isProperMap_snd_of_compactSpace 2 x) = diskChargeClass x :=
  congrArg diskChargeClass (restrict_snd (by decide) diskPhaseClass x)

lemma diskBundleChargeClass_slice (q : Circle) (z : Hc diskBundle.X 2) :
    diskBundleChargeClass z = diskChargeClass (pull (proper_slice q) 2 z) :=
  congrArg diskChargeClass (restrict_eq (by decide) diskPhaseClass z q)

lemma diskBundleChargeClass_diskCollar (z : Hc TorusBand 2) :
    diskBundleChargeClass (push diskCollar_open 2 z) = (torusBandChargeClass z).1 := by
  have aux (x : Hc orientedOpenDisk.X 1) (y : Hc AnnulusBand 2) :
      diskBundleChargeClass (angular (by decide) (x, push polarInclusion_open 2 y)) = annulusBandChargeClass y := by
    rw [angular_apply, diskPhaseClass.allEq x 0, map_zero, map_zero, zero_add]
    exact (diskBundleChargeClass_snd _).trans (diskChargeClass_polarInclusion _)
  exact (congrArg diskBundleChargeClass (productChart_chargeClass polarInclusion_open z)).trans
    ((aux _ _).trans (annulusBandChargeClass.apply_symm_apply _))

lemma diskCollar_pair : OpenClosedPair diskCollar (fun a : Circle => (a, diskCenter)) :=
  ⟨diskCollar_open, (continuous_id.prodMk continuous_const).isClosedEmbedding
    (fun _ _ e => congrArg Prod.fst e), by
      ext p
      rw [diskCollar_range, mem_compl_iff]
      exact not_congr ⟨fun h => ⟨p.1,Prod.ext rfl h.symm⟩,by rintro ⟨a,rfl⟩; rfl⟩⟩

end VertexCharge

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Set Function Filter TopologicalSpace _root_.Topology

open Decomposition Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
  Manifold.TorusGluing
open Incidence
attribute [local instance] annulusBandLoc
open scoped CohomologyCharts

variable (n : ℕ)

abbrev pageBundle := body (Pages.PlanarCurves.page n)

def pageBundlePhaseClass : Hc (pageBundle n).X 1 ≃+ Charges n :=
  (restrict (by decide) (pageZero n)).trans (pagePhaseClass n)

lemma pageBundlePhaseClass_snd (x : Hc (Pages.PlanarCurves.page n).X 1) :
    pageBundlePhaseClass n (pull isProperMap_snd_of_compactSpace 1 x) = pagePhaseClass n x :=
  congrArg (pagePhaseClass n) (restrict_snd (by decide) (pageZero n) x)

/-- Second component via angular part of the circle. -/
def pageBundleChargeClass : Hc (pageBundle n).X 2 ≃+ (ℤ × Charges n) :=
  (angular (by decide)).symm.trans
    ((((pagePhaseClass n).trans (AddEquiv.neg _)).prodCongr (pageChargeClass n)).trans
      AddEquiv.prodComm)

lemma pageBundleChargeClass_angular (x : Hc (Pages.PlanarCurves.page n).X 1)
    (y : Hc (Pages.PlanarCurves.page n).X 2) :
    pageBundleChargeClass n (angular (by decide) (x, y)) =
      (pageChargeClass n y, -pagePhaseClass n x) := by
  erw [pageBundleChargeClass, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  rfl

variable {n}

def pageCollar (i : BoundaryIndex n) : TorusBand → (pageBundle n).X := productChart (collarPoint i)

lemma pageCollar_open (hn : n ≤ 3) (i : BoundaryIndex n) : IsOpenEmbedding (pageCollar i) :=
  productChart_open (collarPoint_open hn i)

lemma pageCollar_pos (hn : n ≤ 3) (i : BoundaryIndex n) :
    Manifold.Orientation.PreservesOrientation oriTorusBand (pageBundle n).orientation
      (pageCollar i) :=
  productChart_pos (collarPoint_pos hn i)

lemma pageCollar_phaseClass (hn : n ≤ 3) (i : BoundaryIndex n) (z : Hc TorusBand 1) :
    pageBundlePhaseClass n (push (pageCollar_open hn i) 1 z) = (-torusBandPhaseClass z) • edge i :=
  (congrArg (pageBundlePhaseClass n) (productChart_phaseClass (collarPoint_open hn i) z)).trans
    ((pageBundlePhaseClass_snd n _).trans ((collarPoint_phaseClass hn i _).trans
      (congrArg (fun k => (-k) • edge i) (bandSuspensionPhaseClass.apply_symm_apply _))))

lemma pageCollar_chargeClass (hn : n ≤ 3) (i : BoundaryIndex n) (z : Hc TorusBand 2) :
    pageBundleChargeClass n (push (pageCollar_open hn i) 2 z) =
      ((torusBandChargeClass z).1, (torusBandChargeClass z).2 • edge i) := by
  refine (congrArg (pageBundleChargeClass n) (productChart_chargeClass
        (collarPoint_open hn i) z)).trans
    ((pageBundleChargeClass_angular n _ _).trans ?_)
  rw [collarPoint_phaseClass hn, pageChargeClass_annulusBand (collarPoint_pos hn i),
      annulusBandChargeClass.apply_symm_apply,
      bandSuspensionPhaseClass.apply_symm_apply, neg_smul, neg_neg]

end VertexCharge

end

end OAI.Geometry.ExoticSphere
