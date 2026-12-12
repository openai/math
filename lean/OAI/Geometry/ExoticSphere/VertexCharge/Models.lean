import OAI.Geometry.ExoticSphere.Decomposition.HeightAndSeams
import OAI.Geometry.ExoticSphere.Pages.PlanarPages

/-!
Pair-of-pants and cable models specify the base, exceptional tube and peripheral collars of a
vertex.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace VertexCharge
open Decomposition Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
  Manifold.TorusGluing
open Incidence
open Set Function Filter TopologicalSpace
open scoped _root_.Topology

abbrev disk : Opens ℂ := ⟨{z | ‖z‖ < 1}, isOpen_lt continuous_norm continuous_const⟩

abbrev orientedOpenDisk : Manifold.Collars.OrientedManifold 2 where
  toOpenManifold := smoothPlane.restrict disk
  orientation := Manifold.Orientation.pullOrientation (SmoothStructure.localDiffeoAt_inclusion disk) Manifold.Orientation.complexOrientation
  hausdorff := inferInstanceAs (T2Space (disk : Set ℂ))
  secondCountable := inferInstanceAs (SecondCountableTopology (disk : Set ℂ))

lemma positive_disk :
    Manifold.Orientation.PreservesOrientation orientedOpenDisk.orientation
      Manifold.Orientation.complexOrientation Subtype.val :=
  Manifold.Orientation.positive_pullOrientation ..

abbrev diskCenter : orientedOpenDisk.X := ⟨0, by change ‖(0 : ℂ)‖ < 1; simp⟩

abbrev body (Y : Manifold.Collars.OrientedManifold 2) : Manifold.Collars.OrientedManifold 3 where
  toOpenManifold := smoothCircle.prod Y.toOpenManifold
  orientation := Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation Y.orientation
  hausdorff := inferInstanceAs (T2Space (Circle × Y.X))
  secondCountable := inferInstanceAs (SecondCountableTopology (Circle × Y.X))

abbrev pantsBundle := body (Pages.PlanarCurves.page 2)

abbrev diskBundle := body orientedOpenDisk

abbrev Label := Option (Fin 2)

abbrev Free (b : Bool) := {p : Label // p = none → b = false}

def cableTurn : TorusMatrix := ⟨0, -1, 1, 2, rfl⟩

structure VertexModel (Y : Manifold.Collars.OrientedManifold 3) (b : Bool) where
  base : Manifold.Collars.OrientedEmbedding pantsBundle Y
  tube (h : b = true) : Manifold.Collars.OrientedEmbedding diskBundle Y
  bypass (h : b = true) (a : Circle) : (tube h).f (a, diskCenter) ∉ range base.f
  cover (y : Y.X) :
    y ∈ range base.f ∨ ∃ h a, y = (tube h).f (a, diskCenter)
  overlap (h : b = true) (a : Circle) (z : orientedOpenDisk.X) (w : Circle) (r : ℝ)
      (hr : 0 < r) (hz : z.val = r • (w : ℂ)) :
    (tube h).f (a, z) = base.f (w⁻¹, Pages.PlanarCurves.cuff none (a*w^2, r/4))

def cable (i : Seam) := i == 6 || i == 7

abbrev piece {r : HeightSplitting} (P : SeamDecomposition r) (i : Seam) :=
  (P.cut.part i).toCollaredPiece.neg

structure SeamModel {r : HeightSplitting} (P : SeamDecomposition r) (i : Seam)
    extends VertexModel (piece P i).inside (cable i) where
  freeBoundaries : IncidentSlots i ≃ Free (cable i)
  height : IncidentSlots i → ℤ
  cuff (j : IncidentSlots i) (z w : Circle) (d : OpenUnit) :
    (piece P i).body.innerCollar ((P.seamBoundary i).chart j (z, w), d) =
      base.f (z * w ^ height j, Pages.PlanarCurves.cuff (freeBoundaries j).val (w⁻¹, d.val))

lemma disk_zero (z : orientedOpenDisk.X) : z.val = 0 ↔ z = diskCenter :=
  ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

lemma radial {z : orientedOpenDisk.X} (hz : z ≠ diskCenter) :
    ‖z.val‖ ∈ Ioo 0 1 ∧ ∃ w : Circle, z.val = ‖z.val‖ • (w : ℂ) := by
  have h : z.val ≠ 0 := (disk_zero _).not.mpr hz
  refine ⟨⟨norm_pos_iff.mpr h, z.property⟩, ⟨‖z.val‖⁻¹ • z.val, ?_⟩,
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) z.val).symm⟩
  change _ ∈ Metric.sphere (0 : ℂ) _
  simp [h]

namespace VertexModel
variable {Y : Manifold.Collars.OrientedManifold 3} {b : Bool} (T : VertexModel Y b)

lemma prod_surj (h : b = false) : Surjective T.base.f := by
  intro y
  rcases T.cover y with h|⟨h',-⟩
  · exact h
  simp [h] at h'

lemma wet (h : b = true) (p : diskBundle.X) :
    (T.tube h).f p ∈ range T.base.f ↔ p.2 ≠ diskCenter := by
  rcases p with ⟨a, z⟩
  change _ ↔ z ≠ diskCenter
  constructor
  · rintro hz rfl
    exact T.bypass _ _ hz
  intro hz
  obtain ⟨⟨hr, _⟩, w, hz⟩ := radial hz
  exact ⟨_, (T.overlap h a z w _ hr hz).symm⟩

lemma depth_overlap (h : b = true) (p : diskBundle.X) (q : pantsBundle.X)
    (eq : (T.tube h).f p = T.base.f q) :
    Pages.PlanarCurves.depth (n := 2) none q.2.val = ‖p.2.val‖ / 4 := by
  have hp := (T.wet h p).mp ⟨_, eq.symm⟩
  obtain ⟨⟨hr, h1⟩, w, hp⟩ := radial hp
  have i := T.base.inj (eq.symm.trans (T.overlap h p.1 p.2 w _ hr hp))
  subst q
  apply Pages.PlanarCurves.depth_cuff (by decide)
  exact ⟨by dsimp; positivity, by dsimp; linarith⟩

lemma submerged (h : b = true) (q : pantsBundle.X) :
    T.base.f q ∈ range (T.tube h).f ↔ Pages.PlanarCurves.depth (n := 2) none q.2.val < 1/4 := by
  constructor
  · rintro ⟨p, eq⟩
    rw [T.depth_overlap h p q eq]
    exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mpr p.2.property
  set r := Pages.PlanarCurves.depth (n := 2) none q.2.val
  intro hr
  have rp := Pages.PlanarCurves.depth_pos q.2.property none
  change 0 < r at rp
  obtain ⟨u, hu⟩ :=
    Pages.PlanarCurves.exists_collar_coordinate (n := 2) (by decide) none q.2
      (hr.le.trans (by norm_num))
  change Pages.PlanarCurves.cuff (n := 2) none (u, r) = q.2 at hu
  have hp : 0 < 4*r := by positivity
  let w := q.1⁻¹
  let z : orientedOpenDisk.X := ⟨(4*r) • (w : ℂ), by
    change ‖(4*r) • (w : ℂ)‖ < 1
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hp, Circle.norm_coe, mul_one]
    linarith⟩
  refine ⟨(u/w^2, z), ?_⟩
  rw [T.overlap h _ z w _ hp rfl,
      show 4*r/4 = r by ring,
      div_mul_cancel,
      hu,
      show w⁻¹ = q.1 from inv_inv _]
  rfl

lemma free_collar_avoids_tube (i : Free b) (h : b = true) (q : pantsBundle.X)
    (hq : Pages.PlanarCurves.depth i.val q.2.val ≤ 8) :
    T.base.f q ∉ range (T.tube h).f := by
  intro hq'
  have hx := (T.submerged h q).mp hq'
  have hi := Pages.PlanarCurves.depth_unique (n := 2) (by decide) hq (hx.le.trans (by norm_num))
  exact Bool.false_ne_true ((i.property hi).symm.trans h)

lemma cover' (Y' : Set Y.X)
    (hb : ∀ q, T.base.f q ∈ Y')
    (ht : ∀ h : b = true, ∀ a, (T.tube h).f (a, diskCenter) ∈ Y') :
    Y' = univ := by
  apply eq_univ_of_forall
  intro y
  rcases T.cover y with ⟨q,rfl⟩|⟨h,a,rfl⟩
  · exact hb q
  · exact ht h a

open Classical in
noncomputable def patch {M : Type*} (f : pantsBundle.X → M)
    (g : (b = true) → diskBundle.X → M) (y : Y.X) : M :=
  if h : y ∈ range T.base.f then f h.choose
  else
    let k := (T.cover y).resolve_left h
    g k.choose (k.choose_spec.choose, diskCenter)

lemma patch_base {M : Type*} (f : pantsBundle.X → M)
    (g : (b = true) → diskBundle.X → M) (q : pantsBundle.X) :
    T.patch f g (T.base.f q) = f q := by
  have h : T.base.f q ∈ range T.base.f := ⟨_, rfl⟩
  rw [patch, dite_eq_left h, T.base.inj h.choose_spec]

lemma patch_tube {M : Type*} {f : pantsBundle.X → M} {g : (b = true) → diskBundle.X → M}
    (h : b = true)
    (compat : ∀ (a : Circle) (z : orientedOpenDisk.X) (w : Circle) (r : ℝ), 0 < r →
      z.val = r • (w : ℂ) → f (w⁻¹, Pages.PlanarCurves.cuff none (a*w^2, r/4)) = g h (a, z))
    (p : diskBundle.X) :
    T.patch f g ((T.tube h).f p) = g h p := by
  by_cases hwet : (T.tube h).f p ∈ range T.base.f
  · obtain ⟨⟨hr, _⟩, w, hpw⟩ := radial ((T.wet h p).mp hwet)
    rw [show p = (p.1, p.2) from rfl, T.overlap h p.1 p.2 w _ hr hpw, patch_base]
    exact compat _ _ _ _ hr hpw
  rw [patch, dite_eq_right hwet]
  let k := (T.cover _).resolve_left hwet
  exact congrArg (g h) ((T.tube h).inj k.choose_spec.choose_spec.symm)

end VertexModel

/-! ## Rotation by the fiber-circle -/

open Skein.FramedFamily
open scoped _root_.Manifold ContDiff

variable (x : Circle)

def spinDisk (z : orientedOpenDisk.X) : orientedOpenDisk.X :=
  ⟨(x : ℂ) * z.val, by
    change ‖(x : ℂ)*z.val‖ < 1
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact z.property⟩

lemma positive_spinDisk :
    Manifold.Orientation.PreservesOrientation orientedOpenDisk.orientation orientedOpenDisk.orientation
      (spinDisk x) := by
  apply positive_disk.of_comp_left Subtype.val_injective
  exact positive_disk.comp (Manifold.Orientation.positive_complex_mul (by simp))

def spinPantsBundle (q : pantsBundle.X) : pantsBundle.X := (x*q.1, q.2)

def spinDiskBundle (p : diskBundle.X) : diskBundle.X := (x^2*p.1, spinDisk x⁻¹ p.2)

lemma positive_spinPantsBundle :
    Manifold.Orientation.PreservesOrientation pantsBundle.orientation pantsBundle.orientation
      (spinPantsBundle x) :=
  (Manifold.Orientation.positive_rotation x).prod
    (Manifold.Orientation.PreservesOrientation.identity _)

lemma positive_spinDiskBundle :
    Manifold.Orientation.PreservesOrientation diskBundle.orientation diskBundle.orientation
      (spinDiskBundle x) :=
  (Manifold.Orientation.positive_rotation _).prod (positive_spinDisk _)

lemma smooth_spinPantsBundle :
    (smoothCircle.prod pantsBundle.toOpenManifold).atlas.SmoothMap pantsBundle.atlas
      (uncurry spinPantsBundle) :=
  (contMDiff_fst.mul contMDiff_snd.fst).prodMk contMDiff_snd.snd

private local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

lemma smooth_spinDiskBundle :
    (smoothCircle.prod diskBundle.toOpenManifold).atlas.SmoothMap diskBundle.atlas
      (uncurry spinDiskBundle) := by
  have base' : (smoothCircle.prod diskBundle.toOpenManifold).atlas.SmoothMap smoothCircle.atlas
      (fun p => p.1 ^ 2 * p.2.1) :=
    (contMDiff_fst.pow 2).mul contMDiff_snd.fst
  apply ContMDiff.prodMk base'
  apply (ContMDiff.subtypeVal_comp_iff (I' := smoothPlane.atlas.I) disk _).mp
  have hcoe : smoothCircle.atlas.SmoothMap smoothPlane.atlas (fun x => (x : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have hci :
      (smoothCircle.prod diskBundle.toOpenManifold).atlas.SmoothMap smoothCircle.atlas
        (fun p => p.1⁻¹) :=
    contMDiff_fst.inv
  have h1 :
      (smoothCircle.prod diskBundle.toOpenManifold).atlas.SmoothMap smoothPlane.atlas
        (fun p => (↑(p.1⁻¹) : ℂ)) :=
    ContMDiff.comp hcoe hci
  have h2 :
      (smoothCircle.prod diskBundle.toOpenManifold).atlas.SmoothMap smoothPlane.atlas
        (fun p => p.2.2.val) :=
    ContMDiff.comp (show orientedOpenDisk.atlas.SmoothMap smoothPlane.atlas _ from
      fun x => (positive_disk.pointwise x).regular.contMDiffAt) contMDiff_snd.snd
  have hm : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × ℂ => p.1*p.2) :=
    ContDiff.contMDiff (contDiff_fst.mul contDiff_snd)
  have h := ContMDiff.comp hm (ContMDiff.prodMk_space h1 h2)
  exact h

lemma spinDiskBundle_diskCenter (a : Circle) :
    spinDiskBundle x (a, diskCenter) = (x^2*a, diskCenter) := by
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change (↑(x⁻¹) : ℂ) * 0 = _
  exact mul_zero _

lemma spinDiskBundle_unit (p : diskBundle.X) : spinDiskBundle 1 p = p := by
  apply Prod.ext
  · change (1 : Circle)^2 * p.1 = p.1
    simp
  · apply Subtype.ext
    change (↑((1 : Circle)⁻¹) : ℂ)*p.2.val = p.2.val
    simp

namespace VertexModel
variable {Y : Manifold.Collars.OrientedManifold 3} {b : Bool} (T : VertexModel Y b)

def spin (T : VertexModel Y b) (x : Circle) : Y.X → Y.X :=
  T.patch (T.base.f ∘ spinPantsBundle x) (fun h => (T.tube h).f ∘ spinDiskBundle x)

lemma spin_base (q : pantsBundle.X) : T.spin x (T.base.f q) = T.base.f (spinPantsBundle x q) :=
  T.patch_base _ _ _

lemma spin_tube (h : b = true) (p : diskBundle.X) :
    T.spin x ((T.tube h).f p) = (T.tube h).f (spinDiskBundle x p) := by
  unfold spin
  rw [patch_tube]
  · rfl
  intro a z w r hr hz
  unfold spinPantsBundle spinDiskBundle
  simp only [comp_apply]
  rw [T.overlap h _ _ (x⁻¹*w) r hr _,
      show (x⁻¹*w)⁻¹ = x*w⁻¹ by rw [mul_inv_rev, inv_inv, mul_comm],
      show x^2*a*(x⁻¹*w)^2 = a*w^2 by
        rw [mul_pow, inv_pow, ← mul_assoc, mul_right_comm _ a, mul_inv_cancel, one_mul]]
  change (↑(x⁻¹) : ℂ) * z.val = r • (↑(x⁻¹*w) : ℂ)
  rw [hz, mul_smul_comm]
  rfl

lemma spin_axis (h : b = true) (a : Circle) :
    T.spin x ((T.tube h).f (a, diskCenter)) = (T.tube h).f (x^2*a, diskCenter) := by
  rw [spin_tube, spinDiskBundle_diskCenter]

lemma spin_one (y : Y.X) : T.spin 1 y = y := by
  rcases T.cover y with ⟨q,rfl⟩|⟨h,a,rfl⟩
  · rw [spin_base, spinPantsBundle, one_mul]
    rfl
  · rw [spin_axis]
    simp

lemma spin_mul (z : Circle) (y : Y.X) :
    T.spin (x*z) y = T.spin x (T.spin z y) := by
  rcases T.cover y with ⟨q,rfl⟩|⟨h,a,rfl⟩
  · rw [spin_base, spin_base, spin_base]
    simp only [spinPantsBundle, mul_assoc]
  · rw [spin_axis, spin_axis, spin_axis, mul_pow, mul_assoc]

lemma positive_spin :
    Manifold.Orientation.PreservesOrientation Y.orientation Y.orientation (T.spin x) := by
  apply Manifold.Orientation.positive_of
  intro y
  rcases T.cover y with ⟨q,rfl⟩|⟨h,a,rfl⟩
  · apply (T.base.preservesOrientation.pointwise q).of_comp_right
    rw [show T.spin x ∘ T.base.f = T.base.f ∘ spinPantsBundle x by funext r; exact T.spin_base x r]
    exact ((positive_spinPantsBundle x).comp T.base.preservesOrientation).pointwise _
  · apply ((T.tube h).preservesOrientation.pointwise _).of_comp_right
    rw [show T.spin x ∘ (T.tube h).f = (T.tube h).f ∘ spinDiskBundle x by
      funext r; exact T.spin_tube x h r]
    exact ((positive_spinDiskBundle x).comp (T.tube h).preservesOrientation).pointwise _

private lemma descend {A : Manifold.Collars.OrientedManifold 3}
    (j : Manifold.Collars.OrientedEmbedding A Y)
    (g : Circle × Y.X → Y.X)
    (sm : ∀ z, SmoothAt (smoothCircle.prod A.toOpenManifold) Y.toOpenManifold
        (g ∘ Prod.map id j.f) z)
    (z : Circle × A.X) :
    SmoothAt (smoothCircle.prod Y.toOpenManifold) Y.toOpenManifold g ((Prod.map id j.f) z) := by
  let h :
      LocalDiffeoAt (smoothCircle.prod A.toOpenManifold) (smoothCircle.prod Y.toOpenManifold)
        (Prod.map id j.f) z :=
    (((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod j.preservesOrientation).pointwise _).regular
  exact ((sm _).comp h.localDiffeoAt_inv.smoothAt).congr
    (h.right.mono fun _ e => congrArg g e)

lemma smooth_spin :
    (smoothCircle.prod Y.toOpenManifold).atlas.SmoothMap Y.atlas (uncurry T.spin) := by
  apply SmoothAt.global (A := smoothCircle.prod Y.toOpenManifold) (B := Y.toOpenManifold)
  rintro ⟨x, y⟩
  rcases T.cover y with ⟨q,rfl⟩|⟨h,a,rfl⟩
  · apply descend T.base _ _ (x, q)
    rw [show uncurry T.spin ∘ Prod.map id T.base.f = T.base.f ∘ uncurry spinPantsBundle from
      funext fun _ => spin_base ..]
    exact fun z => LocalDiffeoAt.smoothAt (T.base.preservesOrientation.pointwise _).regular |>.comp
      (smoothAt_of_global smooth_spinPantsBundle z)
  · apply descend (T.tube h) _ _ (x, (a, diskCenter))
    rw [show uncurry T.spin ∘ Prod.map id (T.tube h).f = (T.tube h).f ∘ uncurry spinDiskBundle from
      funext fun _ => spin_tube ..]
    exact fun z => LocalDiffeoAt.smoothAt ((T.tube h).preservesOrientation.pointwise
        _).regular |>.comp (smoothAt_of_global smooth_spinDiskBundle z)

def rotation (T : VertexModel Y b) (x : Circle) : Manifold.Collars.OrientedEmbedding Y Y where
  f := T.spin x
  preservesOrientation := T.positive_spin x
  inj := Function.LeftInverse.injective (g := T.spin x⁻¹)
    (fun y => by rw [← T.spin_mul, inv_mul_cancel, spin_one])

end VertexModel

lemma SeamModel.spin_cuff {r : HeightSplitting} {P : SeamDecomposition r} {i} (T : SeamModel P i)
    (j : IncidentSlots i) (z w : Circle) (d : OpenUnit) :
    T.spin x ((piece P i).body.innerCollar ((P.seamBoundary i).chart j (z, w), d)) =
      (piece P i).body.innerCollar ((P.seamBoundary i).chart j (x*z, w), d) := by
  rw [T.cuff, T.cuff, T.spin_base]
  rw [spinPantsBundle]
  simp only [mul_assoc]

end VertexCharge

end

end OAI.Geometry.ExoticSphere
