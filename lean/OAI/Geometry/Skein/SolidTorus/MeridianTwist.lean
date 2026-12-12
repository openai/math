import OAI.Geometry.Skein.ColoredLinks
import OAI.Geometry.Skein.SolidTorus.PolarCoordinates

/-!
Rotating each disk fiber along the longitude twists the core framing and shears the boundary slopes.
-/

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open TorusSlopes

private local instance : T2Space ExoticSphere.VertexCharge.diskBundle.X := ExoticSphere.VertexCharge.diskBundle.hausdorff

open ExoticSphere.Charge.Collar Skein

private def rotateFiber (n : ℤ) (p : ExoticSphere.VertexCharge.diskBundle.X) :
    ExoticSphere.VertexCharge.diskBundle.X :=
  (p.1, ExoticSphere.VertexCharge.spinDisk (p.1 ^ n) p.2)

private lemma inv_rotateFiber (n : ℤ) (p) : rotateFiber (-n) (rotateFiber n p) = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (↑(p.1 ^ (-n)) : ℂ) * (↑(p.1 ^ n) * p.2.val) = _
  rw [zpow_neg, Circle.coe_inv, inv_mul_cancel_left₀ (by generalize p.1 ^ n = z; simp)]

private lemma g' (n : ℤ) (p) :
    SmoothAt ExoticSphere.VertexCharge.diskBundle.toOpenManifold smoothCircle
      (fun z => (z.1 ^ n)⁻¹) p :=
      smoothAt_of_global (ContMDiff.inv (smooth_power (M :=
              ExoticSphere.VertexCharge.diskBundle.toOpenManifold) contMDiff_fst n)) _

private lemma k' (n : ℤ) (p) :
    SmoothAt ExoticSphere.VertexCharge.diskBundle.toOpenManifold
      ExoticSphere.VertexCharge.diskBundle.toOpenManifold
        (uncurry ExoticSphere.VertexCharge.spinDiskBundle ∘ (fun z => ((z.1 ^ n)⁻¹, id z))) p :=
      ((g' n p).pair smoothAt_id).comp_smoothMap
        (smoothAt_of_global ExoticSphere.VertexCharge.smooth_spinDiskBundle _)

private lemma rotateFiber_positive (n) :
    Manifold.Orientation.PreservesOrientation ExoticSphere.VertexCharge.diskBundle.orientation
      ExoticSphere.VertexCharge.diskBundle.orientation (rotateFiber n) := by
    apply Manifold.Orientation.positive_of
    intro p
    have k := k' n p
    have s :
        SmoothAt (smoothCircle.prod ExoticSphere.VertexCharge.orientedOpenDisk.toOpenManifold)
          ExoticSphere.VertexCharge.orientedOpenDisk.toOpenManifold
        (fun z => ExoticSphere.VertexCharge.spinDisk ((z.1 ^ n)⁻¹)⁻¹ z.2) p := k.snd
    simp only [inv_inv] at s
    exact Manifold.Orientation.positiveAt_skew_right (x := p.1) (y := p.2) s
      ((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.circleOrientation).pointwise _)
      ((ExoticSphere.VertexCharge.positive_spinDisk (p.1 ^ n)).pointwise p.2)

def diskTwist (n : ℤ) :
    Manifold.Collars.OrientedEmbedding ExoticSphere.VertexCharge.diskBundle
      ExoticSphere.VertexCharge.diskBundle where
  f := rotateFiber n
  inj := LeftInverse.injective (inv_rotateFiber n)
  preservesOrientation := rotateFiber_positive n

lemma diskTwist_inv (n : ℤ) (p) : (diskTwist (-n)).f ((diskTwist n).f p) = p := inv_rotateFiber n p

lemma diskTwist_surj (n : ℤ) : Surjective (diskTwist n).f := by
  have := diskTwist_inv (-n)
  rw [neg_neg] at this
  exact RightInverse.surjective this

lemma diskTwist_hub (n : ℤ) (x) :
    (diskTwist n).f (x, ExoticSphere.VertexCharge.diskCenter) =
      (x, ExoticSphere.VertexCharge.diskCenter) :=
  Prod.ext rfl (Subtype.ext (mul_zero _))

def shear (n : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1, n * p.1 + p.2)

def meridianShear (n : ℤ) : TorusMatrix := ⟨1, 0, n, 1, by simp⟩

lemma meridianShear_det (n) : (meridianShear n).det = 1 := by simp [TorusMatrix.det, meridianShear]

lemma shear_move (n) : shear n = transform (meridianShear n) := by
  funext p; simp [transform, meridianShear, shear]

lemma shear_primitive (n) {p} (h : Primitive p) : Primitive (shear n p) :=
  shear_move n ▸ h.map (meridianShear n)

lemma diskTwist_layers (s : OrderedSlopes) (n) :
    ∃ t : OrderedSlopes, t.slopes = s.slopes.map (shear n) ∧
      (layers s).place (diskTwist n) = layers t := by
  rw [shear_move]
  refine ⟨_, TorusReparametrization.turn_slopes (meridianShear_det n) s, ?_⟩
  rw [layers, ← Ribbon.place_then]
  refine (TorusReparametrization.byTurn (meridianShear n)).orderedSlopes_via ?_ s
  rw [← TorusReparametrization.byTurn_fn]
  funext p
  rw [comp_apply, turn_apply, signedHeight_id (meridianShear_det n)]
  change (diskTwist n).f (radial.f p) = _
  rw [radial_apply, radial_apply]
  have e : (meridianShear n).act p.1 = (p.1.1, p.1.1 ^ n * p.1.2) := by
    simp [TorusMatrix.act, meridianShear]
  rw [e]
  exact Prod.ext rfl (Subtype.ext (mul_smul_comm ..))

lemma diskTwist_d (n) (x : Circle) (w) (v : ℂ) :
    derivAt ExoticSphere.VertexCharge.diskBundle.toOpenManifold
      ExoticSphere.VertexCharge.diskBundle.toOpenManifold (diskTwist n).f (x, w) (0, v) =
      (0,↑(x ^ n) * v) := by
  have s :
      SmoothAt (smoothCircle.prod ExoticSphere.VertexCharge.orientedOpenDisk.toOpenManifold)
        ExoticSphere.VertexCharge.diskBundle.toOpenManifold (diskTwist n).f (x, w) :=
    (placeHere (diskTwist n) _).smoothAt
  refine (s.d_slice v).symm.trans ?_
  refine (d_well (x := x) (LocalDiffeoAt.smoothAt ((ExoticSphere.VertexCharge.positive_spinDisk
          (x ^ n)).regular w)) v).trans (Prod.ext rfl ?_)
  let m : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (↑(x ^ n) : ℂ)
  have h : SmoothAt smoothPlane smoothPlane m w.val :=
    LocalDiffeoAt.smoothAt ((Manifold.Orientation.positive_complex_mul (by generalize x ^ n = z; simp)).regular w.val)
  change derivAt ExoticSphere.VertexCharge.orientedOpenDisk.toOpenManifold smoothPlane
    (m ∘ Subtype.val) w v = _
  rw [h.d_comp (LocalDiffeoAt.smoothAt (ExoticSphere.VertexCharge.positive_disk.regular w)), d_disc]
  erw [d_self, m.fderiv]
  rfl

/-! ## Two charts into the disk -/

open SeparatingCut.Phases

open Classical in
private def diskOrOrigin (z : ℂ) : ExoticSphere.VertexCharge.orientedOpenDisk.X :=
  if h : ‖z‖ < 1 then ⟨z, h⟩ else ExoticSphere.VertexCharge.diskCenter

private lemma floor_val {z} (h : ‖z‖ < 1) : (diskOrOrigin z).val = z := by
  rw [diskOrOrigin, dite_eq_left h]

private lemma floor_germ {z} (h : ‖z‖ < 1) :
    (Subtype.val ∘ diskOrOrigin) =ᶠ[𝓝 z] id :=
  ((isOpen_lt continuous_norm continuous_const).eventually_mem h).mono
    (fun _ m => floor_val m)

private lemma floor_pos {z} (h : ‖z‖ < 1) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
      ExoticSphere.VertexCharge.orientedOpenDisk.orientation diskOrOrigin z :=
  (ExoticSphere.VertexCharge.positive_disk.pointwise _).of_comp_left Subtype.val_injective
    (((Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.complexOrientation).pointwise _).germ (floor_germ h).symm)

private lemma plane_pos :
    Manifold.Orientation.PreservesOrientation (Manifold.Collars.euclidean 2).orientation
      Manifold.Orientation.complexOrientation inPlane := by
  have e :
      (inPlane : Skein.Euclidean 2 → ℂ) = Complex.equivRealProdCLM.symm ∘
        Manifold.SupportedIsotopy.axes := by
    funext x
    apply inPlane.symm.injective
    rw [inPlane.symm_apply_apply]
    ext i
    fin_cases i <;> simp [inPlane, Manifold.SupportedIsotopy.axes_apply]
  rw [e]
  exact Manifold.Orientation.positive_axes.comp Manifold.Orientation.positive_complex

private def coreChart : SolidTorusChart.X → ExoticSphere.VertexCharge.diskBundle.X :=
  Prod.map id (diskOrOrigin ∘ inPlane)

private lemma coreChart_pos (t) :
    Manifold.Orientation.PreservesOrientationAt solidTorusWindingNumber
      ExoticSphere.VertexCharge.diskBundle.orientation coreChart (t, 0) := by
  rw [solidTorusWindingNumber, Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_yes _
      (by decide)]
  exact ((Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.circleOrientation).pointwise _).prod
    ((plane_pos.pointwise _).comp (floor_pos (by simp)))

private lemma coreChart_at (t) : coreChart (t, 0) = (t, ExoticSphere.VertexCharge.diskCenter) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  exact (floor_val (show ‖inPlane 0‖ < _ by simp)).trans (map_zero _)

private lemma coreChart_d (t) (v) :
    derivAt SolidTorusChart ExoticSphere.VertexCharge.diskBundle.toOpenManifold coreChart (t, 0)
      (0, v) = (0, inPlane v) := by
  have s := LocalDiffeoAt.smoothAt (coreChart_pos t).regular
  refine (s.d_slice v).symm.trans ?_
  refine (d_well (s.comp smoothAt_slice).snd v).trans (Prod.ext rfl ?_)
  have e : Subtype.val ∘ diskOrOrigin ∘ inPlane =ᶠ[𝓝 0] inPlane :=
    (floor_germ (show ‖inPlane 0‖ < _ by simp)).comp_tendsto
      (inPlane.continuous.tendsto _)
  change derivAt (Manifold.Collars.euclidean 2).toOpenManifold smoothPlane (Subtype.val ∘
      diskOrOrigin ∘ inPlane) 0 v = _
  erw [d_self, e.fderiv_eq]
  exact DFunLike.congr_fun inPlane.toContinuousLinearEquiv.fderiv v

def twistedAxis (n : ℤ) : FramedLink := axis.place (diskTwist n)

lemma twistedAxis_s (n) : (twistedAxis n).s = axis.s := by
  rw [twistedAxis, Ribbon.place_s, axis, axisAt_s]
  apply subset_antisymm
  · rintro _ ⟨⟨x, w⟩, (rfl : w = _), rfl⟩; rw [diskTwist_hub]; exact rfl
  · rintro ⟨x, w⟩ (rfl : w = _); exact ⟨_, rfl, diskTwist_hub _ _⟩

def twistedCoreWithLayers (n : ℤ) (s : OrderedSlopes) :=
  (twistedAxis n).union (layers s) (by rw [twistedAxis_s]; exact axis_disjoint _)

lemma twistedCoreWithLayers_s (n) (s) : (twistedCoreWithLayers n s).s = axis.s ∪ (layers s).s := by
  rw [twistedCoreWithLayers, Ribbon.union_s, twistedAxis_s]

lemma center_mem_axis (x) : (x, ExoticSphere.VertexCharge.diskCenter) ∈ axis.s := by
  rw [axis, axisAt_s]; exact rfl

lemma twistedCoreWithLayers_v (n) (s) (x : Circle) :
    (twistedCoreWithLayers n s).v (x, ExoticSphere.VertexCharge.diskCenter) =
      (0, (↑(x ^ n) : ℂ)) := by
  rw [twistedCoreWithLayers, Ribbon.union_left _ (by rw [twistedAxis_s]; exact center_mem_axis x),
    twistedAxis, ← diskTwist_hub n x, Ribbon.place_v _ (center_mem_axis x), axis, axisAt_v (center_mem_axis x),
    diskTwist_d, mul_one]

private def direction (x : Circle) : ModelSpace SolidTorusChart := (0, inPlane.symm x)

open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

private lemma degree_fiberDirection (n : ℤ) :
    let f := fun t : Circle => SeparatingCut.Phases.unitDirection (direction (t ^ n)).2
    ∃ c : Continuous f, degreeMap f c = n := by
  have e (z : Circle) : SeparatingCut.Phases.unitDirection (direction z).2 = z := by
    apply Subtype.ext
    have w : ‖(direction z).2‖ = 1 :=
      (inPlane.symm.norm_map _).trans z.norm_coe
    rw [coe_unitDirection (norm_ne_zero_iff.mp (by rw [w]; exact one_ne_zero)),
      w, inv_one, one_smul]
    exact inPlane.apply_symm_apply _
  simp_rw [e]
  refine ⟨continuous_id.zpow n, ?_⟩
  apply tau_injective
  rw [degreeMap_of_log _ (show Continuous (fun x => (n : ℝ) * id x) from continuous_const.mul
        continuous_id)]
  · simp [tau]; ring
  · funext t
    rw [comp_apply, id_eq, ← zsmul_eq_mul, Circle.exp_zsmul]
    rfl

variable {Y : Manifold.Collars.OrientedManifold 3}

lemma twist_twistedCoreWithLayers (f : Manifold.Collars.OrientedEmbedding
      ExoticSphere.VertexCharge.diskBundle Y) (n m) (s) :
    Ribbon.Twist Y.orientation ((twistedCoreWithLayers n s).place f)
      ((twistedCoreWithLayers m s).place f) (m-n) := by
  let ink k := (twistedCoreWithLayers k s).place f
  let chart := f.f ∘ coreChart
  have hubMem k x : (x, ExoticSphere.VertexCharge.diskCenter) ∈ (twistedCoreWithLayers k s).s :=
    (twistedCoreWithLayers_s k s).symm ▸ Or.inl (center_mem_axis _)
  have z t : chart (t, 0) = f.f (t, ExoticSphere.VertexCharge.diskCenter) :=
    congrArg f.f (coreChart_at _)

  have v k (t : Circle) :
      derivAt SolidTorusChart Y.toOpenManifold chart (t, 0) (direction (t ^ k)) =
        (ink k).v (chart (t, 0)) := by
    rw [z]
    unfold chart ink direction
    rw [(placeHere f _).smoothAt.d_comp (LocalDiffeoAt.smoothAt (coreChart_pos t).regular),
      coreChart_at, Ribbon.place_v f (hubMem _ _), twistedCoreWithLayers_v, ContinuousLinearMap.comp_apply, coreChart_d,
      inPlane.apply_symm_apply]

  have same : (ink n).s = (ink m).s := by
    unfold ink; simp only [Ribbon.place_s, twistedCoreWithLayers_s]
  obtain ⟨c, h⟩ := degree_fiberDirection n
  obtain ⟨d, k⟩ := degree_fiberDirection m
  refine ⟨same, chart, fun t => (coreChart_pos t).comp (f.preservesOrientation.pointwise _),
    fun _ _ e => congrArg Prod.fst (f.inj e),
    fun t => (z t).symm ▸ mem_image_of_mem f.f (hubMem n t), ?_,
    _,_, v n,v m,c,d, by rw [h,k]⟩
  intro x hx
  by_cases l : x ∈ (ink n).s
  · obtain ⟨y, my, rfl⟩ := l
    have ly : y ∈ (layers s).s := by
      rw [twistedCoreWithLayers_s] at my
      rcases my with a | a
      · rw [axis, axisAt_s] at a
        exact (hx ⟨_, (z y.1).trans (congrArg f.f (Prod.ext rfl (Eq.symm a)))⟩).elim
      · exact a
    have my' : y ∈ (twistedCoreWithLayers m s).s := (twistedCoreWithLayers_s m s).symm ▸ Or.inr ly
    rw [Ribbon.place_v f my, Ribbon.place_v f my', twistedCoreWithLayers, twistedCoreWithLayers,
      Ribbon.union_right _ ly, Ribbon.union_right _ ly]
  exact ((ink n).zero x l).trans ((ink m).zero x (same ▸ l)).symm

lemma submerge (t : OrderedSlopes) (p) (hp : Primitive p) :
    ∃ a : FramedSlope, a.slope = p ∧ (OrderedSlopes.one a).Before t := by
  have b : t.below.Nonempty := by
    rcases t.cases with rfl | ⟨c,u,h,rfl⟩
    · exact ⟨0, by simp [OrderedSlopes.below, OrderedSlopes.nil]⟩
    obtain ⟨z, l⟩ := exists_lt c.height
    refine ⟨z, fun a m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact l
    · exact l.trans (h c (by exact List.mem_singleton_self _) _ m)
  obtain ⟨z, hz⟩ := b
  exact ⟨⟨p, 1, z, 1, hp, one_ne_zero⟩, rfl, OrderedSlopes.before_iff.mpr
      (OrderedSlopes.fits_one.mpr hz)⟩

lemma diskTwist_cancel (n) :
    (diskTwist n).comp (diskTwist (-n)) = Manifold.Collars.OrientedEmbedding.refl ExoticSphere.VertexCharge.diskBundle := by
  have e :
      ((diskTwist n).comp (diskTwist (-n))).f = (Manifold.Collars.OrientedEmbedding.refl
          ExoticSphere.VertexCharge.diskBundle).f :=
    funext (diskTwist_inv n)
  generalize (diskTwist n).comp (diskTwist (-n)) = A, Manifold.Collars.OrientedEmbedding.refl ExoticSphere.VertexCharge.diskBundle = B at *
  cases A; cases B; cases e; rfl

lemma unshear (n) (p) : shear n (shear (-n) p) = p := by simp [shear]

lemma exists_twistedCoreStack (n) (s : OrderedSlopes) :
    ∃ t : OrderedSlopes, t.slopes = (1, n) :: s.slopes ∧
      Ribbon.Isotopic (layers t) (twistedCoreWithLayers n s) := by
  obtain ⟨u, q, e⟩ := diskTwist_layers s (-n)
  obtain ⟨a, p, h⟩ := submerge u firstSlope primitive_firstSlope
  obtain ⟨t, r, j⟩ := diskTwist_layers ((OrderedSlopes.one a).join u h) n
  refine ⟨t, ?_, ?_⟩
  · rw [r, OrderedSlopes.slopes_join, q]
    change List.map (shear n) (a.slope :: s.slopes.map (shear (-n))) = _
    rw [List.map_cons, p, List.map_map,
      show shear n ∘ shear (-n) = id from funext (unshear n),
      List.map_id]
    simp [firstSlope, shear]
  · have m := (coreWithLayers_longitude p h).place (diskTwist n)
    have b := diskTwist_cancel (-n)
    rw [neg_neg] at b
    have l : (layers u).place (diskTwist n) = layers s := by
      rw [← e, ← Ribbon.place_then, b, Ribbon.place_refl]
    simp only [j, coreWithLayers_true, Ribbon.place_union, l] at m
    exact m

/-! ## Reframing a meridian -/

namespace Meridian

private local instance : T2Space annulus.X := inferInstanceAs (T2Space (Circle × Band))
private local instance : T2Space thickenedTorus.X := thickenedTorus.hausdorff

def depth : Band := ⟨-(3/4), by constructor <;> norm_num⟩

lemma depth_lt : depth < 0 := show -(3/4) < (0 : ℝ) by norm_num

def ring : FramedSlope := ⟨secondSlope, 1, depth, 1, primitive_secondSlope, one_ne_zero⟩

private def swap (p : cylinder.X) : thickenedTorus.X := ((p.2.1, p.1), p.2.2)

private lemma swap_inj : Injective swap :=
  LeftInverse.injective (g := fun z => (z.1.2, z.1.1, z.2)) (fun _ => rfl)

private lemma d_swap (p) (v) :
    derivAt cylinder thickenedTorus.toOpenManifold swap p v =
      ((v.2.1, v.1), v.2.2) := by
  have s := smoothAt_snd (A := smoothCircle) (B := annulus) (z := p)
  erw [((smoothAt_fst.comp s).pair smoothAt_fst).d_pair (smoothAt_snd.comp s),
    (smoothAt_fst.comp s).d_pair smoothAt_fst, smoothAt_fst.d_comp s, smoothAt_snd.d_comp s,
    d_fst, d_fst, d_snd, d_snd]
  rfl

private lemma swap_imm (p) : ImmersionAt cylinder thickenedTorus.toOpenManifold swap p :=
  ⟨(smoothAt_snd.fst.pair smoothAt_fst).pair smoothAt_snd.snd, fun _ _ e => by
    rw [d_swap, d_swap] at e
    exact congrArg (fun z => (z.1.2, z.1.1, z.2)) e⟩

private def meridianWithNormal (v : ModelSpace annulus) (hv : v ≠ 0) :
    Ribbon thickenedTorus.toOpenManifold :=
  (Ribbon.axial annulus (1, depth) v hv).map swap (fun p _ => swap_imm p) swap_inj.injOn

private lemma meridianWithNormal_s {v hv} :
    (meridianWithNormal v hv).s = range (fun z => ((1, z), depth)) := by
  rw [meridianWithNormal, Ribbon.map_s, Ribbon.axial_s]
  apply subset_antisymm
  · rintro _ ⟨⟨x, w⟩, (rfl : w = _), rfl⟩; exact ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨(x, _, _), rfl, rfl⟩

private lemma meridianWithNormal_v {v hv p} (h : p ∈ (meridianWithNormal v hv).s) :
    (meridianWithNormal v hv).v p = ((v.1, 0), v.2) := by
  obtain ⟨x, hx, rfl⟩ := h
  rw [meridianWithNormal, Ribbon.map_v hx, Ribbon.axial_v hx, d_swap]

private lemma meridianWithNormal_ring {hv} : meridianWithNormal (0, (1 : ℝ)) hv = ring.link := by
  have e : (meridianWithNormal (0, (1 : ℝ)) hv).s = ring.link.s := by
    rw [meridianWithNormal_s, FramedSlope.link_s]
    congr
    funext z
    simp [ring, FramedSlope.point, slopeMap_secondSlope]
  exact Ribbon.ext e fun _ h => by rw [meridianWithNormal_v h,FramedSlope.link_v _ (e ▸ h)]; rfl

private def up : ModelSpace smoothCircle := derivAt R smoothCircle Circle.exp 0 (1 : ℝ)

private lemma up_ne : up ≠ 0 :=
  fun e => (one_ne_zero (α := ℝ)) ((LocalDiffeoAt.bij (Manifold.Orientation.positive_circ.regular
          0)).1 (e.trans (map_zero _).symm))

def framedMeridian := meridianWithNormal (up, 0) (fun e => up_ne (congrArg Prod.fst e))

lemma framedMeridian_frame :
    Ribbon.IsotopicIn (overBand {depth}) (OrderedSlopes.one ring).link framedMeridian := by
  have w : (0, (1 : ℝ)) ≠ (0 : ModelSpace annulus) := fun e =>
    (one_ne_zero (α := ℝ)) (congrArg Prod.snd e)
  have v : (up, 0) ≠ (0 : ModelSpace annulus) := fun e => up_ne (congrArg Prod.fst e)
  rw [OrderedSlopes.link_one, ← meridianWithNormal_ring (hv := w)]
  have h := Ribbon.axial_isotopic_frame (Y := annulus) (by decide)
    (u := univ ×ˢ {depth}) (p := (1, depth)) ⟨trivial, rfl⟩ (hv := w) (hw := v)
  exact h.image (fun _ _ x _ => swap_imm x) (fun _ _ => swap_inj.injOn)
    (by rintro _ m _ ⟨p, hp, rfl⟩; exact (m hp).2)

def solidMeridian := framedMeridian.place radial

def meridianCurve (z : Circle) : ExoticSphere.VertexCharge.diskBundle.X := (1, polar (z, depth))

lemma solidMeridian_s : solidMeridian.s = range meridianCurve := by
  rw [solidMeridian, Ribbon.place_s, framedMeridian, meridianWithNormal_s, ← range_comp]; rfl

lemma solidMeridian_v {x} (h : x ∈ solidMeridian.s) : solidMeridian.v x = (up, 0) := by
  obtain ⟨p, hp, rfl⟩ := h
  rw [solidMeridian, Ribbon.place_v _ hp]
  have s :
      SmoothAt ((smoothCircle.prod smoothCircle).prod openBand)
        ExoticSphere.VertexCharge.diskBundle.toOpenManifold radial.f p :=
    (placeHere radial _).smoothAt
  have b : SmoothAt smoothCircle ((smoothCircle.prod smoothCircle).prod openBand)
      (fun z => ((id z, p.1.2), p.2)) p.1.1 :=
    (smoothAt_id.pair (smoothAt_const _)).pair (smoothAt_const _)
  have e := s.d_comp b
  change derivAt smoothCircle (smoothCircle.prod ExoticSphere.VertexCharge.orientedOpenDisk.toOpenManifold)
    (fun z => (id z, polar (p.1.2, p.2))) _ = _ at e
  rw [(smoothAt_id.pair (smoothAt_const _)).d_pair (smoothAt_const _),
    smoothAt_id.d_pair (smoothAt_const _), smoothAt_id.d_pair (smoothAt_const _),
    d_id, d_const, d_const, d_const] at e
  have v : framedMeridian.v p = ((up, 0), 0) := meridianWithNormal_v hp
  rw [v]
  exact DFunLike.congr_fun e.symm up

open ExoticSphere.Diagram

private def breadth : Interval := ⟨-(1/4), 1/4, by norm_num⟩

private def cube : Prism := ⟨breadth, breadth, breadth⟩

private abbrev splitC := Complex.equivRealProdCLM

private lemma base_half {x} (h : x ∈ Meridian.cube.base) :
    ‖splitC.symm x‖ ≤ 1/2 :=
  (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (show |x.1| ≤ 1/4 from abs_le.mpr h.1) (show |x.2| ≤ 1/4 from abs_le.mpr h.2)).trans
      (by norm_num))

private lemma cube_lt {x} (h : x ∈ Meridian.cube.base) :
    ‖splitC.symm x‖ < 1 := lt_of_le_of_lt (base_half h) (by norm_num)

private def boxMap (x : Solid) : ExoticSphere.VertexCharge.diskBundle.X :=
  (Circle.exp x.2, diskOrOrigin (splitC.symm x.1))

private lemma box_pos {x} (h : x ∈ Meridian.cube.block) :
    Manifold.Orientation.PreservesOrientationAt spaceOrientation
      ExoticSphere.VertexCharge.diskBundle.orientation boxMap x := by
  have c :
      Manifold.Orientation.PreservesOrientation planeOrientation
        Manifold.Orientation.complexOrientation splitC.symm := by
    have k := Manifold.Orientation.positive_complex
    rw [Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_no _ (by decide)] at k
    exact k
  have s :
      Manifold.Orientation.PreservesOrientation spaceOrientation
        (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation planeOrientation)
        Prod.swap := by
    have a :=
      Manifold.Orientation.positive_swap planeOrientation Manifold.Orientation.realOrientation
    norm_num at a
    exact a
  exact (s.pointwise _).comp ((Manifold.Orientation.positive_circ.pointwise _).prod
    ((c.pointwise _).comp (floor_pos (cube_lt h.1))))

private lemma box_radius {x} (h : x ∈ Meridian.cube.block) :
    radius (boxMap x) ≤ 1/2 := by
  change ‖(diskOrOrigin _).val‖ ≤ _
  rw [floor_val (cube_lt h.1)]
  exact base_half h.1

private lemma box_inj : InjOn boxMap Meridian.cube.block := by
  have i : Meridian.cube.z.cl ⊆ Band := by
    intro x h
    change -(1/4) ≤ x ∧ x ≤ 1/4 at h
    constructor <;> linarith
  intro x hx y hy e
  obtain ⟨a, b⟩ := Prod.mk.inj e
  exact Prod.ext (splitC.symm.injective ((floor_val (cube_lt hx.1)).symm.trans
      ((congrArg Subtype.val b).trans (floor_val (cube_lt hy.1)))))
    (Manifold.Orientation.injectiveOn_circleExp (i hx.2) (i hy.2) a)

private def modelCircle (z : Circle) : Solid := (splitC (polar (z, depth)).val, 0)

private lemma modelCircle_center (z) : modelCircle z ∈ Meridian.cube.center := by
  have h : ‖(polar (z, depth)).val‖ < 1/4 := by
    rw [polar_norm]
    change (-(3/4)+1)/2 < (1 : ℝ)/4
    norm_num
  exact ⟨⟨abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h),
    abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt h)⟩,
    by change 0 ∈ Ioo (-(1/4)) (1/(4:ℝ)); constructor <;> norm_num⟩

private lemma modelCircle_mem (z) : modelCircle z ∈ Meridian.cube.block :=
  ⟨⟨Ioo_subset_Icc_self (modelCircle_center z).1.1, Ioo_subset_Icc_self (modelCircle_center z).1.2⟩,
    Ioo_subset_Icc_self (modelCircle_center z).2⟩

private lemma box_modelCircle (z) : boxMap (modelCircle z) = meridianCurve z :=
  Prod.ext Circle.exp_zero (Subtype.ext
    ((floor_val (cube_lt (modelCircle_mem z).1)).trans (splitC.symm_apply_apply _)))

private lemma d_modelCircle (z) :
    derivAt ambientSpace ExoticSphere.VertexCharge.diskBundle.toOpenManifold boxMap
      (modelCircle z) vertical = (up, 0) := by
  refine ((LocalDiffeoAt.smoothAt (box_pos (modelCircle_mem z)).regular).d_slice (1 : ℝ)).symm.trans
    ?_
  change derivAt R (smoothCircle.prod ExoticSphere.VertexCharge.orientedOpenDisk.toOpenManifold)
    (fun t => (Circle.exp t, diskOrOrigin (splitC.symm (modelCircle z).1))) 0 _ = _
  erw [(LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_circ.regular _)).d_pair (smoothAt_const _), d_const]; rfl

variable {s : OrderedSlopes}

private lemma high (hs : s.Fits (Ioi 0)) {x} (m : x ∈ (layers s).s) :
    1/2 < radius x := by
  obtain ⟨z, h, rfl⟩ := m
  rw [radius_radial]
  have k : 1/2 = level 0 := by change (1:ℝ)/2 = (0+1)/2; norm_num
  exact k.symm ▸ level_strict (OrderedSlopes.fits_iff.mp hs h)

private lemma solidMeridian_small {x} (m : x ∈ solidMeridian.s) : radius x ≤ 1/2 := by
  obtain ⟨z, rfl⟩ := solidMeridian_s ▸ m
  rw [← box_modelCircle]
  exact box_radius (modelCircle_mem _)

lemma solidMeridian_dis (hs : s.Fits (Ioi 0)) : Disjoint solidMeridian.s (layers s).s :=
  disjoint_left.mpr fun _ h k => (Meridian.high hs k).not_ge (solidMeridian_small h)

private lemma modelCircle_conn : IsConnected (range modelCircle) := by
  apply isConnected_range
  have h : Continuous (fun z : Circle => level depth • (z : ℂ)) :=
    by fun_prop
  exact (splitC.continuous.comp h).prodMk (continuous_const (y := (0 : ℝ)))

lemma peel_solidMeridian (hs : s.Fits (Ioi 0)) (f : Manifold.Collars.OrientedEmbedding
      ExoticSphere.VertexCharge.diskBundle Y) :
    Ribbon.LocalPrism Y.orientation ((solidMeridian.union (layers s) (solidMeridian_dis hs)).place
        f)
      ((layers s).place f) := by
  let b := (layers s).place f
  let a := (solidMeridian.union (layers s) (solidMeridian_dis hs)).place f
  let j := f.f ∘ boxMap
  have g (z) : boxMap (modelCircle z) ∈ solidMeridian.s := by
    rw [box_modelCircle, solidMeridian_s]; exact mem_range_self _
  have h (z) : j (modelCircle z) ∈ a.s := ⟨_, Or.inl (g z), rfl⟩
  have d : Disjoint b.s (j '' Meridian.cube.block) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, m, rfl⟩ ⟨y, n, e⟩
    have q := Meridian.high hs m
    rw [← f.inj e] at q
    exact q.not_ge (box_radius n)

  have r : Meridian.cube.block ∩ j ⁻¹' a.s = range modelCircle := by
    apply subset_antisymm
    · rintro x ⟨m, y, n, e⟩
      cases n with
      | inl p =>
        obtain ⟨z, rfl⟩ := solidMeridian_s ▸ p
        exact ⟨_, box_inj (modelCircle_mem z) m ((box_modelCircle z).trans (f.inj e))⟩
      | inr p => exact (disjoint_right.mp d (mem_image_of_mem j m) ⟨y,p,e⟩).elim
    · rintro _ ⟨z, rfl⟩; exact ⟨modelCircle_mem _, h _⟩

  refine ⟨Meridian.cube, j, fun x m => (box_pos m).comp (f.preservesOrientation.pointwise _),
    fun _ hx _ hy e => box_inj hx hy (f.inj e),
    r.symm ▸ modelCircle_conn, ⟨0, ?_⟩, ?_, ?_⟩

  · intro x hx mx
    obtain ⟨z, rfl⟩ := r.subset ⟨hx, mx⟩
    refine ⟨modelCircle_center _, rfl, 1, one_pos, ?_⟩
    rw [one_smul]
    unfold j
    rw [comp_apply, Ribbon.place_v _ (by exact Or.inl (g z)), Ribbon.union_left _ (g z),
      solidMeridian_v (g z), (placeHere f _).smoothAt.d_comp (LocalDiffeoAt.smoothAt (box_pos hx).regular),
      ContinuousLinearMap.comp_apply, d_modelCircle]
  · apply subset_antisymm
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨⟨_, Or.inr m, rfl⟩, disjoint_left.mp d ⟨_, m, rfl⟩⟩
    · rintro _ ⟨⟨x, m, rfl⟩, k⟩
      cases m with
      | inr v => exact ⟨_,v,rfl⟩
      | inl v =>
        obtain ⟨z, rfl⟩ := solidMeridian_s ▸ v
        exact (k ⟨_, modelCircle_mem z, congrArg f.f (box_modelCircle z)⟩).elim
  · rintro _ ⟨x, m, rfl⟩
    rw [Ribbon.place_v _ (by exact Or.inr m), Ribbon.union_right _ m, Ribbon.place_v _ m]

lemma peel_layers (hs : s.Fits (Ioi 0)) (f : Manifold.Collars.OrientedEmbedding
      ExoticSphere.VertexCharge.diskBundle Y) :
    ∃ (t : OrderedSlopes) (a : Ribbon Y.toOpenManifold),
      t.slopes = secondSlope :: s.slopes ∧
      Ribbon.Isotopic ((layers t).place f) a ∧
      Ribbon.LocalPrism Y.orientation a ((layers s).place f) := by
  have h : (OrderedSlopes.one ring).Before s :=
    OrderedSlopes.before_iff.mpr (OrderedSlopes.fits_one.mpr (fun _ m => depth_lt.trans (hs _ m)))
  refine ⟨(OrderedSlopes.one ring).join _ h, _, rfl, ?_, peel_solidMeridian hs f⟩

  have k (a : Ribbon thickenedTorus.toOpenManifold) (m : overBand {depth} a) :
      Disjoint a.s s.link.s :=
    disjoint_left.mpr fun _ u v =>
      (depth_lt.trans (OrderedSlopes.fits_iff.mp hs v)).ne (Eq.symm (m u))
  have m :=
    ((framedMeridian_frame.tailUnion _ k (H := fun _ => True) (fun _ _ => trivial)).isotopic.place
        radial)
  simp only [Ribbon.place_union] at m
  rw [layers_join]
  exact m.place f

end Meridian

end

end OAI.Geometry.Skein.SolidTorus
