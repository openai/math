import Mathlib.Analysis.Complex.Isometry
import OAI.Geometry.ExoticSphere.SlotChart

/-!
The inset tube places two marked tori at prescribed collar levels. Polar coordinates identify its
angular parametrization with the end charts.
-/

namespace OAI.Geometry.ExoticSphere

open scoped _root_.Topology _root_.Manifold ContDiff Function
open Set _root_.Topology TopologicalSpace Filter Function _root_.Manifold
  Manifold.PartialDiffeomorph
noncomputable section
namespace InsetTube
open ExoticSphere Manifold.Gluing _root_.OAI.Geometry.ExoticSphere.Lattice Bars CapGluing BoundaryFraming
open Skein Skein.Isotopy CapChart Cap

open Manifold.Surface Lattice.CollarWidth Manifold.TorusGluing BoundaryFraming.AlternatingStrips
variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (e : Reparametrization.PreservesIdentity H)

def midpoint : ClosedBand := ClosedBand.into 0

abbrev bearing : Circle := CapChart.Edge25.angle midpoint

abbrev markedTorus (x : Manifold.TorusModel.Torus) : West.Boundary :=
  CapChart.Edge25.boundaryPoint x midpoint

section mapping
open Lattice.AttachingRegions

private lemma mark_notMem_collar (z : Manifold.TorusModel.Torus) :
    pieceCoord MarkedSeam.exteriorRow z midpoint ∉ Set.range corridors.collar.map := by
  rintro ⟨⟨x, t⟩, h⟩; rw [MarkedSeam.exteriorRow_coordinates] at h
  obtain ⟨x, rfl⟩ := (PairedCylinder.boundaryDiffeo AttachingRegions.gluing).surjective x
  replace h := ((PairedCylinder.preservesCollar AttachingRegions.gluing).map_collar x t).trans h
  have ht := t.2.2
  rcases x with k|u
  · have g : (↑(ClosedBand.left t) : ℝ) = 0 :=
      congrArg (fun x : Cylinder.Space (tori Slot) => x.2.val) h
    change t.val - 1 = 0 at g; linarith
  have g : (↑(ClosedBand.right t) : ℝ) = 0 :=
    congrArg (fun x : Cylinder.Space (tori Slot) => x.2.val) h
  rw [ClosedBand.right_apply] at g; linarith

lemma wall_eq_inCollar (x : Manifold.TorusModel.Torus) (t : OpenUnit) :
    MarkedSeam.collar x midpoint (Band.neg (toHalf t)) = WesternCollar.openCollar (markedTorus x,
        t) := by
 rw [MarkedSeam.collar_neg]
 refine congrArg (WesternCollar.inclusion ∘ WesternCollar.westernPiece.collar.map)
   (?_ : (WestCorner.split West.attachment).swap.tile Rounding.standard.flip
     (pieceCoord MarkedSeam.exteriorRow x midpoint, toHalf t) = (markedTorus x, toHalf t))
 exact (WestCorner.split West.attachment).swap.tile_off Rounding.standard.flip _ _
   (mark_notMem_collar _)

lemma wall_eq_inCollar_near (x : Manifold.TorusModel.Torus) (t : OpenUnit) :
   ∀ᶠ p : (Manifold.TorusModel.Torus × Band) × OpenUnit in 𝓝 ((x, 0), t),
   MarkedSeam.openCollar (p.1, Band.neg (toHalf p.2)) =
   WesternCollar.openCollar (Edge25.boundaryPoint p.1.1 (ClosedBand.into p.1.2), p.2) := by
 let g : (Manifold.TorusModel.Torus × Band) × OpenUnit → Cylinder.Space (tori Slot) × Half :=
   fun ((z, u), v) => (pieceCoord MarkedSeam.exteriorRow z (ClosedBand.into u), toHalf v)
 have G : Continuous g := by
   change Continuous (fun p : (Manifold.TorusModel.Torus × Band) ×
       OpenUnit => (((8, TorusMatrix.invertSecond.act p.1.1), ClosedBand.into p.1.2), toHalf p.2) )
   exact ((continuous_const.prodMk (TorusMatrix.invertSecond.diffeomorph.continuous.comp
           continuous_fst.fst)).prodMk (ClosedBand.isOpenEmbedding_into.continuous.comp
         continuous_fst.snd)).prodMk (isOpenEmbedding_toHalf.continuous.comp continuous_snd)
 let w := (WestCorner.split West.attachment).swap
 filter_upwards [G.continuousAt.eventually (show _ from (w.germ_far (x := (g ((x, 0), t)).1)
         Rounding.standard.flip (toHalf t) (mark_notMem_collar x)))] with u d
 rw [MarkedSeam.openCollar, MarkedSeam.collar_neg]
 exact congrArg (WesternCollar.inclusion ∘ WesternCollar.westernPiece.collar.map) d

end mapping

def radius (t : OpenUnit) := Real.exp (thickness.width*t.val)

def radialPoint (t : OpenUnit) := toPlane.symm (radius t • (bearing : ℂ))

lemma ring_v (t : OpenUnit) :
    thickness.inward (bearing, Band.neg (toHalf t)) = radius t • (bearing : ℂ) := by
 apply congrArg (fun v : ℝ => Real.exp (thickness.width*v) • (bearing : ℂ)) (neg_neg (t.val))

lemma chart_eq_inCollar (x : Manifold.TorusModel.Torus) (t : OpenUnit) :
    chart (x, radialPoint t) = WesternCollar.openCollar (markedTorus x, t) := by
 rw [radialPoint, ← ring_v, chart_ring]; exact wall_eq_inCollar x t

lemma radialPoint_mem_source (x : Manifold.TorusModel.Torus) (t : OpenUnit) :
    (x, radialPoint t) ∈ chart.source := by
 refine ⟨trivial, Or.inr ?_⟩
 refine ⟨(bearing, Band.neg (toHalf t)), ?_⟩
 change _ = toPlane (radialPoint t); rw [radialPoint, toPlane.apply_symm_apply, ring_v]

open Skein.SeparatingCut
local notation "E" => Skein.Euclidean 2
def spin : E ≃L[ℝ] E :=
  (toPlane.trans (_root_.rotation bearing).toContinuousLinearEquiv).trans toPlane.symm

def referenceDepth : OpenUnit := ⟨19/40, by norm_num⟩

def radialMidpoint (t : OpenUnit) :=
  toPlane.symm (((radius t+radius referenceDepth)/2 : ℝ) • (bearing : ℂ))

def radialSeparation (t : OpenUnit) := radius t-radius referenceDepth

lemma radialSeparation_pos {t : OpenUnit} (h : referenceDepth < t) : 0 < radialSeparation t :=
 sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (show (referenceDepth : ℝ) <
         t.val from h) thickness.positive))

def rescaleTube (t : OpenUnit) (x : TorusTube) : TorusTube :=
  (x.1, radialMidpoint t+radialSeparation t • spin x.2)

lemma rescaleTube_fixed (x : TorusTube) :
    rescaleTube referenceDepth x = (x.1, radialPoint referenceDepth) := by
 refine Prod.ext rfl ?_; change radialMidpoint referenceDepth+radialSeparation referenceDepth • _ = _
 rw [radialSeparation, sub_self, zero_smul, add_zero, radialMidpoint, show (radius referenceDepth+radius referenceDepth)/2 = radius referenceDepth by ring]; rfl

lemma continuous_rescaleTube : Continuous (Function.uncurry rescaleTube) := by
  unfold rescaleTube radialMidpoint radialSeparation Function.uncurry radius; fun_prop

def band : SeparatingCut.Band where
 lo := 0
 hi := 1/2
 lt := by norm_num
 levels x h := ⟨by linarith [h.1], by linarith [h.2]⟩

lemma fixed_within (x : Manifold.TorusModel.Torus) :
    (chart (x, radialPoint referenceDepth) : CappedManifold) ∈
      WesternCollar.height ⁻¹' Ioo band.lo band.hi := by
 rw [chart_eq_inCollar, mem_preimage]; erw [WesternCollar.height_of_depth (markedTorus x) referenceDepth (1/4) (by norm_num [collarInterval]) (by norm_num [referenceDepth])]; constructor <;> norm_num [band]

def WithinBand (t : OpenUnit) : Prop :=
  ∀ x ∈ univ ×ˢ closedDisk 2, rescaleTube t x ∈ chart.source ∧ chart (rescaleTube t x) ∈
    (WesternCollar.height ⁻¹' Set.Ioo band.lo band.hi)

private def chartBand := chart.source∩(chart ⁻¹' (WesternCollar.height ⁻¹' Set.Ioo band.lo band.hi))

lemma isOpen_chartBand : IsOpen chartBand :=
  (continuousOn chart).isOpen_inter_preimage chart.open_source
    (WesternCollar.continuous_height.isOpen_preimage _ isOpen_Ioo)

abbrev productDisk : Set TorusTube := univ ×ˢ closedDisk 2

lemma compact_disk : IsCompact productDisk :=
  (isCompact_univ.prod (isCompact_closedBall (0 : Skein.Euclidean 2) 1))

private lemma entered_disk :
    ({referenceDepth} : Set OpenUnit) ×ˢ productDisk ⊆ (Function.uncurry rescaleTube) ⁻¹'
      chartBand := by
 rintro ⟨g, x⟩ h
 obtain rfl : g = referenceDepth := h.1
 change rescaleTube referenceDepth x ∈ chartBand; rw [rescaleTube_fixed]; exact ⟨radialPoint_mem_source .., fixed_within _⟩

lemma from_tube {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : A → B → C) {x : A} {V : Set B} {W : Set C} (v : IsCompact V) (w : IsOpen W)
    (h : Continuous (Function.uncurry f))
    (e : {x} ×ˢ V ⊆ (Function.uncurry f) ⁻¹' W) : ∀ᶠ i in 𝓝 x, ∀ t ∈ V, f i t ∈ W := by
 obtain ⟨U, D, v, _, p, q, W⟩ := generalized_tube_lemma isCompact_singleton v (w.preimage h) e
 filter_upwards [v.mem_nhds (p (mem_singleton x))] with a j; intro x k; exact W (show (a, x) ∈ U ×ˢ D from ⟨j, q k⟩)

lemma eventually_withinBand : ∀ᶠ t in 𝓝 referenceDepth, WithinBand t :=
  from_tube rescaleTube compact_disk isOpen_chartBand continuous_rescaleTube entered_disk

end InsetTube

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.PartialDiffeomorph
open Skein Cap Skein.Isotopy
open ExoticSphere Manifold.TorusGluing Manifold.Gluing _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions
  Manifold.Surface
  CapGluing ExoticSphere BoundaryFraming

namespace InsetTube.PolarTransition

open SlotChart.Framing SlotChart
open Skein.SeparatingCut hiding Band
open Lattice.CollarWidth
local notation "E" => Skein.Euclidean 2

def enter : TorusMatrix := TorusMatrix.swap*TorusMatrix.invertSecond

lemma entering (z : Manifold.TorusModel.Torus) : enter.act z = (z.2⁻¹, z.1) := by
  simp [enter, TorusMatrix.act, TorusMatrix.swap, TorusMatrix.invertSecond]

lemma swap_enter (z : Manifold.TorusModel.Torus) :
    (enter.act z).swap = TorusMatrix.invertSecond.act z := by
  rw [entering]; simp [Prod.swap, TorusMatrix.act, TorusMatrix.invertSecond]

lemma endAction_inv (z : Manifold.TorusModel.Torus) :
    (endAction 8 .target).diffeomorph (z.1, z.2⁻¹) = enter.act z := by
  change (endAction 8 .target).act _ = _
  rw [endAction_second, peerTurn_apply, show (endTurn 8)⁻¹ = TorusMatrix.swap from rfl, transpose_apply, entering, Prod.swap_swap]; rfl

lemma open_follows (z : Manifold.TorusModel.Torus) (u : Manifold.Gluing.Band) :
    width 8 (enter.act z).swap u.val = CapChart.Edge25.boundaryPoint z (ClosedBand.into u) := by
  rw [swap_enter]; exact width_on_pipe 8 _ (ClosedBand.into u)

lemma grid_follows (z : Manifold.TorusModel.Torus) (u : Manifold.Gluing.Band) (t : ℝ) :
    chart 8 (enter.act z, timeLane.symm (t, u.val)) = WesternCollar.parametrize
      (t, CapChart.Edge25.boundaryPoint z (ClosedBand.into u)) :=
  (chart_eq_strip 8 t (enter.act z, u.val)).trans (congrArg (fun y => WesternCollar.parametrize
        (t, y)) (open_follows z u))

local notation "i₀" => MarkedSeam.capArcIndex
abbrev angularSpeed : ℝ := ArcCoordinates.angularStep 1/2

abbrev normalSpeed : ℝ := -thickness.width/10

abbrev θ₀ : ℝ := ArcCoordinates.angularStep 1*(ArcCoordinates.offset i₀+1/2)

private def linearPart : ℂ→L[ℝ]ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((normalSpeed•Complex.reCLM).prod
      (angularSpeed•Complex.imCLM))

private lemma linearPart_apply (z : ℂ) :
    linearPart z = Complex.mk (normalSpeed*z.re) (angularSpeed*z.im) := rfl

private def polar (z : ℂ) := Complex.mk (thickness.width*(1/2)) θ₀ + linearPart z

def normalMap : E → E := fun v => toPlane.symm (Complex.exp (polar (toPlane v)))

lemma from_polar (v : E) :
    toPlane (normalMap v) = (Real.exp (thickness.width * (1/2-(timeLane v).1/10))) •
    (Circle.exp (θ₀+angularSpeed*(timeLane v).2) : ℂ) := by
  rw [normalMap, toPlane.apply_symm_apply, Complex.real_smul, Circle.coe_exp, Complex.ofReal_exp,
      ← Complex.exp_add]
  apply congrArg Complex.exp
  unfold polar
  apply Complex.ext <;> rw [fst_timeLane,snd_timeLane,linearPart_apply] <;> first | rfl | (simp [angularSpeed,normalSpeed] <;> ring)

lemma radial (p : Manifold.Gluing.Band) (v : E) (t : OpenUnit) (w : (timeLane v).2 = p.val)
    (h : (WesternCollar.depth (timeLane v).1) = t)
    (j : (timeLane v).1 ∈ wideInterval) : normalMap v = toPlane.symm
      (thickness.inward (CapChart.Edge25.angle (ClosedBand.into p), Band.neg (toHalf t))) := by
  apply toPlane.injective
  rw [toPlane.apply_symm_apply, from_polar, w,
      show 1/2-(timeLane v).1/10 = t.val from (WesternCollar.depth_eq j).symm.trans (congrArg Subtype.val h)]
  let e := CapChart.Edge25.angle (ClosedBand.into p)
  have Eq :
      θ₀+angularSpeed*p.val = ArcCoordinates.angularStep 1*(ArcCoordinates.offset
          i₀+ArcCoordinates.normalizedParam (ClosedBand.into p)) := by
    unfold θ₀ angularSpeed ArcCoordinates.normalizedParam; change _ = _*(_+(p.val+1)/2); ring
  rw [Eq]; change _ = Real.exp (thickness.width * - -(t : ℝ)) • (e : ℂ)
  rw [neg_neg]; rfl

private def polarDerivative (v : ℂ) := Complex.exp (polar v) • linearPart

lemma fderiv_normalMap (v : E) :
    fderiv ℝ normalMap v = toPlane.symm.toContinuousLinearMap ∘L polarDerivative
      (toPlane v) ∘L toPlane.toContinuousLinearMap :=
  ((toPlane.symm.hasFDerivAt).comp v (((linearPart.hasFDerivAt.const_add _).cexp).comp _
        toPlane.hasFDerivAt)).fderiv

private lemma det_polarDerivative_neg (z : ℂ) : (polarDerivative z).det < 0 := by
  set a := Complex.exp (polar z) with ha
  have h : 0 < Complex.normSq a := Complex.normSq_pos.mpr (Complex.exp_ne_zero _)
  rw [ContinuousLinearMap.det, OppositeFramings.det]
  apply lt_of_eq_of_lt (c := 0) (b := Complex.normSq a * normalSpeed * angularSpeed) ?_
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h
        (by exact div_neg_of_neg_of_pos (neg_lt_zero.mpr thickness.positive) (by norm_num)))
      (by exact div_pos (ArcCoordinates.angularStep_pos 1) (by norm_num)))
  change (a * linearPart 1).re * (a * linearPart Complex.I).im - (a * linearPart Complex.I).re *
    (a * linearPart 1).im = _
  simp only [linearPart_apply, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, Complex.normSq_apply]
  ring

lemma det_transition_neg (v : E) : (fderiv ℝ normalMap v).det < 0 := by
  rw [fderiv_normalMap]
  exact lt_of_eq_of_lt (LinearMap.det_conj _ toPlane.symm.toLinearEquiv)
    (det_polarDerivative_neg (toPlane v))

lemma isLocalDiffeomorphAt_normalMap : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ normalMap := fun x => by
  have v : ContDiff ℝ ∞ normalMap := by unfold normalMap polar; fun_prop
  exact Manifold.isLocalDiffeomorphAt_of_invertible_fderiv (.of_forall fun _ => v.contDiffAt)
    ⟨ParallelTori.frameOfDetNeZero _ (det_transition_neg x).ne,
      ParallelTori.coe_frameOfDetNeZero _ _⟩

/-- Axis in both charts. -/
def center : E := timeLane.symm (1/4, 0)

lemma coordinates_center : timeLane center = (1/4, 0) := timeLane.apply_symm_apply _

lemma measure_depth : WesternCollar.depth (timeLane center).1 = referenceDepth := by
  rw [coordinates_center]; apply Subtype.ext; rw [WesternCollar.depth_eq]; all_goals norm_num [Skein.SeparatingCut.collarInterval, referenceDepth]

lemma radial_center : normalMap center = radialPoint referenceDepth := by
  rw [radial (0 : Manifold.Gluing.Band) center referenceDepth (by rw [coordinates_center]; rfl) measure_depth (by rw [coordinates_center]; norm_num), radialPoint, ← ring_v]; rfl

def InOverlap (p : E) : Prop :=
  p ∈ openRect ∧ (timeLane p).2 ∈ SlotChart.unitInterval ∧ ∀ z : Manifold.TorusModel.Torus,
      ((z, normalMap p) : TorusTube) ∈ CapChart.chart.source ∧ chart 8 (enter.act z, p) =
        CapChart.chart (z, normalMap p)

private def radialDepth (v : E) : OpenUnit := WesternCollar.depth (timeLane v).1

private def widthCoord (v : E) : Manifold.Gluing.Band := retract (timeLane v).2

lemma eventually_at_center (z : Manifold.TorusModel.Torus) : ∀ᶠ q in 𝓝 (center, z),
    (q.1 ∈ openRect ∧ (timeLane q.1).2 ∈ SlotChart.unitInterval ∧
    (q.2,normalMap q.1)∈ CapChart.chart.source ∧ chart 8 (enter.act q.2,q.1) = CapChart.chart (q.2,normalMap q.1)) := by
  have h : center∈openRect := by rw [openRect, mem_preimage,coordinates_center]; norm_num
  have j : (timeLane center).2∈ SlotChart.unitInterval := by rw [coordinates_center]; norm_num
  have u : widthCoord center = 0 :=
    Subtype.ext ((retract_val j).trans (congrArg Prod.snd coordinates_center))
  have vs : ContinuousAt retract (timeLane center).2 :=
    IsLocalDiffeomorphAt.contMDiffAt (retraction j) |>.continuousAt
  have vv :=
    (WesternCollar.contMDiffAt_depth (timeLane center).1 (closedRect_subset_grid
          (openRect_subset h)).1).continuousAt
  have d : ContinuousAt (fun q : E × Torus => (q.2, normalMap q.1)) (center, z) :=
    continuousAt_snd.prodMk ((IsLocalDiffeomorph.contMDiff
          isLocalDiffeomorphAt_normalMap).continuous.continuousAt.comp continuousAt_fst)
  have τ : Continuous (fun p : E × Manifold.TorusModel.Torus => (timeLane p.1)) :=
    timeLane.continuous.comp continuous_fst
  let m (x : E × Manifold.TorusModel.Torus) :
      (Manifold.TorusModel.Torus × Manifold.Gluing.Band) × OpenUnit :=
    ((x.2, widthCoord x.1), radialDepth x.1)
  have m' : Tendsto m (𝓝 (center, z)) (𝓝 ((z, 0), referenceDepth)) := by
    rw [show (((z, (0 : Manifold.Gluing.Band)), referenceDepth) : (Manifold.TorusModel.Torus ×
            Manifold.Gluing.Band) × OpenUnit) = m (center, z) from Prod.ext
        (Prod.ext rfl u.symm) measure_depth.symm]
    have h1 : ContinuousAt (fun q : E × Manifold.TorusModel.Torus => widthCoord q.1) (center, z) :=
      ContinuousAt.comp_of_eq vs (f := fun q : E × Manifold.TorusModel.Torus => (timeLane q.1).2)
        (show ContinuousAt (fun q : E × Manifold.TorusModel.Torus => (timeLane q.1).2)
          (center, z) from τ.snd.continuousAt) rfl
    have h2 : ContinuousAt (fun q : E × Manifold.TorusModel.Torus => radialDepth q.1) (center, z) :=
      ContinuousAt.comp_of_eq vv (f := fun q : E × Manifold.TorusModel.Torus => (timeLane q.1).1)
        (show ContinuousAt (fun q : E × Manifold.TorusModel.Torus => (timeLane q.1).1)
          (center, z) from τ.fst.continuousAt) rfl
    exact (continuousAt_snd.prodMk h1).prodMk h2
  filter_upwards [d (CapChart.chart.open_source.mem_nhds (show ((z, normalMap center) : TorusTube) ∈ _ from by rw [radial_center]; exact radialPoint_mem_source z referenceDepth)),
    m'.eventually (wall_eq_inCollar_near z referenceDepth), continuousAt_fst.eventually (isOpen_rect.mem_nhds h),
    (τ.snd.continuousAt).eventually (isOpen_Ioo.mem_nhds j)]
      with q v e p i
  let s := widthCoord q.1; let κ := radialDepth q.1
  have ss : s.val = (timeLane q.1).2 := retract_val (show (timeLane q.1).2 ∈ SlotChart.unitInterval from i)
  have dir :
      normalMap q.1 = toPlane.symm (thickness.inward (CapChart.Edge25.angle (ClosedBand.into s),
            Band.neg (toHalf κ))) :=
    radial s q.1 κ ss.symm rfl (closedRect_subset_grid (openRect_subset p)).1
  refine ⟨p, i, v, ?_⟩
  rw [dir, CapChart.chart_ring]; apply Eq.trans _ (show WesternCollar.openCollar (CapChart.Edge25.boundaryPoint q.2 (ClosedBand.into s), κ) = _ from (e : _).symm)
  change chart 8 (enter.act _, _) = WesternCollar.parametrize ((timeLane _).1,
      CapChart.Edge25.boundaryPoint q.2 (ClosedBand.into s))
  refine (congrArg (fun v : E => chart 8 (enter.act q.2, v)) (Eq.symm ?_)).trans
    (grid_follows q.2 s (timeLane q.1).1)
  rw [ss]; exact timeLane.symm_apply_apply _

lemma eventually_inOverlap : ∀ᶠ q in 𝓝 center, InOverlap q := by
  let T (q) (z : Manifold.TorusModel.Torus) := (q ∈ openRect ∧ (timeLane q).2 ∈ SlotChart.unitInterval ∧
    (z, normalMap q) ∈ CapChart.chart.source ∧ chart 8 (enter.act z, q) = CapChart.chart (z, normalMap q))
  have d :=
    (show IsCompact (univ : Set Torus) from isCompact_univ).eventually_forall_of_forall_eventually
      (P := T) (x₀ := center) (fun z _ => eventually_at_center z)
  filter_upwards [d] with q i using ⟨(i (1, 1) trivial).1, (i (1, 1) trivial).2.1,
      fun z => (i z trivial).2.2⟩

private lemma exists_transition : ∃ p : Manifold.SmoothPartialEquiv E E E E, center∈p.source ∧ EqOn normalMap p p.source ∧ p.source ⊆ {x|InOverlap x} :=
   Manifold.IsLocalDiffeomorphAt.exists_source_subset (isLocalDiffeomorphAt_normalMap center)
     eventually_inOverlap

def transition : Manifold.SmoothPartialEquiv E E E E := exists_transition.choose

lemma within (p) (h : p ∈ transition.source) : transition p = normalMap p ∧ InOverlap p :=
  ⟨(exists_transition.choose_spec.2.1 h).symm, exists_transition.choose_spec.2.2 h⟩

lemma center_mem_source : center ∈ transition.source := exists_transition.choose_spec.1

lemma fixed_mem_target : radialPoint referenceDepth ∈ transition.target := by
  rw [← radial_center, ← (within _ center_mem_source).1]; exact transition.mem_target center_mem_source

def InTarget (t : OpenUnit) : Prop := ∀ x ∈ productDisk, (rescaleTube t x).2 ∈ transition.target

lemma eventually_inTarget : ∀ᶠ t in 𝓝 referenceDepth, InTarget t := by
  apply (from_tube (fun t x => rescaleTube t x) (W := Prod.snd ⁻¹' transition.target) compact_disk
      (continuous_snd.isOpen_preimage _ transition.open_target) continuous_rescaleTube)
  rintro ⟨t, x⟩ h; obtain rfl : t = referenceDepth := h.1; change (rescaleTube referenceDepth x).2 ∈ transition.target; rw [rescaleTube_fixed]; exact fixed_mem_target

end InsetTube.PolarTransition

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped _root_.Topology _root_.Manifold ContDiff Function
open Set _root_.Topology TopologicalSpace Filter Function _root_.Manifold
  Manifold.PartialDiffeomorph
noncomputable section
namespace InsetTube
open ExoticSphere Manifold.Gluing _root_.OAI.Geometry.ExoticSphere.Lattice Bars CapGluing BoundaryFraming
open Skein Skein.Isotopy CapChart Cap

open Manifold.Surface Lattice.CollarWidth Manifold.TorusGluing BoundaryFraming.AlternatingStrips
variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (e : Reparametrization.PreservesIdentity H)

open Skein.SeparatingCut
local notation "E" => Skein.Euclidean 2
lemma exists_upperDepth : ∃ t, referenceDepth < t ∧ WithinBand t ∧ PolarTransition.InTarget t := by
  obtain ⟨t,v,h⟩:= (Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (t:=Set.Ioi referenceDepth) (eventually_withinBand.and PolarTransition.eventually_inTarget)) self_mem_nhdsWithin)) -- Order sets swapped.
  exact ⟨_, h, v⟩

def upperDepth : OpenUnit := exists_upperDepth.choose

lemma upperDepth_withinBand : WithinBand upperDepth := exists_upperDepth.choose_spec.2.1

lemma upperDepth_in_transition : PolarTransition.InTarget upperDepth :=
  exists_upperDepth.choose_spec.2.2

lemma upperDepth_pos : 0 < radialSeparation upperDepth :=
  radialSeparation_pos exists_upperDepth.choose_spec.1

def depths (z : Bool) : OpenUnit := if z then upperDepth else referenceDepth

def scaleSpin : E≃L[ℝ] E := (spin.trans
   (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E) (Units.mk0 _ upperDepth_pos.ne')))

def rescaleNormal (v : E) := radialMidpoint upperDepth + scaleSpin v

lemma rescaleNormal_apply (v : E) :
    rescaleNormal v = radialMidpoint upperDepth+radialSeparation upperDepth•spin v := rfl

lemma normal_rescale (v) : fderiv ℝ rescaleNormal v = scaleSpin.toContinuousLinearMap :=
  (scaleSpin.hasFDerivAt.const_add (radialMidpoint upperDepth) |>.fderiv)
local notation "𝓑" => 𝓘(ℝ,TubeModel)
def rescaleDiffeomorph : TorusTube ≃ₘ⟮𝓑, 𝓑⟯ TorusTube where
  toFun := Prod.map id rescaleNormal
  invFun z := (z.1, scaleSpin.symm (z.2-radialMidpoint upperDepth))
  left_inv x:=by simp only [rescaleNormal,Prod.map,id_eq,add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply]
  right_inv x := by
    simp only [rescaleNormal, Prod.map, id_eq, ContinuousLinearEquiv.apply_symm_apply]; rw [add_sub_cancel]
  contMDiff_toFun := by
    have t :
        ContMDiff (𝓘(ℝ, TorusModel).prod (𝓡 2)) (𝓘(ℝ, TorusModel).prod (𝓡 2)) ∞
          (Prod.map (id (α := Torus)) rescaleNormal) :=
      contMDiff_fst.prodMk (((contDiff_const.add scaleSpin.contDiff).contMDiff.comp
            (f := Prod.snd (α := Torus)) contMDiff_snd))
    rw [← modelWithCornersSelf_prod] at t; exact t
  contMDiff_invFun := by
    have t :
        ContMDiff (𝓘(ℝ, TorusModel).prod (𝓡 2)) (𝓘(ℝ, TorusModel).prod (𝓡 2)) ∞
          (fun z : TorusTube => (z.1, scaleSpin.symm (z.2-radialMidpoint upperDepth))) :=
      contMDiff_fst.prodMk (scaleSpin.symm.contDiff.contMDiff.comp
          (contMDiff_snd.sub contMDiff_const))
    rw [← modelWithCornersSelf_prod] at t; exact t

lemma rescaleNormal_mark (i : Bool) : rescaleNormal (parallelPoint i) = radialPoint (depths i) := by
 have h :=
   (show toPlane (parallelPoint i) = (ParallelTori.axis 0 i :
         ℝ) from (by simp [ParallelTori.coord, toPlane, Complex.orthonormalBasisOneI_repr_symm_apply]))
 have m : toPlane (spin (parallelPoint i)) = (ParallelTori.axis 0 i) • (bearing : ℂ) := by
   change toPlane (toPlane.symm (_root_.rotation bearing (toPlane (parallelPoint i)))) = _; rw [toPlane.apply_symm_apply, h, rotation_apply, Complex.real_smul, mul_comm]
 apply toPlane.injective; rw [rescaleNormal_apply, map_add, map_smul, radialMidpoint, radialPoint, toPlane.apply_symm_apply, toPlane.apply_symm_apply, m, smul_smul, ← add_smul]
 congr 1
 dsimp only [depths, radialSeparation, ParallelTori.axis]
 cases i <;> simp <;> ring

def markedTube : FramedTube CappedManifold where
 chart := rescaleDiffeomorph.toPartialDiffeomorph.trans chart
 source_contains p k := ⟨trivial, (upperDepth_withinBand p ⟨k.1, Metric.ball_subset_closedBall k.2⟩).1⟩

theorem betweenCuts_marked :
    ParallelTori.BetweenCuts (S := WesternCollar.cut o e) markedTube band := by
  rintro x ⟨p, k, rfl⟩; exact (upperDepth_withinBand p ⟨k.1, Metric.ball_subset_closedBall (ParallelTori.lies k).2⟩).2

private lemma spin_det : spin.toContinuousLinearMap.det = 1 := by
  change LinearMap.det _ = 1
  exact (LinearMap.det_conj (_root_.rotation bearing).toLinearEquiv.toLinearMap
      toPlane.symm.toLinearEquiv).trans (det_rotation bearing)

lemma det_scaleSpin_pos : 0 < scaleSpin.toContinuousLinearMap.det := by
  have p :
      scaleSpin.toContinuousLinearMap.toLinearMap = radialSeparation upperDepth •
        spin.toContinuousLinearMap.toLinearMap := rfl
  change 0 < LinearMap.det _; rw [p, LinearMap.det_smul]
  apply mul_pos (pow_pos upperDepth_pos _)
  change 0 < spin.toContinuousLinearMap.det; rw [spin_det]; norm_num

def framePair : ParallelTori.FramedPair chart where
  slice i := ⟨rescaleNormal (parallelPoint i), (basisOn i).symm.trans scaleSpin, fun z => by rw [rescaleNormal_mark]; exact radialPoint_mem_source ..⟩
  centers_ne u := parallelPoint_sep (scaleSpin.injective (add_left_cancel u.symm))

private lemma tube_point_eq (z : Torus) (i : Bool) :
    markedTube.sliceMap (parallelPoint i) z = (framePair.slice i).param z := rfl

lemma chart_frame (i : Bool) (z : Torus) (v : TubeModel) :
 framePair.sheet.frame (markedTube.sliceMap (parallelPoint i) z) (markedTube.chart.tangent
     (z, (parallelPoint i).val) v) = basisOn i v.2 := by
 rw [tube_point_eq]
 let f := rescaleDiffeomorph.toPartialDiffeomorph
 have hq := tangent_trans f chart (markedTube.mem_source (parallelPoint i) z)
 change framePair.sheet.frame ((framePair.slice i).param z) ((f.trans chart).tangent
     (z, (parallelPoint i).val) v) = _
 rw [hq]; erw [framePair.frame_apply]
 let t := ((rescaleDiffeomorph (z, (parallelPoint i).val)).2)
 change (basisOn i) (scaleSpin.symm _) = _
 apply congrArg (basisOn i)
 change scaleSpin.symm ((mfderiv 𝓑 𝓑 rescaleDiffeomorph (z, (parallelPoint i).val) v).2) = _
 rw [ParallelTori.normal_component (g := rescaleDiffeomorph) (f := rescaleNormal)
     (rescaleDiffeomorph.contMDiff.mdifferentiable (by simp) _)
     (contDiff_const.add scaleSpin.contDiff|>.contDiffAt) (EventuallyEq.rfl) _, normal_rescale]
 exact scaleSpin.symm_apply_apply _

private lemma chosen_sign (i : Bool) :
    0 < (framePair.slice i).frame.toContinuousLinearMap.det*(basisOn
        i).toContinuousLinearMap.det := by
 let b := basisOn i
 have m :
     (framePair.slice i).frame.toContinuousLinearMap.det = scaleSpin.toContinuousLinearMap.det *
       b.symm.toContinuousLinearMap.det :=
   LinearMap.det_comp ..
 rw [m, mul_assoc]; erw [← LinearMap.det_comp]
 change 0 < scaleSpin.toContinuousLinearMap.det * LinearMap.det
   (b.symm.toContinuousLinearMap.toLinearMap.comp b.toContinuousLinearMap.toLinearMap)
 rw [show _ = LinearMap.id from (LinearMap.ext (fun x => b.symm_apply_apply x) : b.symm.toContinuousLinearMap.toLinearMap.comp b.toContinuousLinearMap.toLinearMap = LinearMap.id), LinearMap.det_id, mul_one]; exact det_scaleSpin_pos

theorem image_sheet :
    framePair.sheet = Tube.Filling.parallelPair (S := WesternCollar.cut o e) markedTube := by
 let a := Tube.Filling.closedPair_framed (S := WesternCollar.cut o e) markedTube
 apply FramedSubmanifold.ext
 · rw [ParallelTori.FramedPair.support_eq_iUnion]
   have p :
       (Tube.Filling.parallelPair (S := WesternCollar.cut o e) markedTube).support=⋃ s,
         range (markedTube.sliceMap (parallelPoint s)) := a.range
   rw [p]
   apply iUnion_congr; exact fun i => (framePair.slice i).support_eq_range
 intro x l; rw [ParallelTori.FramedPair.support_eq_iUnion] at l
 obtain ⟨i, l⟩ := mem_iUnion.mp l; obtain ⟨z, h⟩ := (framePair.slice i).support_eq_range ▸ l
 rw [show x = markedTube.sliceMap (parallelPoint i) z from h.symm]
 apply ContinuousLinearMap.ext; intro v
 obtain ⟨v, rfl⟩ :=
   (markedTube.chart.tangentIso (markedTube.mem_source (parallelPoint i) z)).surjective v
 exact (chart_frame i z v).trans (a.frame ..).symm

local notation "ct" => (WesternCollar.cut o e)
private lemma framePair_eq_actual :
    framePair.skeinClass o H = LasagnaModule.mk (Tube.Filling.closedPair (S := ct) markedTube) := by

 suffices p :
     ∀ w : FramedSubmanifold AmbientSpace CappedManifold 2, w = Tube.Filling.parallelPair
       (S := ct) markedTube → ∀k : IsCompact w.support,
       LasagnaModule.classOf (Diagram.closedSheet o w k Diagram.vacuumLinks) (Diagram.vacuumVal H) = LasagnaModule.mk (Tube.Filling.closedPair (S := ct) markedTube) from p _ (image_sheet ..) framePair.isCompact_support
 intro w r; subst w; intro; rfl

def normalDisk := toPlane ⁻¹' Metric.ball (0 : ℂ) thickness.outerRadius

theorem rectangle : univ×ˢnormalDisk ⊆ chart.source := by
  rintro ⟨x, v⟩ ⟨a, t⟩; refine ⟨a, ?_⟩
  by_cases h : toPlane v ∈ closedUnitDisk
  · exact disc_subset_extendedDisc h
  right
  set z := toPlane v
  have V : z ≠ 0 :=
    fun k => h (k ▸ (show (0 : ℂ) ∈ closedUnitDisk from Metric.mem_closedBall_self zero_le_one))
  obtain ⟨⟨r, w⟩, g⟩ := mem_range_logPolar z V
  have m := (norm_logPolar (r, w) : ‖logPolar (r, w)‖ = Real.exp w)
  rw [show logPolar (r, w) = z from g] at m
  have l : 1 < Real.exp w := m ▸ lt_of_not_ge (mt (mem_closedUnitDisk z).2 h)
  have L := mem_ball_zero_iff.mp (show z ∈ _ from t)
  have e := Real.exp_lt_exp.mp (show Real.exp w < Real.exp thickness.width from m ▸ L)
  let q : Manifold.Gluing.Band := ⟨w/thickness.width, (by constructor <;> first
      | (simpa using ((div_lt_iff₀ thickness.positive).2 (by simpa using e)))
      | exact lt_trans (by norm_num:(-1:ℝ)<0) (div_pos (Real.one_lt_exp_iff.mp l) thickness.positive) )⟩
  use (r, Band.reflect q); change logPolar (r, thickness.width * (- (-(w/thickness.width)))) = z
  rw [neg_neg, mul_div_cancel₀, g]; exact thickness.positive.ne'

abbrev markedPair := Tube.Filling.closedPair (S := WesternCollar.cut o e) markedTube

def capPair (t : ClosedBand) (l : Bool → Half) (p : l false ≠ l true) : Filling o H :=
 let Q := Edge25.framedPair t l p; ⟨0, Diagram.vacuumLinks, 0, Diagram.closedSheet o _ Q.isCompact_support _, Diagram.vacuumVal H⟩

lemma capPair_eq_marked (t : ClosedBand) (l : Bool → Half) (p : l false ≠ l true) :
    LasagnaModule.mk (capPair o (H := H) t l p) = LasagnaModule.mk (markedPair o e) := by
 rw [← framePair_eq_actual]
 change (Edge25.framedPair t l p).skeinClass o H = _
 apply Eq.symm; apply ParallelTori.skeinClass_eq_of_same_orientation o H ( (convex_ball 0 _).linear_preimage toPlane.toLinearMap) _ rectangle
 · intro i; change toPlane (rescaleNormal (parallelPoint i)) ∈ Metric.ball _ _
   rw [rescaleNormal_mark, radialPoint, toPlane.apply_symm_apply, ← ring_v]; exact mem_ball_zero_iff.mpr (thickness.norm_outward_lt _)
 · intro i; apply Metric.closedBall_subset_ball (CollarWidth.one_lt_outerRadius _); exact Edge25.pushOff_mem_disc ..
 · exact chosen_sign
 exact (toPlane.continuous.tendsto 0) ((toPlane.map_zero).symm ▸ Metric.ball_mem_nhds (0 : ℂ)
     (Real.exp_pos _))

end InsetTube

end

end OAI.Geometry.ExoticSphere
