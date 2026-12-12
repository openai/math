import OAI.Geometry.ExoticSphere.Decomposition.CablePunctures
import OAI.Geometry.ExoticSphere.VertexCharge.Models
import OAI.Geometry.Manifold.Collars.TorusAttachments

/-!
The branched double cover supplies the cable mapping torus and its boundary parametrization.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Seams.CableCover
open Set Function Filter _root_.Topology
open Manifold.Gluing
open Decomposition Pages.PlanarCurves

open Manifold.Collars.InteriorCuts Skein.FramedCurve Manifold.PlanarIsotopy
open Skein.FramedFamily
open Manifold.Surface (smoothCircle smoothPlane)

def boundaryLabels : Legs :=
  Equiv.ofBijective pantsEnds.endIndex
    ⟨pantsEnds.distinct, by
      rintro (_|i)
      · exact ⟨0, rfl⟩
      · fin_cases i
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩⟩

structure BranchedCover (M : Manifold.Collars.OrientedManifold 3) (b : Bool) where
  fiberModel : VertexCharge.VertexModel M b
  cable : b = true
  holes : Legs
  branch_label : holes 2 = none
  coverChart : CoverChart boundaryLabels
  baseChart : BaseChart holes

namespace PlanarChart
variable {a b : ℂ} (c : PlanarChart a b)

lemma mem_domain (x) : c.f x ≠ a ∧ c.f x ≠ b :=
  (c.range_iff _).mp (mem_range_self x)

local instance : Nonempty Page.X := ⟨cuff none (1,1)⟩

def inverse : ℂ → Page.X := invFun c.f

lemma read {z} (h : z ≠ a ∧ z ≠ b) :
    c.f (c.inverse z) = z := invFun_eq ((c.range_iff z).mpr h)

end PlanarChart

namespace BranchedCover
variable {M : Manifold.Collars.OrientedManifold 3} {b : Bool} (c : BranchedCover M b)

private def deckTransform : Page.X → Page.X :=
  c.coverChart.inverse ∘ Neg.neg ∘ c.coverChart.f

private lemma deckTransform_coverChart (x) :
    c.coverChart.f (c.deckTransform x) = -c.coverChart.f x :=
  c.coverChart.read ⟨fun e => (c.coverChart.mem_domain x).2 (neg_eq_iff_eq_neg.mp e),
    fun e => (c.coverChart.mem_domain x).1 (neg_injective e)⟩

private lemma deckTransform_involutive : Involutive c.deckTransform := by
  intro x
  apply c.coverChart.inj
  rw [deckTransform_coverChart, deckTransform_coverChart, neg_neg]

def deckEmbedding : Manifold.Collars.OrientedEmbedding Page Page where
  f := c.deckTransform
  inj := c.deckTransform_involutive.injective
  preservesOrientation := by
    have neg :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
          Manifold.Orientation.complexOrientation Neg.neg := by
      simpa using Manifold.Orientation.positive_complex_mul (show (-1 : ℂ) ≠ 0 by norm_num)
    apply c.coverChart.pos.of_comp_left c.coverChart.inj
    rw [show c.coverChart.f ∘ c.deckTransform = Neg.neg ∘ c.coverChart.f from funext
        c.deckTransform_coverChart]
    exact c.coverChart.pos.comp neg

private lemma reflects (i : Fin 3) (θ : Circle) :
    ∃ j ψ, ∀ d, -(coverCuff i d θ) = coverCuff j d ψ := by
  fin_cases i
  · refine ⟨0, -θ, fun d => ?_⟩
    change -(radialCoord d θ)⁻¹ = (radialCoord d (-θ))⁻¹
    rw [radialCoord_neg, inv_neg]
  · exact ⟨2, θ, fun _ => rfl⟩
  · exact ⟨1, θ, fun d => neg_neg (1+radialCoord d θ)⟩

lemma radial : pantsEnds.PreservesEnds c.deckEmbedding := by
  apply pantsEnds.preservesEnds_of_cuffs c.deckEmbedding c.deckTransform_involutive
  intro i θ
  obtain ⟨j, ψ, k⟩ := reflects i θ
  refine ⟨j, ψ, fun t ht => c.coverChart.inj ?_⟩
  obtain ⟨d, hd, rfl⟩ : ∃ d ∈ span, t = 4*d :=
    ⟨t/4, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  change c.coverChart.f (c.deckTransform (cuff (boundaryLabels i) _)) = c.coverChart.f
    (cuff (boundaryLabels j) _)
  rw [deckTransform_coverChart, c.coverChart.at_cuff i hd, c.coverChart.at_cuff j hd, k]

private def projection (x : Page.X) : Page.X :=
  c.baseChart.inverse (c.coverChart.f x ^ 2)

private lemma projection_baseChart {x} (h : c.coverChart.f x ≠ 0) :
    c.baseChart.f (c.projection x) = c.coverChart.f x ^ 2 := by
  apply c.baseChart.read
  refine ⟨fun e => ?_, pow_ne_zero _ h⟩
  have k := c.coverChart.mem_domain x
  exact (sq_eq_one_iff.mp e).elim k.1 k.2

private lemma base_pos {x} (h : c.coverChart.f x ≠ 0) :
    Manifold.Orientation.PreservesOrientationAt Page.orientation Page.orientation c.projection
      x := by
  apply (c.baseChart.pos.pointwise _).of_comp_left c.baseChart.inj
  apply ((c.coverChart.pos.pointwise x).comp
    (Manifold.Orientation.Surface.positiveAt_of_holomorphicChart (Manifold.Surface.Squaring.localBiholomorphAt_square _ h))).germ
  exact (((LocalDiffeoAt.continuous (c.coverChart.pos.regular x)).eventually
        (eventually_ne_nhds h))).mono
    (fun _ hy => (c.projection_baseChart hy).symm)

private lemma base_cover (z : Page.X) :
    ∃ x, c.coverChart.f x ≠ 0 ∧ c.projection x = z := by
  obtain ⟨u, h⟩ : ∃ u : ℂ, u^2 = c.baseChart.f z :=
    ⟨_, Manifold.Surface.Squaring.square_sqrt _⟩
  obtain ⟨a, b⟩ := c.baseChart.mem_domain z
  rw [← h] at a b
  obtain ⟨x, rfl⟩ := (c.coverChart.range_iff u).mpr (not_or.mp (mt sq_eq_one_iff.mpr a))
  have k : c.coverChart.f x ≠ 0 := by intro e; simp [e] at b
  exact ⟨x, k, c.baseChart.inj ((c.projection_baseChart k).trans h)⟩

section

private def halfTurn (t : ℝ) := spin (t/2)

private def fiberAngle (z : ℂ) (t : ℝ) :=
  (phase z)⁻¹ * halfTurn t

private lemma halfTurn_sq (t) : halfTurn t ^ 2 = spin t := by
  rw [halfTurn, sq, ← spin_add]
  ring_nf

private lemma halfTurn_shift (t) : halfTurn (t+1) = -halfTurn t := by
  rw [halfTurn, add_div, spin_add, spin_half]
  exact Subtype.ext (mul_neg_one (halfTurn t : ℂ))

private lemma spin_one (t) : spin (t+1) = spin t :=
  spin_eq.mpr ⟨1, by simp⟩

private lemma spin_injectiveNear {t u} (h : |t-u| < 1) (e : spin t = spin u) :
    t = u := by
  obtain ⟨_, _⟩ := abs_lt.mp h
  rcases lt_trichotomy t u with l|l|l
  · exact (spin_ne l (by linarith) e).elim
  · exact l
  · exact (spin_ne l (by linarith) e.symm).elim

private lemma halfTurn_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation halfTurn :=
  (Manifold.Orientation.positive_real (f := (·/2)) (by fun_prop) (by intro; simp)).comp spin_positive

private lemma halfTurn_onto : Surjective halfTurn := by
  intro z
  obtain ⟨t, rfl⟩ := spin_surj z
  exact ⟨t*2, by simp [halfTurn]⟩

private lemma fiberAngle_shift {z} (h : z ≠ 0) (t) :
    fiberAngle (-z) (t+1) = fiberAngle z t := by
  rw [fiberAngle, fiberAngle, halfTurn_shift, phase_neg h]
  apply Subtype.ext
  rw [Circle.coe_mul, Circle.coe_inv, Circle.coe_mul, Circle.coe_inv]
  change (-(phase z : ℂ))⁻¹ * -(halfTurn t : ℂ) = _
  rw [inv_neg, neg_mul_neg]

private lemma fiberAngle_short {z t u} (h : |t-u| < 2)
    (e : fiberAngle z t = fiberAngle z u) : t = u := by
  have k : |t/2-u/2| < 1 := by
    rw [← sub_div, abs_div]; norm_num; linarith
  have := spin_injectiveNear k (mul_left_cancel e)
  linarith

private lemma fiberAngle_surj (z) : Surjective (fiberAngle z) := by
  intro u
  obtain ⟨t, e⟩ := halfTurn_onto (phase z * u)
  exact ⟨t, by rw [fiberAngle, e, inv_mul_cancel_left]⟩

end

def mappingTorusMap (p : Page.X × ℝ) : M.X := by
  classical
  exact if c.coverChart.f p.1 = 0 then (c.fiberModel.tube c.cable).f (spin p.2,
      VertexCharge.diskCenter)
    else c.fiberModel.base.f (fiberAngle (c.coverChart.f p.1) p.2, c.projection p.1)

private lemma axis {x} (h : c.coverChart.f x = 0) (t) :
    c.mappingTorusMap (x, t) = (c.fiberModel.tube c.cable).f (spin t, VertexCharge.diskCenter) :=
      ite_eq_left h

private lemma off_branch {x} (h : c.coverChart.f x ≠ 0) (t) :
    c.mappingTorusMap (x, t) = c.fiberModel.base.f (fiberAngle (c.coverChart.f x) t,
        c.projection x) := ite_eq_right h

lemma shift (x t) : c.mappingTorusMap (c.deckEmbedding.f x, t+1) = c.mappingTorusMap (x, t) := by
  change c.mappingTorusMap (c.deckTransform x, _) = _
  by_cases h : c.coverChart.f x = 0
  · rw [c.axis (show c.coverChart.f (c.deckTransform x) =
          0 by rw [deckTransform_coverChart, h, neg_zero]), c.axis h, spin_one]
  have k : c.coverChart.f (c.deckTransform x) ≠ 0 := by rwa [deckTransform_coverChart,neg_ne_zero]
  have e : c.projection (c.deckTransform x) = c.projection x := by
    apply c.baseChart.inj; rw [c.projection_baseChart k, c.projection_baseChart h, deckTransform_coverChart, neg_sq]
  rw [c.off_branch k, c.off_branch h, deckTransform_coverChart, fiberAngle_shift h, e]

lemma short {x y} (h : |x.2-y.2| < 1) (e : c.mappingTorusMap x = c.mappingTorusMap y) :
    x = y := by
  obtain ⟨x, t⟩ := x
  obtain ⟨y, u⟩ := y
  dsimp only at h
  by_cases a : c.coverChart.f x = 0
  · rw [c.axis a] at e
    by_cases d : c.coverChart.f y = 0
    · rw [c.axis d] at e
      exact Prod.ext (c.coverChart.inj (a.trans d.symm))
        (spin_injectiveNear h (congrArg Prod.fst ((c.fiberModel.tube _).inj e)))
    rw [c.off_branch d] at e
    exact (c.fiberModel.bypass _ _ ⟨_, e.symm⟩).elim
  rw [c.off_branch a] at e
  by_cases d : c.coverChart.f y = 0
  · rw [c.axis d] at e
    exact (c.fiberModel.bypass _ _ ⟨_, e⟩).elim
  rw [c.off_branch d] at e
  obtain ⟨k, l⟩ := Prod.mk.inj (c.fiberModel.base.inj e)
  rcases Manifold.Surface.Squaring.square_eq_iff.mp
    (((c.projection_baseChart a).symm.trans (congrArg c.baseChart.f l)).trans (c.projection_baseChart d)) with r|r
  · rw [r] at k
    exact Prod.ext (c.coverChart.inj r) (fiberAngle_short (h.trans (by norm_num)) k)
  rw [r, ← fiberAngle_shift d] at k
  obtain ⟨_, _⟩ := abs_lt.mp h
  have := fiberAngle_short (by rw [abs_lt]; constructor <;> linarith) k
  exfalso; linarith

lemma onto : Surjective c.mappingTorusMap := by
  intro y
  rcases c.fiberModel.cover y with ⟨⟨z,u⟩,rfl⟩|⟨_,z,rfl⟩
  · obtain ⟨x, h, rfl⟩ := c.base_cover u
    obtain ⟨t, rfl⟩ := fiberAngle_surj (c.coverChart.f x) z
    exact ⟨(x, t), c.off_branch h t⟩
  obtain ⟨t, rfl⟩ := spin_surj z
  obtain ⟨x, h⟩ := (c.coverChart.range_iff 0).mpr (by constructor <;> norm_num)
  exact ⟨(x, t), c.axis h t⟩

private lemma halfTurn_smooth (t) : SmoothAt R smoothCircle halfTurn t :=
  LocalDiffeoAt.smoothAt (halfTurn_pos.regular t)

private lemma order {Y : Manifold.Collars.OrientedManifold 2} :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst Y.orientation
        Manifold.Orientation.circleOrientation) (VertexCharge.body Y).orientation Prod.swap := by
  simpa using! Manifold.Orientation.positive_swap Y.orientation
    Manifold.Orientation.circleOrientation

private lemma pos_off_branch {x} (h : c.coverChart.f x ≠ 0) (t) :
    Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.rightFirst Page.orientation
        Manifold.Orientation.realOrientation) M.orientation c.mappingTorusMap (x, t) := by
  have kx := smoothAt_fst (A := Page.toOpenManifold) (B := R) (z := (x, t))
  have kt := smoothAt_snd (A := Page.toOpenManifold) (B := R) (z := (x, t))
  have s :
      SmoothAt (Page.toOpenManifold.prod R) smoothCircle (fun p => fiberAngle
          (c.coverChart.f p.1) p.2) (x, t) :=
    (((kx.comp_smoothMap (LocalDiffeoAt.smoothAt (c.coverChart.pos.regular _))).comp_smoothMap
      (phase_smooth h)).comp_smoothMap (LocalDiffeoAt.smoothAt (Manifold.Orientation.negative_reflect_circ.regular _))).mulCirc
      (kt.comp_smoothMap (halfTurn_smooth t))
  have k := Manifold.Orientation.positiveAt_skew_right s (c.base_pos h)
    ((halfTurn_pos.comp (Manifold.Orientation.positive_rotation ((phase (c.coverChart.f x))⁻¹))).pointwise _)

  apply (k.comp ((order.comp c.fiberModel.base.preservesOrientation).pointwise _)).germ
  have hw : ContinuousAt (fun p : Page.X × ℝ => c.coverChart.f p.1) (x, t) :=
    (LocalDiffeoAt.continuous (c.coverChart.pos.regular _)).comp continuousAt_fst
  exact (hw.eventually (eventually_ne_nhds h)).mono fun p hp => (c.off_branch hp p.2).symm

section

private def NearBranch (x : Page.X) := ‖c.coverChart.f x‖ < 1/32

private lemma nearBranch_open {x} (h : c.NearBranch x) : ∀ᶠ y in 𝓝 x, c.NearBranch y :=
  (LocalDiffeoAt.continuous (c.coverChart.pos.regular _)).norm (gt_mem_nhds h)

private lemma nearBranch {x} (h : c.coverChart.f x = 0) : c.NearBranch x := by
  rw [NearBranch, h]
  norm_num

private def branchCoord (x : Page.X) : VertexCharge.orientedOpenDisk.X := by
  classical
  exact if h : c.NearBranch x then ⟨32*c.coverChart.f x, by
    change ‖32*c.coverChart.f x‖ < 1
    unfold NearBranch at h
    rw [norm_mul]; norm_num; linarith⟩ else VertexCharge.diskCenter

private lemma branchCoord_eq {x} (h : c.NearBranch x) :
    (c.branchCoord x).val = 32*c.coverChart.f x := by rw [branchCoord,dite_eq_left h]

private lemma branchCoord_pos {x} (h : c.NearBranch x) :
    Manifold.Orientation.PreservesOrientationAt Page.orientation VertexCharge.orientedOpenDisk.orientation
      c.branchCoord x := by
  apply (VertexCharge.positive_disk.pointwise _).of_comp_left Subtype.val_injective
  apply ((c.coverChart.pos.comp (Manifold.Orientation.positive_complex_mul
    (by norm_num : (32:ℂ) ≠ 0))).pointwise x).germ
  exact (c.nearBranch_open h).mono fun _ k => (c.branchCoord_eq k).symm

private def branchDisk (p : Page.X × ℝ) :=
  VertexCharge.spinDisk (halfTurn p.2)⁻¹ (c.branchCoord p.1)

private lemma branchDisk_smooth {x} (h : c.NearBranch x) (t) :
    SmoothAt (Page.toOpenManifold.prod R) VertexCharge.orientedOpenDisk.toOpenManifold c.branchDisk
      (x, t) := by
  have kx := smoothAt_fst (A := Page.toOpenManifold) (B := R) (z := (x, t))
  have kt := smoothAt_snd (A := Page.toOpenManifold) (B := R) (z := (x, t))
  exact (((kt.comp_smoothMap (halfTurn_smooth _)).pair
    ((smoothAt_const (B := smoothCircle) (1 : Circle)).pair
      (kx.comp_smoothMap (LocalDiffeoAt.smoothAt (c.branchCoord_pos h).regular)))).comp_smoothMap
        (smoothAt_of_global (A := smoothCircle.prod VertexCharge.diskBundle.toOpenManifold) (B := VertexCharge.diskBundle.toOpenManifold)
          VertexCharge.smooth_spinDiskBundle _)).snd

private lemma branchDisk_zero {x} (h : c.coverChart.f x = 0) (t) :
    c.branchDisk (x, t) = VertexCharge.diskCenter := by
  apply Subtype.ext
  change ((halfTurn t)⁻¹ : Circle).val * (c.branchCoord x).val = 0
  rw [c.branchCoord_eq (c.nearBranch h), h, mul_zero, mul_zero]

private lemma branchDisk_radialCoord {x} (h : c.NearBranch x) (t)
    {d} {θ : Circle} (e : c.coverChart.f x = radialCoord d θ) :
    (c.branchDisk (x, t)).val = (4*d) • ((θ / halfTurn t : Circle) : ℂ) := by
  change ((halfTurn t)⁻¹ : Circle).val * (c.branchCoord x).val = _
  rw [c.branchCoord_eq h, e, radialCoord, div_eq_mul_inv θ, Circle.coe_mul,
    Complex.real_smul, Complex.real_smul]
  push_cast
  ring

private lemma near_branch {x} (h : c.NearBranch x) (t) :
    c.mappingTorusMap (x, t) = (c.fiberModel.tube c.cable).f (spin t, c.branchDisk (x, t)) := by
  by_cases k : c.coverChart.f x = 0
  · rw [c.axis k, c.branchDisk_zero k]
  obtain ⟨d, hd, θ, e⟩ : ∃ d ∈ span, ∃ θ, c.coverChart.f x = radialCoord d θ := by
    unfold NearBranch at h
    refine ⟨‖c.coverChart.f x‖*8, ⟨mul_pos (norm_pos_iff.mpr k) (by norm_num),
      by linarith⟩,polarAngle (c.coverChart.f x),?_⟩
    rw [radialCoord, mul_div_cancel_right₀ _ (by norm_num : (8 : ℝ) ≠ 0)]
    exact (polarPoint_polarAngle _).symm
  rw [c.off_branch k, c.fiberModel.overlap _ _ _ _ _ (mul_pos (by norm_num) hd.1)
    (c.branchDisk_radialCoord h t e)]
  apply congrArg c.fiberModel.base.f
  congr 1
  · rw [e, fiberAngle, phase_radialCoord hd, inv_div, div_eq_inv_mul]
  · rw [div_pow, ← halfTurn_sq, mul_comm, div_mul_cancel,
      show 4*d/4 = d by ring, ← c.branch_label]
    apply c.baseChart.inj
    rw [c.projection_baseChart k, e, c.baseChart.at_cuff 2 hd]
    exact radialCoord_sq ..

private lemma pos_near_branch {x} (h : c.NearBranch x) (t) :
    Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.rightFirst Page.orientation
        Manifold.Orientation.realOrientation) M.orientation c.mappingTorusMap (x, t) := by
  have k :
      Manifold.Orientation.PreservesOrientationAt Page.orientation VertexCharge.orientedOpenDisk.orientation
        (fun y => c.branchDisk (y, t)) x :=
    (c.branchCoord_pos h).comp ((VertexCharge.positive_spinDisk (halfTurn t)⁻¹).pointwise _)
  have z :=
    Manifold.Orientation.positiveAt_skew_left (c.branchDisk_smooth h t) k
      (spin_positive.pointwise t)
  apply (z.comp ((order.comp (c.fiberModel.tube c.cable).preservesOrientation).pointwise _)).germ
  filter_upwards [continuousAt_fst.eventually
    (c.nearBranch_open h)] with p hp
  exact (c.near_branch hp p.2).symm

end

lemma positive :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst Page.orientation
        Manifold.Orientation.realOrientation) M.orientation c.mappingTorusMap := by
  apply Manifold.Orientation.positive_of
  rintro ⟨x, t⟩
  by_cases h : c.coverChart.f x = 0
  · exact c.pos_near_branch (c.nearBranch h) t
  · exact c.pos_off_branch h t

def mappingTorus : PageSuspension pantsEnds M where
  deck := c.deckEmbedding
  deckSurjective := c.deckTransform_involutive.surjective
  view := c.mappingTorusMap
  onto := c.onto
  positive := c.positive
  compresses := c.short
  shift := c.shift
  radial := c.radial

def leg (i : Fin 3) := (AnnulusInTorus.leg i).castSucc

private lemma fiberAngle_collar (i θ t) {d} (hd : d ∈ span) :
    fiberAngle (coverCuff i d θ) t = (AttachmentCoordinates.raw i θ t).1 := by
  fin_cases i
  · change (phase (radialCoord d θ)⁻¹)⁻¹ * halfTurn t = halfTurn t * θ
    rw [phase_inv hd, inv_inv, mul_comm]
  · change (phase (1 + radialCoord d θ))⁻¹ * halfTurn t = halfTurn t
    rw [phase_plus hd, inv_one, one_mul]
  · change (phase (-(1 + radialCoord d θ)))⁻¹ * halfTurn t = -halfTurn t
    rw [phase_neg (plus_ne hd θ), phase_plus hd]
    apply Subtype.ext
    rw [Circle.coe_mul, Circle.coe_inv]
    change (-1 : ℂ)⁻¹ * (halfTurn t : ℂ) = -(halfTurn t : ℂ)
    simp

private lemma cuffPoint_sq (i θ t d) :
    coverCuff i d θ ^ 2 = baseCuff (leg i) d ((AttachmentCoordinates.raw i θ t).2)⁻¹ := by
  fin_cases i
  · change (radialCoord d θ)⁻¹ ^2 = (squaredRadiusCoord d ((θ^2)⁻¹)⁻¹)⁻¹
    rw [inv_pow, radialCoord_sq, inv_inv]
  · change (1+radialCoord d θ)^2 = (1+radialCoord d θ⁻¹⁻¹)^2
    rw [inv_inv]
  · change (-(1+radialCoord d θ))^2 = (1+radialCoord d θ⁻¹⁻¹)^2
    rw [neg_sq, inv_inv]

lemma coverMap_collar (i θ t) {d} (hd : d ∈ span) :
    c.mappingTorus.view (cuff (pantsEnds.endIndex i) (θ, 4*d), t) =
      c.fiberModel.base.f ((AttachmentCoordinates.raw i θ t).1,
        cuff (c.holes (leg i)) (((AttachmentCoordinates.raw i θ t).2)⁻¹,d)) := by
  let x := cuff (pantsEnds.endIndex i) (θ, 4*d)
  have e : c.coverChart.f x = coverCuff i d θ := c.coverChart.at_cuff i hd θ
  have k : c.coverChart.f x ≠ 0 := e.symm ▸ coverCuff_ne i hd θ
  change c.mappingTorusMap (x, t) = _
  rw [c.off_branch k, e, fiberAngle_collar _ _ _ hd]
  apply congrArg c.fiberModel.base.f
  congr 1
  apply c.baseChart.inj
  rw [c.projection_baseChart k, e, c.baseChart.at_cuff (leg i) hd, cuffPoint_sq i θ t]

end BranchedCover
end Decomposition.Seams.CableCover

end

end OAI.Geometry.ExoticSphere

/-! For either choice of leg as the single (odd-winding) leg. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Decomposition.Seams

open Set Function
open Manifold.Gluing
open Decomposition Manifold.Collars.InteriorCuts

namespace CableCover.BranchedCover
open Manifold.TorusGluing Manifold.TangentOrientation Pages.PlanarCurves

private abbrev cuffDepth (w) := (scaledDepth w).val

private lemma cuffDepth_mem (w) : cuffDepth w ∈ Ioc (0 : ℝ) 8 :=
  ⟨(scaledDepth w).prop.1, (scaledDepth w).prop.2.le.trans (by norm_num)⟩

private lemma cuffDepth_inj : Injective cuffDepth := by
  intro x y h
  change (1-x.val)/4 = (1-y.val)/4 at h
  exact Subtype.ext (by linarith)

private lemma deckTransform_pos (k : ℤ) :
    Manifold.Orientation.PreservesOrientation torus.orientation torus.orientation
      (TorusMatrix.shear k).act := by
  have p := (Manifold.Orientation.positive_turn (P := TorusMatrix.shear k)
    (by simp [TorusMatrix.det,TorusMatrix.shear])).neg
  rwa [show Manifold.Orientation.torusOrientation = torus.orientation.neg from rfl,
      AtlasOrientation.neg_neg] at p

private def cuffParam (h : VertexCharge.Label) (z : Circle × Band) :=
  cuff h (z.1⁻¹, cuffDepth z.2)

private lemma cuffParam_pos (h) :
    Manifold.Orientation.PreservesOrientation annulus.orientation Page.orientation
      (cuffParam h) := by
  have l :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
        Manifold.Orientation.realOrientation.neg cuffDepth :=
    Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.negative_real (f := fun t => (1-t)/4)
      (by fun_prop) (by intro; simp; norm_num))
  have p := Manifold.Orientation.negative_reflect_circ.prod l
  rw [Manifold.Orientation.rightFirst_neg_left, Manifold.Orientation.rightFirst_neg_right,
      AtlasOrientation.neg_neg] at p
  exact Manifold.Orientation.positive_of fun z => (p.pointwise z).comp
    (positiveAt_cuff (by decide) h (cuffDepth_mem z.2))

private lemma cuffParam_eq {h h' z z'} (e : cuffParam h z = cuffParam h' z') :
    h = h' ∧ z = z' := by
  obtain ⟨k, l⟩ := cuff_inj (by decide) (cuffDepth_mem z.2) (cuffDepth_mem z'.2) e
  exact ⟨k, Prod.ext (inv_injective (congrArg Prod.fst l))
    (cuffDepth_inj (congrArg Prod.snd l))⟩

variable {M : Manifold.Collars.OrientedManifold 3} {b : Bool} (c : BranchedCover M b)
variable (k : Fin 2 → ℤ)

private def boundaryParam (j : Fin 2) (p : (slab torus).X) : M.X :=
  let z := (TorusMatrix.shear (k j)).act p.1
  c.fiberModel.base.f (z.1, cuffParam (c.holes j.castSucc) (z.2, p.2))

private lemma boundaryParam_pos (j) :
    Manifold.Orientation.PreservesOrientation (slab torus).orientation M.orientation
      (c.boundaryParam k j) := by
  rw [slab_dir]
  exact ((((deckTransform_pos (k j)).prod (Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.bandOrientation)).comp
    (Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation)).comp ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod
      (cuffParam_pos (c.holes j.castSucc)))).comp c.fiberModel.base.preservesOrientation

def boundaryEmbedding : Manifold.Collars.OrientedEmbedding twoTorusBands M where
  f := uncurry (c.boundaryParam k)
  inj := by
    rintro ⟨i, p⟩ ⟨j, q⟩ e
    obtain ⟨a, d⟩ := Prod.mk.inj (c.fiberModel.base.inj e)
    obtain ⟨g, r⟩ := cuffParam_eq d
    have : i = j := Fin.castSucc_injective _ (c.holes.injective g)
    subst j
    obtain ⟨u, v⟩ := Prod.mk.inj r
    exact Prod.ext rfl (Prod.ext
      ((TorusMatrix.shear (k i)).diffeomorph.injective (Prod.ext a u)) v)
  preservesOrientation := Manifold.Orientation.positive_of fun x =>
    ((torusBandInclusion x.1).preservesOrientation.pointwise x.2).of_comp_right ((c.boundaryParam_pos k x.1).pointwise x.2)

lemma boundaryEmbedding_rule (j x y w) :
    (c.boundaryEmbedding k).f (j, (x, y), w) =
      c.fiberModel.base.f (x * y ^ k j,
        cuff (c.holes j.castSucc) (y⁻¹,(scaledDepth w).val)) := by
  change c.boundaryParam k j ((x, y), w) = _
  unfold boundaryParam
  rw [TorusMatrix.shear_act]
  rfl

private lemma bearing_deckTransform (i θ t) :
    (TorusMatrix.shear (k (AnnulusInTorus.leg i))).act (AttachmentCoordinates.twistedAngleMap k i θ
        t) =
      AttachmentCoordinates.raw i θ t := by
  rw [AttachmentCoordinates.twistedAngleMap]
  obtain ⟨x, y⟩ := AttachmentCoordinates.raw i θ t
  rw [TorusMatrix.shear_act, TorusMatrix.shear_act, zpow_neg, inv_mul_cancel_right]

lemma aligns : AttachmentCoordinates.Match k c.mappingTorus (c.boundaryEmbedding k) := by
  intro i θ t w
  change _ = c.boundaryParam k (AnnulusInTorus.leg i) (AttachmentCoordinates.twistedAngleMap k i θ
      t, w)
  unfold boundaryParam
  have e : 1-w.val = 4*(scaledDepth w).val := by dsimp [scaledDepth]; ring
  rw [bearing_deckTransform, e, c.coverMap_collar i θ t ⟨(scaledDepth w).prop.1,
        (scaledDepth w).prop.2.le⟩]
  rfl

end CableCover.BranchedCover

private lemma holes_exists (f : Fin 2 → VertexCharge.Label) (inj : Injective f)
    (ok : ∀ i, f i ≠ none) :
    ∃ e : CableCover.Legs, e 2 = none ∧ ∀ j : Fin 2, e j.castSucc = f j := by
  let g := ![f 0, f 1, none]
  have k : Injective g := by
    intro i j h
    fin_cases i <;> fin_cases j <;> try rfl
    · exfalso; exact (show (0 : Fin 2) ≠ 1 from by decide).elim (inj h)
    · exact (ok _ h).elim
    · exfalso; exact (show (0 : Fin 2) ≠ 1 from by decide).elim (inj h.symm)
    · exact (ok _ h).elim
    · exact (ok _ h.symm).elim
    · exact (ok _ h.symm).elim
  have b : Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨k, by simp [VertexCharge.Label]⟩
  exact ⟨Equiv.ofBijective g b, rfl, by intro j; fin_cases j <;> rfl⟩

open Incidence

variable {r : HeightSplitting}

/-- The cable geometry for a vertex. -/
structure CablePresentation (P : SeamDecomposition r) {i : Seam}
    (legs : Fin 2 ≃ IncidentSlots i) where
  mappingTorus : CylinderGluing pantsEnds.splitCylinder (VertexCharge.piece P i).inside
  boundaryCharts : BoundaryAttachment mappingTorus
  agrees_on_cuffs (j z w) :
    boundaryCharts.ambientEmbedding.f (j, z, w) = (VertexCharge.piece P i).body.innerCollar
      ((P.seamBoundary i).chart (legs j) z, scaledDepth w)

def cablePresentation {P : SeamDecomposition r} {i} (T : VertexCharge.SeamModel P i)
    (h : VertexCharge.cable i = true) (legs : Fin 2 ≃ IncidentSlots i) :
    CablePresentation P legs := by
  have lenses := holes_exists (fun j => (T.freeBoundaries (legs j)).val)
    (fun _ _ k => legs.injective (T.freeBoundaries.injective (Subtype.ext k)))
    (fun j k => (by decide : true ≠ false) (h.symm.trans ((T.freeBoundaries (legs j)).prop k)))
  let e := lenses.choose
  let c : CableCover.BranchedCover (VertexCharge.piece P i).inside (VertexCharge.cable i) :=
    ⟨T.toVertexModel, h, e, lenses.choose_spec.1,
      Classical.choice (CableCover.coverChart_exists CableCover.boundaryLabels),
      Classical.choice (CableCover.baseChart_exists e)⟩
  have m := c.aligns (T.height ∘ legs)
  refine ⟨c.mappingTorus.cylinderGluing, m.boundaryAttachment, ?_⟩
  rintro j ⟨x, y⟩ w
  rw [m.ambientEmbedding_eq, c.boundaryEmbedding_rule, T.cuff,
    show c.holes j.castSucc = _ from lenses.choose_spec.2 j]
  rfl

theorem nonempty_cablePresentation {P : SeamDecomposition r} {i} (T : VertexCharge.SeamModel P i)
    (h : VertexCharge.cable i = true) (legs : Fin 2 ≃ IncidentSlots i) :
    Nonempty (CablePresentation P legs) :=
  ⟨cablePresentation T h legs⟩

end Decomposition.Seams

end

end OAI.Geometry.ExoticSphere
