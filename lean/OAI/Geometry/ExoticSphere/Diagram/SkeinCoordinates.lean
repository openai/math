import OAI.Geometry.ExoticSphere.Annulus.MixedEvaluation
import OAI.Geometry.ExoticSphere.Diagram.CrossingStencil

/-!
Compatible normal framings on the three local pictures realize the skein exchange.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

namespace SkeinCoordinates
open Skein.TangleCategory Skein

def rotatedPoint (p : Solid) : Skein.Euclidean 3 :=
  WithLp.toLp 2 ![(p.1.1-p.1.2)/2, (p.1.1+p.1.2)/2, p.2]

def diagonalChange : Solid ≃L[ℝ] Skein.Euclidean 3 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := rotatedPoint
    invFun := fun p => ((p 0 + p 1, p 1 - p 0), p 2)
    left_inv := by intro p; ext <;> simp [rotatedPoint] <;> ring
    right_inv := by intro p; ext i; fin_cases i <;> simp [rotatedPoint] <;> ring
    map_add' := by intros; ext i; fin_cases i <;> simp [rotatedPoint] <;> ring
    map_smul' := by intros; ext i; fin_cases i <;> simp [rotatedPoint] <;> ring
  }

abbrev productFrame : Module.Basis (Fin 3) ℝ Solid :=
  Manifold.Orientation.LeftFirst.frame Manifold.Orientation.pairBasis Manifold.Orientation.realBasis

abbrev mainBasis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

lemma productFrame_first : productFrame 0 = ((1, 0), 0) :=
  (Manifold.Orientation.LeftFirst.frame_left Manifold.Orientation.pairBasis
      Manifold.Orientation.realBasis 0).trans (by rw [Manifold.Orientation.pairBasis_fst])

lemma productFrame_second : productFrame 1 = ((0, 1), 0) :=
  (Manifold.Orientation.LeftFirst.frame_left Manifold.Orientation.pairBasis
      Manifold.Orientation.realBasis 1).trans (by rw [Manifold.Orientation.pairBasis_snd])

lemma productFrame_third : productFrame 2 = ((0, 0), 1) :=
  (Manifold.Orientation.LeftFirst.frame_right Manifold.Orientation.pairBasis Manifold.Orientation.realBasis 0).trans (by simp [Manifold.Orientation.realBasis]; rfl)

lemma diagonalChange_ori :
    (productFrame.map diagonalChange.toLinearEquiv).orientation = mainBasis.orientation := by
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, Module.Basis.map_apply,
    productFrame_first, productFrame_second, productFrame_third]

  have h p i : mainBasis.repr (diagonalChange.toLinearEquiv p) i = rotatedPoint p i := by
    change mainBasis.repr (rotatedPoint p) i = _
    simp [mainBasis]
  simp only [h]
  norm_num [rotatedPoint]

lemma xyz_axis :
    Manifold.Orientation.PreservesOrientation spaceOrientation
      (Manifold.Orientation.basisOrientation productFrame) id := by
  have e :
      planeOrientation = Manifold.Orientation.leftFirst Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation := by
    unfold Manifold.Orientation.leftFirst Manifold.Orientation.withSign planeOrientation
    rw [ite_eq_right (by decide)]
  have z : spaceOrientation = Manifold.Orientation.leftFirst planeOrientation Manifold.Orientation.realOrientation := by
    unfold Manifold.Orientation.leftFirst Manifold.Orientation.withSign spaceOrientation
    rw [ite_eq_left (by decide)]
  rw [z, e]
  exact ((Manifold.Orientation.positive_axis_prod Manifold.Orientation.realBasis
        Manifold.Orientation.realBasis).leftProd
    (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.realOrientation)).comp (Manifold.Orientation.positive_axis_prod Manifold.Orientation.pairBasis Manifold.Orientation.realBasis)

lemma positive :
    Manifold.Orientation.PreservesOrientation spaceOrientation
      (Manifold.Collars.euclidean 3).orientation diagonalChange :=
  xyz_axis.comp (Manifold.Orientation.positive_axis_linear diagonalChange diagonalChange_ori)

lemma d_vertical (p : Solid) :
    derivAt ambientSpace (TangleCategory.Euclidean 3) diagonalChange p Diagram.vertical =
      EuclideanSpace.single 2 (1 : ℝ) := by
  let j := diagonalChange.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Base ℝ)
  have e : (fun z => diagonalChange (p.1, z)) = fun z => diagonalChange (p.1, 0) + j z := by
    funext z
    change _ = diagonalChange _ + diagonalChange (0, z)
    rw [← map_add]
    simp
  have q : derivAt R (TangleCategory.Euclidean 3) (fun z => diagonalChange (p.1, z)) p.2 = j := by
    erw [e, d_self]
    exact (j.hasFDerivAt.const_add _).fderiv
  have s : SmoothAt ambientSpace (TangleCategory.Euclidean 3) diagonalChange (p.1, p.2) :=
    LocalDiffeoAt.smoothAt (positive.regular p)
  refine (s.d_slice (1 : ℝ)).symm.trans ?_
  erw [q]
  change rotatedPoint (0, 1) = _
  ext i; fin_cases i <;> simp [rotatedPoint]

lemma length (p : Solid) :
    ‖diagonalChange p‖ ^ 2 = (p.1.1 ^ 2 + p.1.2 ^ 2)/2 + p.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  change ((p.1.1-p.1.2)/2)^2 + ((p.1.1+p.1.2)/2)^2 + p.2^2 = _
  ring

variable {M : Manifold.Collars.CollaredPiece 2} {a : Fin 3 → AnnularWords.Picture M}
  (e : AnnularWords.SkeinTriple a)

lemma nonneg (x) : 0 ≤ e.bump x := by
  rcases le_total 1 x with l|l
  · exact (e.compact x l).ge
  · exact (e.compact 1 le_rfl).ge.trans (e.antitone l)

def radial : Manifold.Collars.IncreasingDiffeo := by
  have s : ContDiff ℝ ∞ (fun x => x - 2 * e.bump x) :=
    contDiff_id.sub (contDiff_const.mul e.smooth)
  refine ⟨_, s, fun x => ?_, s.continuous.surjective ?_ ?_⟩
  · erw [((hasDerivAt_id' x).sub (((e.smooth.differentiable
      (by decide) x).hasDerivAt).const_mul 2)).deriv]
    linarith [e.antitone.deriv_nonpos (x := x)]
  · apply tendsto_id.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x k
    simp [e.compact x k]
  · exact tendsto_atBot_mono (fun x => sub_le_self _ (by linarith [nonneg e x])) tendsto_id

def radicand (x : ℝ) := 2 * (radial e).symm (x^2) - x^2

def roundingFunction (x : ℝ) := √(radicand e x)

lemma solid (x) : 0 < radicand e x := by
  have h := (radial e).right (x^2)
  change (radial e).symm (x^2) - 2 * e.bump _ = _ at h
  have q : 0 < (radial e).symm (x^2) := by
    rw [← (radial e).strict.lt_iff_lt, (radial e).right]
    change (0 : ℝ) - 2 * e.bump 0 < _
    linarith [e.bump_pos, sq_nonneg x]

  unfold radicand
  linarith [nonneg e ((radial e).symm (x^2))]

lemma curled (x y) :
    (y^2 - x^2) / 4 = e.bump ((x^2+y^2)/2) ↔ |y| = roundingFunction e x := by
  calc
    _ ↔ radial e ((x^2+y^2)/2) = x^2 := by
      change _ ↔ (x^2+y^2)/2 - 2 * e.bump _ = x^2
      constructor <;> intro h <;> linarith
    _ ↔ (x^2+y^2)/2 = (radial e).symm (x^2) := by
      exact (((radial e).inj.eq_iff).symm.trans
        (by rw [(radial e).right])).symm
    _ ↔ y^2 = radicand e x := by
      unfold radicand; constructor <;> intro h <;> linarith
    _ ↔ _ := by rw [roundingFunction,← Real.sqrt_sq_eq_abs, Real.sqrt_inj
      (sq_nonneg _) (solid e x).le]

lemma roundingFunction_smoothedAbs : SmoothedAbs 2 (roundingFunction e) := by
  refine ⟨?_, by simp [roundingFunction, radicand], fun x => Real.sqrt_pos.mpr (solid e x), ?_, ?_⟩
  · have s : ContDiff ℝ ∞ (radicand e) :=
      (contDiff_const.mul ((radial e).symm.smooth.comp (contDiff_id.pow _))).sub
        (contDiff_id.pow _)
    exact fun x => (smoothAt_self_iff ..).mpr (Eventually.of_forall
      fun y => (Real.contDiffAt_sqrt (solid e y).ne').comp y s.contDiffAt)

  · intro x k
    symm
    rw [← curled, e.compact _ (by nlinarith [sq_abs x])]
    ring
  · intro x k
    let y := roundingFunction e x
    have z : |y| = y := abs_of_nonneg (Real.sqrt_nonneg _)
    have h := (curled e x y).mpr z
    change y < 2
    by_contra! n
    rw [e.compact _ (by nlinarith)] at h
    nlinarith [sq_abs x, abs_nonneg x]

def signedBump (b : Bool) (x : ℝ) := if b then e.bump (x^2) else 0

lemma motionIn_mem (b x) : 0 ≤ signedBump e b x ∧ signedBump e b x ≤ e.bump 0 := by
  cases b
  · exact ⟨le_rfl, e.bump_pos.le⟩
  · exact ⟨nonneg e _, e.antitone (sq_nonneg _)⟩

lemma tint_out (p : Base) (m : p ∉ window 2) (z : ℝ) :
    LiftedDiagonals (signedBump e) p z ↔ |p.1| = |p.2| ∧ z = 0 := by
  have h (n : |p.1| = |p.2|) : signedBump e true p.1 = 0 := by
    have k : 2 ≤ |p.1| := le_of_not_gt (fun l => m (mem_window.mpr ⟨l,n ▸ l⟩))
    exact e.compact _ (by nlinarith [sq_abs p.1])
  constructor
  · rintro (⟨y,rfl⟩|⟨y,rfl⟩)
    · have n : |p.1| = |p.2| := by rw [y,abs_neg]
      exact ⟨n, h n⟩
    · exact ⟨by rw [y], rfl⟩

  · rintro ⟨n, rfl⟩
    rcases abs_eq_abs.mp n.symm with y|y
    · exact Or.inr ⟨y, rfl⟩
    · exact Or.inl ⟨y, (h n).symm⟩

def chartData : CrossingStencil.ChartData 2 (roundingFunction e) sides (signedBump e) where
  size := by norm_num
  rd := roundingFunction_smoothedAbs e
  sh := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (_|_) t _
      · exact smoothAt_const _
      · exact (smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ =>
          (e.smooth.comp (contDiff_id.pow _)).contDiffAt)
    · intro b t _
      obtain ⟨l, r⟩ := motionIn_mem e b t
      exact ⟨lt_of_lt_of_le (by show (-1 : ℝ) < 0; norm_num) l, r.trans_lt e.bump_lt_one⟩
    · simpa [signedBump] using e.bump_pos
  g := fun _ => 0
  smooth := fun _ _ => smoothAt_const _
  maps := fun _ _ => show (0:ℝ) ∈ Ioo (-1) 1 by norm_num
  framing_outside_window := tint_out e

lemma image (i) (p : Base) (z : ℝ) :
    AnnularWords.localCrossing e.bump i (diagonalChange (p, z)) ↔
    if i = 1 then LiftedDiagonals (signedBump e) p z
    else planarStencil (roundingFunction e) true i p ∧ z = 0 := by
  have a : (diagonalChange (p, z)) 0 = (p.1-p.2)/2 := rfl
  have b : (diagonalChange (p, z)) 1 = (p.1+p.2)/2 := rfl
  have c : (diagonalChange (p, z)) 2 = z := rfl

  simp only [AnnularWords.localCrossing, a, b, c, show ((p.1-p.2)/2)^2+((p.1+p.2)/2)^2 =
    (p.1^2+p.2^2)/2 by ring]
  fin_cases i <;> simp [planarStencil, smoothingIndex, LiftedDiagonals, signedBump]

  · intro _
    rw [← curled]
    constructor <;> intro <;> linarith
  · rw [or_comm,show p.1+p.2 = 0 ↔ p.2 = -p.1 by constructor <;> intro <;> linarith,
      show p.1-p.2 = 0 ↔ p.2 = p.1 by constructor <;> intro <;> linarith]
    by_cases h : p.2 = -p.1
    · rw [show (p.1^2+p.2^2)/2 = p.1^2 by rw [h]; ring]
    · simp [h]
  · intro _
    rw [← curled, add_comm (p.2^2)]
    constructor <;> intro <;> linarith

lemma support_iff_trace (i) {p : Solid} (m : p ∈ (chartData e).crossingArcs.prism.block) :
    AnnularWords.localCrossing e.bump i (diagonalChange p) ↔ p ∈
      (chartData e).crossingArcs.trace i := by
  rcases p with ⟨q, z⟩
  rw [image]
  split
  next h => rw [h, (chartData e).pin m.1]
  next h =>
    have low (z : ℝ) (u : (q, z) ∈ (chartData e).crossingArcs.trace i) : z = 0 := by
      obtain ⟨b, t, _, rfl⟩ := ((chartData e).mem m.1).mp u
      rw [CrossingStencil.ChartData.height, ite_eq_right h]; rfl
    rw [← (chartData e).render i m.1]
    exact ⟨fun ⟨⟨t, w⟩, r⟩ => (show t = z from (low t w).trans r.symm) ▸ w,
      fun w => ⟨⟨_, w⟩, low _ w⟩⟩

def core : Set Solid := square 2 ×ˢ Icc 0 (e.bump 0)

lemma core_compact : IsCompact (core e) := (square_compact _).prod isCompact_Icc

lemma core_sub : core e ⊆ (chartData e).crossingArcs.prism.center :=
  fun _ m => ⟨square_lt (by show (2 : ℝ) < 2*2; norm_num) m.1,
    lt_of_lt_of_le (by show (-1:ℝ)<0; norm_num) m.2.1,m.2.2.trans_lt e.bump_lt_one⟩

lemma support_iff_z {p : Base} {z i} (m : AnnularWords.localCrossing e.bump i
      (diagonalChange (p, z))) :
    z ∈ Icc 0 (e.bump 0) := by
  rw [image] at m
  split at m
  · rcases m with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact motionIn_mem ..
  · rw [m.2]; exact ⟨le_rfl, e.bump_pos.le⟩

lemma exterior (i) {p} (n : p ∉ core e) :
    AnnularWords.localCrossing e.bump i (diagonalChange p) ↔ AnnularWords.localCrossing e.bump 1
      (diagonalChange p) := by
  rcases p with ⟨q, z⟩
  by_cases m : q ∈ window 2
  · exact iff_of_false
      (fun k => n ⟨window_sub _ m, support_iff_z e k⟩)
      (fun k => n ⟨window_sub _ m, support_iff_z e k⟩)
  rw [image, image, ite_eq_left rfl]
  split
  · rfl
  · rw [(roundingFunction_smoothedAbs e).off_style m i, tint_out e q m]

lemma block_short {p} (m : p ∈ (chartData e).crossingArcs.prism.block) :
    ‖diagonalChange p‖ ≤ 9/2 := by
  change ((-(2*2) ≤ p.1.1 ∧ p.1.1 ≤ 2*2) ∧
    (-(2*2) ≤ p.1.2 ∧ p.1.2 ≤ 2*2)) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1) at m
  rcases m with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩
  nlinarith [length p]

end SkeinCoordinates
end Diagram

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.EnhancedSewing Skein.TangleCategory Skein Annulus.MixedDiagrams

namespace SkeinCoordinates

variable {M : Manifold.Collars.CollaredPiece 2} {a : Fin 3 → AnnularWords.Picture M}
  (e : AnnularWords.SkeinTriple a)
variable (g : FramedDiagrams)

abbrev openNeighborhood := e.chart.f '' {p : Skein.Euclidean 3 | ‖p‖ < 5}

abbrev inside := e.chart.f '' {p : Skein.Euclidean 3 | ‖p‖ < 3}

abbrev closedNeighborhood := e.chart.f '' {p : Skein.Euclidean 3 | ‖p‖ ≤ 9/2}

abbrev lift := e.chart.f ∘ diagonalChange

lemma chart_here (p) :
    LocalDiffeoAt (TangleCategory.Euclidean 3) M.inside.toOpenManifold e.chart.f p :=
  e.chart.preservesOrientation.regular p

lemma openNeighborhood_open : IsOpen (openNeighborhood e) :=
  LocalDiffeoAt.isOpen_image _ (isOpen_lt (continuous_norm (E := Skein.Euclidean 3))
      continuous_const)
    (fun _ _ => chart_here e _)

lemma closedNeighborhood_closed : IsClosed (closedNeighborhood e) := by
  have k : IsCompact {p : Skein.Euclidean 3 | ‖p‖ ≤ 9/2} :=
    by simpa [Metric.closedBall] using isCompact_closedBall (0:Skein.Euclidean 3) (9/2)
  exact (k.image_of_continuousOn
      (fun _ _ => (chart_here e _).continuous.continuousWithinAt)).isClosed

lemma sub_openNeighborhood : closedNeighborhood e ⊆ openNeighborhood e :=
  image_mono (fun (x : Skein.Euclidean 3) (m : ‖x‖ ≤ 9/2) => lt_of_le_of_lt m (by show (9 : ℝ)/2 < 5; norm_num))

lemma sub_closedNeighborhood : inside e ⊆ closedNeighborhood e :=
  image_mono (fun (x : Skein.Euclidean 3) (m : ‖x‖ < 3) => le_trans (le_of_lt m) (by show (3 : ℝ) ≤ 9/2; norm_num))

lemma orientation_preserving :
    Manifold.Orientation.PreservesOrientation spaceOrientation M.inside.orientation (lift e) :=
  positive.comp e.chart.preservesOrientation

lemma in_block {p} (m : p ∈ (chartData e).crossingArcs.prism.block) :
    lift e p ∈ closedNeighborhood e :=
  ⟨_, block_short e m, rfl⟩

lemma trace (i) {p} (m : p ∈ (chartData e).crossingArcs.prism.block) :
    lift e p ∈ TangleCategory.support (a i).w ↔ p ∈ (chartData e).crossingArcs.trace i :=
  (e.support_in_chart i (diagonalChange p) ((block_short e m).trans_lt (by norm_num))).trans
    (support_iff_trace e i m)

include g in
lemma test (a : AnnularWords.Picture M) (x) :
    x ∈ TangleCategory.support a.w ↔ ∃ v, 0 < AnnularWords.mark a x v :=
  test_supp ((g.regular_pic a).frameRegularity _)

include g in
lemma compare (i) {x} (m : x ∉ inside e) :
    x ∈ TangleCategory.support (a i).w ↔ x ∈ TangleCategory.support (a 0).w := by
  rw [test g, test g, e.agree_outside i x m]

include g in
lemma away (i) {x} (m : x ∉ lift e '' core e) :
    x ∈ TangleCategory.support (a i).w ↔ x ∈ TangleCategory.support (a 1).w := by
  by_cases n : x ∈ inside e

  · obtain ⟨p, k, rfl⟩ := n
    obtain ⟨z, rfl⟩ := diagonalChange.surjective p
    have l : ‖diagonalChange z‖ < 5 := (show ‖diagonalChange z‖ < 3 from k).trans (by norm_num)
    rw [e.support_in_chart i _ l, e.support_in_chart 1 _ l]
    exact exterior e i (fun n => m ⟨z, n, rfl⟩)
  exact (compare e g i n).trans (compare e g 1 n).symm

def axis : Skein.Euclidean 3 := EuclideanSpace.single 2 1

def pushedFrame : M.inside.X → ModelSpace M.inside.toOpenManifold :=
  through univ e.chart.f (fun p => derivAt (TangleCategory.Euclidean 3) M.inside.toOpenManifold
      e.chart.f p axis)

lemma pushedFrame_chart (p) : pushedFrame e (e.chart.f p) =
    derivAt (TangleCategory.Euclidean 3) M.inside.toOpenManifold e.chart.f p axis :=
  through_eq e.chart.inj.injOn _ (mem_univ _)

lemma pushedFrame_lift (p) :
    pushedFrame e (lift e p) = derivAt ambientSpace M.inside.toOpenManifold
      (lift e) p vertical := by
  rw [lift, Function.comp_apply, pushedFrame_chart,
    (chart_here e _).smoothAt.d_comp (LocalDiffeoAt.smoothAt (positive.regular _))]
  erw [ContinuousLinearMap.comp_apply, d_vertical]
  rfl

lemma pushedFrame_pos {x} (m : x ∈ openNeighborhood e) (i) (w : x ∈ TangleCategory.support (a i).w) :
    0 < AnnularWords.mark (a i) x (pushedFrame e x) := by
  obtain ⟨p, r, rfl⟩ := m
  rw [pushedFrame_chart]
  exact e.normal i p r ((e.support_in_chart i p r).mp w)

lemma pushedFrame_along {x} (m : x ∈ openNeighborhood e) {s} (k : x ∈ s) :
    VelocityAlong M.inside.toOpenManifold M.inside.toOpenManifold id (pushedFrame e) s x := by
  obtain ⟨p, _, rfl⟩ := m
  have c := chart_here e p
  refine along_desc (s := univ) c.immersionAt
    (by rw [nhdsWithin_univ, c.map]; exact nhdsWithin_le_nhds) k ?_
  have u :
      VelocityAlong (TangleCategory.Euclidean 3) (TangleCategory.Euclidean 3) id
        (fun _ => axis) univ p :=
    velocityAlong_vec smoothAt_id.smoothGermWithin (smoothAt_const _).smoothGermWithin
  exact (u.post (mem_univ _) c.smoothAt).congr EventuallyEq.rfl
    (Eventually.of_forall (fun q => (pushedFrame_chart e q).symm))

include g in
lemma field :
    ∃ v : M.inside.X → ModelSpace M.inside.toOpenManifold, EqOn v (pushedFrame e)
      (closedNeighborhood e) ∧
      ∀ i, ∀ x ∈ TangleCategory.support (a i).w,
        VelocityAlong M.inside.toOpenManifold M.inside.toOpenManifold id v (TangleCategory.support (a i).w) x ∧
        0 < AnnularWords.mark (a i) x (v x) := by
  obtain ⟨j, f⟩ := g.draw M.inside (g.regular_pic (a 0))
  obtain ⟨b, s, m, z, u⟩ := bump M.inside.toOpenManifold (closedNeighborhood_closed e)
    (openNeighborhood_open e).isClosed_compl
    (disjoint_left.mpr fun _ n k => k (sub_openNeighborhood e n))

  let v := fun x => b x • j.v x + (1-b x) • pushedFrame e x
  have zero : v =ᶠ[𝓝ˢ (closedNeighborhood e)] pushedFrame e :=
    z.mono (fun x h => by simp [v, show b x = 0 from h])
  refine ⟨v, fun x h => (zero.filter_mono (nhds_le_nhdsSet h)).eq_of_nhds, ?_⟩
  intro i x w
  by_cases n : x ∈ closedNeighborhood e
  · have eq := zero.filter_mono (nhds_le_nhdsSet n)
    rw [eq.eq_of_nhds]
    have l := sub_openNeighborhood e n
    exact ⟨(pushedFrame_along e l w).congr EventuallyEq.rfl
      (eq.symm.filter_mono nhdsWithin_le_nhds), pushedFrame_pos e l i w⟩
  have outer : x ∉ inside e := fun k => n (sub_closedNeighborhood e k)
  have xj : x ∈ j.s := f.supp ▸ (compare e g i outer).mp w
  have d : 0 < AnnularWords.mark (a i) x (j.v x) := by
    rw [e.agree_outside i _ outer]; exact f.good x xj
  have h : j.s ∈ 𝓝[TangleCategory.support (a i).w] x := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [(closedNeighborhood_closed e).isOpen_compl.mem_nhds n] with y n
    exact fun k => f.supp ▸
      (compare e g i (fun m => n (sub_closedNeighborhood e m))).mp k
  have p := (j.transverseField.along _ xj).mono h

  by_cases r : x ∈ openNeighborhood e
  · refine ⟨(p.smul (s x).smoothGermWithin w).add ((pushedFrame_along e r w).smul
      ((smoothAt_const (B := R) (1 : ℝ)).sub (s x)).smoothGermWithin w) w, ?_⟩
    rw [AnnularWords.mark]
    unfold v
    rw [map_add, map_smul, map_smul]
    change 0 < b x * AnnularWords.mark (a i) x (j.v x) + (1-b x) * AnnularWords.mark (a i) x
      (pushedFrame e x)
    obtain ⟨l, k⟩ := m x
    have t := pushedFrame_pos e r i w
    rcases l.eq_or_lt with q|q
    · rw [← q]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos q d) (mul_nonneg (sub_nonneg.mpr k) t.le)
  · have eq : v =ᶠ[𝓝 x] j.v :=
      (u.filter_mono (nhds_le_nhdsSet r)).mono (fun y l => by simp [v, show b y = 1 from l])
    rw [eq.eq_of_nhds]
    exact ⟨p.congr EventuallyEq.rfl (eq.symm.filter_mono nhdsWithin_le_nhds), d⟩

include e g in
theorem cut :
    ∃ t : Fin 3 → Ribbon M.inside.toOpenManifold, Cut M.inside.orientation t ∧
      ∀ i, (t i).s = TangleCategory.support (a i).w ∧
        ∀ x ∈ (t i).s, 0 < AnnularWords.mark (a i) x ((t i).v x) := by
  obtain ⟨v, w, h⟩ := field e g

  have loops i : ClosedCurve M.inside.toOpenManifold (TangleCategory.support (a i).w) := by
    obtain ⟨j, f⟩ := g.draw _ (g.regular_pic (a i))
    rw [f.supp]
    exact j.closedCurve
  have b i : TransverseField M.inside.toOpenManifold (TangleCategory.support (a i).w) v := by
    refine ⟨(loops i).curveSet, fun x m => (h i x m).1, fun x m k => ?_⟩
    have l := kill_tangent ((g.regular_pic (a i)).frameRegularity x) m k
    have p := (h i x m).2
    rw [AnnularWords.mark, l] at p
    exact lt_irrefl (0 : ℝ) p
  let t i := Ribbon.ofTransverseField _ _ (b i) (loops i).interiorPoint
  have vt (i x) (m : x ∈ TangleCategory.support (a i).w) : (t i).v x = v x := Ribbon.ofTransverseField_v m
  refine ⟨t, ?_, fun i => ⟨rfl, fun x m => vt i x m ▸ (h i x m).2⟩⟩
  refine ⟨(chartData e).crossingArcs, lift e, (chartData e).proper,
      fun p _ => (orientation_preserving e).pointwise p,
    (e.chart.inj.comp diagonalChange.injective).injOn, fun i _ => trace e i, ?_, ?_⟩
  · intro i p m
    have n := (chartData e).proper.within i m
    exact ⟨1,zero_lt_one,by rw [vt i _ ((trace e i n).mpr m),
      w (in_block e n), pushedFrame_lift, one_smul]⟩

  · intro i
    have c := (core_compact e).image_of_continuousOn
      (fun p _ => (LocalDiffeoAt.continuous ((orientation_preserving e).regular p)).continuousWithinAt)
    filter_upwards [c.isClosed.isOpen_compl.mem_nhdsSet.mpr
      (compl_subset_compl.mpr (image_mono (core_sub e)))] with x m
    have k := away e g i m
    exact ⟨k, fun n => (vt i x (k.mpr n)).trans (vt 1 x n).symm⟩

end SkeinCoordinates
end Diagram

theorem Annulus.MixedDiagrams.FramedDiagrams.shows (g : Annulus.MixedDiagrams.FramedDiagrams) :
    ExchangeRealizable :=
  fun e => Diagram.SkeinCoordinates.cut e g

end

end OAI.Geometry.ExoticSphere
