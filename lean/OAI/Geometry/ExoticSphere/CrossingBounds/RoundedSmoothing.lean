import OAI.Geometry.ExoticSphere.CrossingBounds.ExteriorStrands
import OAI.Geometry.ExoticSphere.CrossingBounds.SeamFilling

/-!
Rounding the first smoothing makes height monotone along its strands and gives a braid
representative.
-/

namespace OAI.Geometry.ExoticSphere

/-! Shearing into a strict braid. It suffices to have a small perturbing height function (in
surface variables) transverse at every support point. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Skein.Cylinder

namespace Shear
variable {Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode} {e : Cylinder.Boundary h Y}

/-- Height s + t f(y) is regular along the wire. -/
def Across (a : DecoratedTangle e.signature) (f : Y.X → ℝ) (t : ℝ) : Prop :=
  ∀ z ∈ TangleCategory.support a.field.frame, ∃ v : ModelSpace Y.toOpenManifold × ℝ, a.field.frame z v = 0 ∧
    v.2 + t * (show ℝ from derivAt Y.toOpenManifold R f z.1 v.1) ≠ 0

private lemma rib_tangentMap (z : (cylinder Y).X) (v : ModelSpace (cylinder Y)) :
    TangentMap (cylinder Y) (infiniteCylinder Y) bandIncl z v v :=
  let i := TangentMap.self (A := cylinder Y) z v
  i.fst.pair i.snd.scalar

private lemma rib_frame (a : ExtendedDecoration e) (z) :
    a.act.field.frame z = a.field.frame (bandIncl z) := by
  ext v : 1
  exact congrArg _ (rib_tangentMap z v).speed

variable {f : Y.X → ℝ} {t : ℝ}

private lemma spine_across {a : ExtendedDecoration e} (w : Across a.act f t) (z)
    (hz : z ∈ TangleCategory.support a.field.frame) :
    ∃ v : ModelSpace Y.toOpenManifold × ℝ, a.field.frame z v = 0 ∧
      v.2 + t * (show ℝ from derivAt Y.toOpenManifold R f z.1 v.1) ≠ 0 := by
  have tail (p : Field Y.toOpenManifold) (g : a.field z = gaugePull (infiniteCylinder Y) Prod.fst 1
        p z) :
      a.field.frame z (0, (1 : ℝ)) = 0 := by
    rw [Field.frame, g]
    change (p z.1).frame (derivAt (infiniteCylinder Y) Y.toOpenManifold Prod.fst z (0, (1 : ℝ))) = 0
    erw [d_fst]
    exact map_zero _
  rcases le_or_gt z.2 (-1) with h|l
  · exact ⟨(0, (1 : ℝ)), tail _ (a.west _ h), by simp⟩
  rcases le_or_gt 1 z.2 with h|r
  · exact ⟨(0, (1 : ℝ)), tail _ (a.east _ h), by simp⟩
  let u : (cylinder Y).X := (z.1, ⟨_, l, r⟩)
  have p := rib_frame a u
  obtain ⟨v, hv, k⟩ := w u (p.trans_ne hz)
  rw [p] at hv
  exact ⟨v, hv, k⟩

private lemma slice {a : ExtendedDecoration e}
    (w : ∀ z ∈ TangleCategory.support a.field.frame, ∃ v : ModelSpace Y.toOpenManifold × ℝ, a.field.frame z v = 0 ∧
        v.2 ≠ 0) :
    a.Transverse := by
  intro r y hy p
  obtain ⟨v, hv, nv⟩ := w _ hy
  obtain ⟨(u : ModelSpace Y.toOpenManifold × ℝ), hu⟩ :=
    (a.phaseCondition _).regularFrame.surjective hy p
  let q : ModelSpace Y.toOpenManifold × ℝ := u - (u.2 / v.2) • v
  refine ⟨q.1, ?_⟩
  have q2 : q.2 = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ nv).symm
  have qq : TangentMap Y.toOpenManifold (infiniteCylinder Y) (fun x => (x, r)) y q.1 q :=
    ((TangentMap.self _ _).pair (TangentMap.rc r)).eq (Prod.ext rfl q2.symm)
  change a.field.frame (y, r) (derivAt Y.toOpenManifold (infiniteCylinder Y)
      (fun x => (x, r)) y q.1) = p
  rw [qq.speed]
  dsimp only [q]
  rw [map_sub, map_smul, hv, smul_zero, sub_zero]
  exact hu

private def slide (f : Y.X → ℝ) (t : ℝ) (z : (infiniteCylinder Y).X) : (infiniteCylinder Y).X :=
  (z.1, z.2 - t * f z.1)

private def push (a : ExtendedDecoration e) (f : Y.X → ℝ) (t : ℝ) :=
  gaugePull (infiniteCylinder Y) (slide f t) 1 a.field

variable (s : ∀ y, SmoothAt Y.toOpenManifold R f y)
include s

private lemma lift (t : ℝ) (z) (v : ModelSpace Y.toOpenManifold × ℝ) :
    TangentMap (infiniteCylinder Y) (infiniteCylinder Y) (slide f t) z (v.1, v.2 + t *
        (show ℝ from derivAt Y.toOpenManifold R f z.1 v.1)) v :=
  let i :=
    TangentMap.self (A := infiniteCylinder Y) z (v.1, v.2 + t *
        (show ℝ from derivAt Y.toOpenManifold R f z.1 v.1))
  (i.fst.pair (i.snd.sub ((i.fst.outgoingResolution (TangentMap.of (s z.1))).scale t))).eq
    (Prod.ext rfl (add_sub_cancel_right ..))

private lemma pushed {a b : ExtendedDecoration e} (w : Across a.act f t)
    (e : b.field = push a f t) : b.Transverse := by
  apply slice
  intro z
  rw [e]
  intro hz
  have gz : slide f t z ∈ TangleCategory.support a.field.frame := by
    intro g
    apply hz
    change (a.field.frame (slide f t z)).comp _ = 0
    rw [g]; rfl
  obtain ⟨v, hv, n⟩ := spine_across w _ gz
  exact ⟨(v.1, v.2 + t * (show ℝ from derivAt Y.toOpenManifold R f z.1 v.1)),
    (congrArg (a.field.frame (slide f t z)) (lift s t z v).speed).trans hv, n⟩

private lemma family (a : ExtendedDecoration e) (k : ℝ → ℝ) (g : ContDiff ℝ ∞ k)
    {c b : ℝ} (b0 : 0 < b) (b1 : b < 1) (stop : ConstantEnds e a.field c)
    (small : ∀ t y, |k t * f y| < b-c) :
    ∃ l : ℝ → ExtendedDecoration e, ExtendedDecorationFamily R univ l ∧ ∀ t, (l t).field =
      push a f (k t) := by
  have glow : CompatibleFamily h R (infiniteCylinder Y) univ (fun _ => e.src.phases ∘ Prod.fst)
      (fun t => push a f (k t)) := by
    let r (x : ℝ × (infiniteCylinder Y).X) := slide f (k x.1) x.2
    intro z hz
    have i := smoothAt_id (A := R.prod (infiniteCylinder Y)) (x := z)
    have kr := i.fst.post k g R.atlas.dim
    have fr : SmoothAt (R.prod (infiniteCylinder Y)) R (fun x => f x.2.1) z :=
      (s _).comp i.snd.fst
    have sr : SmoothAt (R.prod (infiniteCylinder Y)) (infiniteCylinder Y) r z :=
      i.snd.fst.pair (i.snd.snd.sub (kr.mul fr))
    have az := (ExtendedDecorationFamily.const a).phaseCondition (P := R) («over» r z) hz
    exact az.pull (G := 1) (area hz) sr.smoothGermWithin self_mem_nhdsWithin .refl
      (fun h => (az.regularFrame.surjective hz h).comp fun v => ⟨_, (lift s (k z.1) z.2 v).speed⟩)
  have stops (t) : ConstantEnds e (push a f (k t)) b := by
    constructor
    · intro z hz
      have hz' : (slide f (k t) z).2 ≤ -c := by
        dsimp [slide]; linarith [(abs_lt.mp (small t z.1)).1]
      exact (gaugePull_mono (stop.west _ hz')).trans (pullField_comp (lift s _ z 0).smooth
          smoothAt_fst _)
    intro z hz
    have hz' : c ≤ (slide f (k t) z).2 := by
      dsimp [slide]; linarith [(abs_lt.mp (small t z.1)).2]
    exact (gaugePull_mono (stop.east _ hz')).trans (pullField_comp (lift s _ z 0).smooth
        smoothAt_fst _)
  exact ⟨fun t =>
      ⟨_, fun z => (glow (t, z) trivial).fiberwise trivial (.of_forall fun _ => trivial),
        a.small.mono (fun _ h _ => pullField_blank (h _)), _, b0, b1, stops t⟩,
    ⟨(ExtendedDecorationFamily.const a).boundary, glow, a.small.mono (fun _ h _ _ _ => pullField_blank (h _)),
      _, b0, b1, fun t _ => stops t⟩, fun _ => rfl⟩

theorem exists_braid_path [CompactSpace Y.X] {a : DecoratedTangle e.signature}
    (w : ∀ᶠ t in 𝓝[>] (0 : ℝ), Across a f t) :
    ∃ x : Topology.Prism.interval → DecoratedTangle e.signature, DecoratedTanglePlot x ∧ x 0 = a ∧
      (x 1).flat.Transverse := by
  obtain ⟨c, c0, c1, stop⟩ := a.flat.constantEnds
  obtain ⟨b, cb, b1⟩ := exists_between c1
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun y => (s y).continuous
  obtain ⟨L, hL⟩ := (isCompact_range cf.abs).bddAbove
  have l : ∀ᶠ t : ℝ in 𝓝[>] 0, t * L < b-c :=
    (continuous_id.mul continuous_const).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using sub_pos.mpr cb : (0 : ℝ) * L < b-c))
  obtain ⟨t, ⟨wt, lt⟩, tp⟩ := ((w.and l).and self_mem_nhdsWithin).exists
  change 0 < t at tp
  obtain ⟨x, g, r⟩ := family s a.flat (fun u => t * Real.smoothTransition u)
    (contDiff_const.mul Real.smoothTransition.contDiff) (c0.trans cb) b1 stop (by
      intro u y
      rw [abs_mul, abs_of_nonneg (mul_nonneg tp.le (Real.smoothTransition.nonneg u))]
      exact (mul_le_mul (mul_le_of_le_one_right tp.le (Real.smoothTransition.le_one u))
        (hL (mem_range_self y)) (abs_nonneg _) tp.le).trans_lt lt)
  have z : x 0 = a.flat := by
    apply ExtendedDecoration.ext
    rw [r, Real.smoothTransition.zero_iff_nonpos.mpr le_rfl, mul_zero, push]
    have h : slide f 0 = id := funext fun _ => Prod.ext rfl (by simp [slide])
    rw [h, gaugePull_id]
  have p : SmoothChangeOn (vec ℝ) R Topology.Prism.interval.s univ id :=
    ⟨mapsTo_univ .., fun _ _ =>
      ((smoothAt_self_iff ..).mpr (.of_forall fun _ => contDiffAt_id)).smoothGermWithin⟩
  refine ⟨_, (g.act.reparam p).family.plot,
    (congrArg ExtendedDecoration.act z).trans a.flat_decoratedTangle, ?_⟩
  change (x 1).act.flat.Transverse
  rw [ExtendedDecoration.act_extendedDecoration]
  apply pushed s (a := a.flat) (t := t)
  · rwa [a.flat_decoratedTangle]
  rw [r, Real.smoothTransition.one_of_one_le le_rfl, mul_one]

end Shear
end CrossingBounds

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

variable {m : ℕ} [EvenSize m] (i : Fin m)

private def mid := axialPosition i + length m / 2

private def innerRadius (m : ℕ) := length m / 2 - roundingWidth / 4

private def outerRadius (m : ℕ) := length m / 2 - roundingWidth / 8

omit [EvenSize m] in
private lemma innerRadius_lt_outerRadius : innerRadius m < outerRadius m := by
  unfold innerRadius outerRadius; linarith [roundingWidth_pos]

private lemma offset_lt_innerRadius {y : Circle} (h : roundingWidth / 2 ≤ |offset m (axialPosition i) y|) :
    |offset m (mid i) y| < innerRadius m := by
  let u := offset m (mid i) y
  have b : |u| ≤ length m / 2 := offset_bound ..
  have w : angle m (mid i + u) = y := angle_offset ..
  by_contra! k
  change innerRadius m ≤ |u| at k
  have no (x : ℝ) (bx : |x| < roundingWidth / 2) (e : angle m (axialPosition i + x) = y) : False := by
    rw [← e, offset_exact m _ (bx.trans (by linarith [roundingWidth_small, floor_length m]))] at h
    exact bx.not_ge h
  dsimp [innerRadius] at k
  rcases abs_cases u with p|p
  · apply no (u - length m / 2) (abs_lt.mpr (by constructor <;> linarith [roundingWidth_pos]))
    refine ((angle_eq m).mpr ⟨-1, ?_⟩).trans w
    push_cast; dsimp [mid]; ring
  apply no (length m / 2 + u) (abs_lt.mpr (by constructor <;> linarith [roundingWidth_pos]))
  rw [← add_assoc]; exact w

def periodicSlope : SmoothGraph :=
  periodicGraph m (mid i) (fun x => cutoff (innerRadius m) (outerRadius m) x * -x)
    ((cutoff_smooth ..).mul contDiff_id.neg)
    (show outerRadius m < length m / 2 by unfold outerRadius; linarith [roundingWidth_pos])
    (b := 0) (fun x h => by
      rw [cutoff_zero (by dsimp [innerRadius]; linarith [roundingWidth_small,floor_length m]) innerRadius_lt_outerRadius h.le,zero_mul])

def tilt (y : Circle) (d : ℝ) : ℝ :=
  (periodicSlope i).differential y ((scaledTangent m y).symm d)

lemma tilt_zero (y) : tilt i y 0 = 0 := by simp [tilt, SmoothGraph.differential]

lemma tilt_away {y} (h : roundingWidth / 2 ≤ |offset m (axialPosition i) y|) (d) :
    tilt i y d = -d := by
  have s := offset_lt_innerRadius i h
  let x := offset m (mid i) y
  rw [tilt, ← angle_offset m (mid i) y]
  apply SmoothGraph.differential_angle _ _ (TangentMap.self (A := R) x d).neg
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds s)] with u hu
  change cutoff _ _ _ * -offset m (mid i) (angle m (mid i + u)) = -u
  rw [offset_exact m _ (hu.trans (by dsimp [innerRadius]; linarith [roundingWidth_pos])),
    cutoff_one innerRadius_lt_outerRadius hu.le, one_mul]

lemma tilt_small :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y d, |d| ≤ 1 → t * tilt i y d < 1/400 := by
  let f := fun x : ℝ => periodicSlope i (angle m x)
  have g x : SmoothAt R R f x := ((periodicSlope i).smooth _).comp (here_angle m x).smoothAt
  have cf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr
    fun x => ((smoothAt_self_iff ..).mp (g x)).self_of_nhds
  obtain ⟨B, b⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := length m) |>.image
    (cf.continuous_deriv (by simp)).abs).bddAbove
  have l : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * B < 1/400 :=
    (continuous_id.mul continuous_const).continuousWithinAt.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) * B < 1/400))
  filter_upwards [self_mem_nhdsWithin, l] with t tp tb
  intro y d hd
  obtain ⟨x, hx, rfl⟩ := exists_angle_preimage m y 0
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left _ tp.le) tb
  have e : tilt i (angle m x) d = d * deriv f x :=
    ((tangentMap_angle m x d).outgoingResolution ((periodicSlope i).tangentMap _ _)).uniq
      ((TangentMap.self (A := R) x d).comp_real (g x))
  rw [e]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans (b ⟨x,
    ⟨hx.1.le, hx.2.trans_eq (zero_add _)⟩, rfl⟩)

end CrossingBounds

/-! Soft through smoothed wires and deformation from straight-through. -/

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders
open Skein.WeightedTangle.Crossing (Offset bump)
set_option genInjectivity false

open Skein.TangleCategory Skein.PhasedTangle

namespace RoundedSmoothing
open Skein.WeightedTangle.Crossing

def side (b : Bool) : ℝ := if b then -1 else 1

lemma side_sq (b) : (side b)^2 = 1 := by cases b <;> norm_num [side]

private def radius (t u : ℝ) :=
  1/2 - Real.smoothTransition t * (1/2 - lowerCurve u)

private def reach (b : Bool) (t u : ℝ) :=
  side b * radius t u / 4

private lemma radius_mem (t u) : radius t u ∈ Ioc (0 : ℝ) (1/2) := by
  have n := sub_nonneg.mpr (lowerCurve_le u)
  refine ⟨sub_pos.mpr ?_, sub_le_self _ (mul_nonneg (Real.smoothTransition.nonneg _) n)⟩
  exact (mul_le_of_le_one_left n (Real.smoothTransition.le_one t)).trans_lt
    (sub_lt_self _ (lowerCurve_pos u))

private lemma reach_mem (b t u) : pair (reach b t u, 0) ∈ disk 2 := by
  have h := EuclideanSpace.norm_sq_eq (pair (reach b t u, 0))
  rw [Fin.sum_univ_two, pair_fst, pair_snd, Real.norm_eq_abs, sq_abs] at h
  simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, reach,
    div_pow, mul_pow, side_sq] at h
  change dist _ _ < 1
  rw [dist_zero_right, reach]
  obtain ⟨lo, hi⟩ := radius_mem t u
  nlinarith

private def framedPoint (b : Bool) (t u : ℝ) : FramedPoint :=
  ⟨_, reach_mem b t u, Crossing.standardFrame, (by rw [standardFrame_det];norm_num)⟩

private lemma step_smooth (b) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => (framedPoint b z.1 z.2).y) :=
  pair.contDiff.comp (ContDiff.prodMk
    ((contDiff_const.mul (contDiff_const.sub
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (contDiff_const.sub (lowerCurve_smooth.comp contDiff_snd))))).div_const _)
    contDiff_const)

private lemma step_const (b) {t u} (h : radius t u = 1/2) :
    framedPoint b t u = straightEnds.points b := by
  refine FramedPoint.ext ?_ rfl
  change pair (reach b t u, 0) = _
  rw [straightEnds, endpoints_y, reach, h]
  cases b <;> norm_num [footprint, side]

private lemma step_far (b t) {e u} (h : Crossing.far (3/4) e u) :
    framedPoint b t u = straightEnds.points b := by
  apply step_const
  have n : 3/4 ≤ |u| := by
    cases e
    · change u < _ at h; linarith [neg_le_abs u]
    · exact (show _ < _ from h).le.trans (le_abs_self u)
  rw [radius, lowerCurve_high n, sub_self, mul_zero, sub_zero]

private lemma tails (b t) : ConstantNearEnds (framedPoint b t) (3/4) :=
  fun e _ h => (step_far b t h).trans (step_far b t (interiorRadius_shape.far e)).symm

private lemma smooth_step (b t) : ContDiff ℝ ∞ (fun u => (framedPoint b t u).y) := by
  have s : ContDiff ℝ ∞ (fun u : ℝ => (t, u)) := contDiff_const.prodMk contDiff_id
  have h := (step_smooth b).comp s
  exact h

def smoothingBraid (t : ℝ) : Crossing.Braid Bool where
  strands b := ⟨framedPoint b t, smooth_step b t,
    contDiff_const, _, interiorRadius_shape, tails b t⟩
  sep u b c h := by
    have h' : pair (reach b t u, 0) = pair (reach c t u, 0) := congrArg Subtype.val h
    have r := (Prod.mk.inj (pair.injective h')).1
    cases b <;> cases c <;> try rfl
    all_goals norm_num [reach, side] at r; linarith [(radius_mem t u).1]

lemma frameAlongArcs (b u) :
    (((smoothingBraid 1).strands b).position u).val = pair (side b * lowerCurve u / 4, 0) := by
  change pair (reach b 1 u, 0) = _
  rw [reach, radius, Real.smoothTransition.one_of_one_le le_rfl, one_mul,
    sub_sub_cancel]

private lemma foot (t e) :
    ((smoothingBraid t).endpoints e).spots = (endpoints standardFraming e).spots :=
  have h : (smoothingBraid t).endpoints e = straightEnds :=
    EndpointConfig.ext (funext fun b => step_far b t (interiorRadius_shape.far e))
  (congrArg EndpointConfig.spots h).trans (endpoints_same e)

private lemma braid_ext {a b : Crossing.Braid Bool}
    (h : ∀ i u, (a.strands i).framedPoint u = (b.strands i).framedPoint u) : a = b := by
  have s : a.strands = b.strands := by
    funext i
    have v := funext (h i)
    generalize a.strands i = x at *
    generalize b.strands i = y at *
    cases x; cases y; cases v; rfl
  cases a; cases b; cases s; rfl

def diagram (t : ℝ) : DecoratedTangle Crossing.standardEnds.sig :=
  (smoothingBraid t).tangleAt (endpoints standardFraming) (RoundedSmoothing.foot t)

lemma shows (t) : Realizes (diagram t) (smoothingBraid t) :=
  Realizes.tangleAt _ _ _

lemma base : diagram 0 = Crossing.straight := by
  have h : smoothingBraid 0 = straightEnds.constantBraid :=
    braid_ext fun b _ => step_const b (by
      rw [radius, Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul, sub_zero])
  apply frame_ext
  funext z
  rw [shows 0 z, realizes_straight z, h]

lemma smoothFamily : DecoratedTanglePlot (fun p : Topology.Prism.interval => diagram p.val) := by
  have w : SmoothBraidFamily (vec ℝ) Topology.Prism.interval.s smoothingBraid := by
    intro b
    refine ⟨fun z _ => ?_, fun _ _ => (smoothAt_const _).smoothGermWithin,
      _, interiorRadius_shape, fun p _ => tails b p⟩
    exact ((smoothAt_fst.prodVec smoothAt_snd).post _ (step_smooth b)
        (TangleCategory.Euclidean 2).atlas.dim).smoothGermWithin
  apply changeBoundary_plot
  exact (w.act Topology.Prism.interval.cell.compact _ (fun _ => rfl)).family.plot
  intro p
  apply congrArg BoundaryFrame
  rw [standardEnds_sig]
  unfold Crossing.boundary edgePair
  rw [RoundedSmoothing.foot, RoundedSmoothing.foot]

end RoundedSmoothing
end CrossingBounds

/-! Strictification of the first smoothing. -/

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders
open Skein.WeightedTangle.Crossing (Offset bump)
set_option genInjectivity false

open Skein.TangleCategory Skein.PhasedTangle

namespace RoundedSmoothing

private abbrev strand (b : Bool) := (smoothingBraid 1).strands b

private abbrev graphPoint (b : Bool) (u : ℝ) : PortCoordinates := (((strand b).position u).val, u)

private lemma widthCoord_graphPoint (b u) :
    widthCoord (graphPoint b u) = side b * lowerCurve u / 4 :=
  congrArg (fun p => (axes p).1) (frameAlongArcs b u)

private lemma heightCoord_graphPoint (b u) : heightCoord (graphPoint b u) = 0 :=
  congrArg (fun p => (axes p).2) (frameAlongArcs b u)

private def y (b : Bool) (u : ℝ) := (u - side b * curve u)/2

private def s (b : Bool) (u : ℝ) := -(u + side b * curve u)/2

private def dy (b : Bool) (u : ℝ) := (1 - side b * deriv curve u)/2

private def ds (b : Bool) (u : ℝ) := -(1 + side b * deriv curve u)/2

private def tangent (b : Bool) (u : ℝ) : PortCoordinates :=
  ((strand b).slope u 1, 1)

private lemma tangentMap_graphPoint (b u) :
    TangentMap R PortSpace (graphPoint b) u (1 : ℝ) (RoundedSmoothing.tangent b u) :=
  TangentMap.pair ⟨(strand b).point u, by erw [d_self];rfl⟩ (TangentMap.self (A := R) _ _)

private lemma jet (b u) : (strand b).jet u (RoundedSmoothing.tangent b u) = 0 := by
  change ((strand b).framedPoint u).frame ((strand b).slope u 1 - (strand b).slope u 1) = _
  rw [sub_self, map_zero]

variable (M : AnnularWords.Models) {m : ℕ} {i : Fin m} (n₀ : alternatingSign i = -1)
include n₀

private lemma graphPoint_s (b u) : slotChartS i (graphPoint b u) = s b u := by
  rw [slotChartS, liftS, n₀, widthCoord_graphPoint, show axialCoord (graphPoint b u) = u from rfl,
      perturb_lowerCurve (side_sq b), s]
  ring

private lemma graphPoint_y (b u) : slotChartY i (graphPoint b u) = y b u := by
  rw [slotChartY, graphPoint_s n₀, n₀, show axialCoord (graphPoint b u) = u from rfl, s, y]; ring

private lemma graphPoint_x (e b u) : slotChartX i e (graphPoint b u) = transversePosition i := by
  rw [slotChartX_eq, signIndicator, n₀, heightCoord_graphPoint]; ring

variable [EvenSize m]

private lemma graphPoint_velocity (e) {b u} (h : InBox (graphPoint b u)) :
    TangentMap PortSpace ThickenedPage (slotChart i e) (graphPoint b u)
      (RoundedSmoothing.tangent b u)
      (CrossingBounds.tangent m (slotChart i e (graphPoint b u)) (dy b u) 0 (ds b u)) := by
  have v := TangentMap.self (A := R) u (1 : ℝ)
  have c : TangentMap R R curve u (1 : ℝ) (deriv curve u) :=
    (v.comp_real ((smoothAt_self_iff ..).mpr (.of_forall fun _ => curve_smooth.contDiffAt))).eq
      (one_mul (deriv curve u))
  have a : TangentMap R R (slotChartY i ∘ graphPoint b) u (1 : ℝ) (dy b u) :=
    ((v.sub (c.scale (side b))).div 2).germ (.of_forall fun _ => (graphPoint_y n₀ ..).symm)
  have l : TangentMap R R (slotChartX i e ∘ graphPoint b) u (1 : ℝ) (0 : ℝ) :=
    (TangentMap.rc (transversePosition i)).germ (.of_forall fun _ => (graphPoint_x n₀ ..).symm)
  have g : TangentMap R R (slotChartS i ∘ graphPoint b) u (1 : ℝ) (ds b u) :=
    ((v.add (c.scale (side b))).neg.div 2).germ (.of_forall fun _ => (graphPoint_s n₀ ..).symm)
  have p :=
    tangentMap_torusPoint m (((TangentMap.rc (axialPosition i)).add a).eq (zero_add _)) l g
      (slotChartS_safe i h)
  have q := TangentMap.of (v := RoundedSmoothing.tangent b u) (here_slotChart i e h).smoothAt
  exact q.eq (((tangentMap_graphPoint b u).outgoingResolution q).uniq p)

private lemma dipped (e) {b u} (h : InBox (graphPoint b u)) {t : ℝ} (pt : 0 < t)
    (small : ∀ y d, |d| ≤ 1 → t * tilt i y d < 1/400) :
    ds b u / 100 + t * tilt i (slotChart i e (graphPoint b u)).1.1 (dy b u) < 0 := by
  have g : |side b * deriv curve u| ≤ 1 := by
    rw [abs_mul,show |side b| = 1 by cases b <;> norm_num [side],one_mul]
    exact curve_deriv_bound u
  rw [abs_le] at g
  by_cases n : side b * deriv curve u < 0
  · rw [tilt_away]
    · exact add_neg_of_nonpos_of_neg (by rw [ds]; linarith)
        (mul_neg_of_pos_of_neg pt (by rw [dy]; linarith))
    rw [slotChart_fst]
    dsimp only
    rw [offset_here i (slotChartY_bound _ h), graphPoint_y n₀, y, abs_div,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith [curve_turn (side_sq b) n]
  have d : |dy b u| ≤ 1 := by rw [abs_le,dy]; constructor <;> linarith
  have z := small (slotChart i e (graphPoint b u)).1.1 _ d
  rw [ds]; linarith

omit n₀

private lemma witness {t : ℝ} {a : DecoratedTangle (edge M m).signature}
    (h : ∀ z ∈ TangleCategory.support (frame a), ∃ y x s,
        frame a z (CrossingBounds.tangent m z y x s) = 0 ∧ s/100 + t * tilt i z.1.1 y ≠ 0) :
    Shear.Across a ((periodicSlope i).val ∘ Prod.fst) t := by
  intro z hz
  obtain ⟨y, x, s, p, q⟩ := h z hz
  refine ⟨CrossingBounds.tangent m z y x s, p, ?_⟩
  have v :=
    (TangentMap.self (A := page) z.1 (CrossingBounds.tangent m z y x s).1).fst.outgoingResolution
    ((periodicSlope i).tangentMap _ _)
  exact (congrArg (fun r : ℝ => s/100 + t*r) v.speed).trans_ne q

variable (S : State (single i))
include n₀

private lemma transverse (h : S.height = 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Shear.Across (S.filling M (fun _ => diagram 1)) ((periodicSlope i).val ∘
        Prod.fst) t := by
  let x (_ : Unit) := diagram 1
  filter_upwards [self_mem_nhdsWithin, tilt_small i] with t pt small
  change 0 < t at pt
  apply witness
  intro z hz
  change z ∈ TangleCategory.support (S.filledLink M x) at hz
  change ∃ y a b, S.filledLink M x z (CrossingBounds.tangent m z y a b) = 0 ∧ _
  rcases S.outsideSlots_cases (z := z) with c | ⟨⟨⟩,⟨p,u⟩,rfl⟩
  · rcases (c.support M x).mp hz with ⟨k,g⟩|o
    · refine ⟨0, 0, 100, ?_, by rw [tilt_zero];norm_num⟩
      rw [c.vertical M x g]
      apply axes.injective
      erw [through_tangent M k g.symm, map_zero]; simp
    · have A : ∀ v, S.height.differential z.1.1 v = 0 := by rw [h]; exact SmoothGraph.differential_const _ _
      have b : roundingWidth / 2 ≤ |offset m (axialPosition i) z.1.1| :=
        (show roundingWidth/2 ≤ 1 by linarith [roundingWidth_small]).trans (c.radius o ())
      refine ⟨1, S.profile.position.differential z.1.1 ((scaledTangent m z.1.1).symm 1), 0, ?_,
        by rw [tilt_away i b]; linarith⟩
      rw [c.eq_loopFrame M x o]
      apply axes.injective
      rw [movingLoop_tangent o, A, map_zero]; simp
  have k := (S.pegged_support M x () (p, u)).mp hz
  obtain ⟨b, rfl⟩ := ((shows 1).support u p).mp k
  let w : Box.X := (((strand b).position u.val), u)
  have bar : InBox (graphPoint b u.val) := inBox (interiorCoords_mem w)
  refine ⟨dy b u.val, 0, ds b u.val, ?_, (dipped n₀ (S.resolutions ()) bar pt small).ne⟩
  exact ((graphPoint_velocity n₀ (S.resolutions ()) bar).back_apply (S.filledLink M x)).symm.trans
    ((DFunLike.congr_fun ((S.read_pegged M x () w).trans ((shows 1).eval u b)) _).trans (jet b _))

theorem braid (h : S.height = 0) : CrossingBounds.Braid ((S.op M).pack) := by
  have : CompactSpace M.torus.X := inferInstanceAs (CompactSpace (Circle × Circle))
  obtain ⟨y, p, k, b⟩ :=
    Shear.exists_braid_path (Y := M.torus) (f := (periodicSlope i).val ∘ Prod.fst)
    (fun z => ((periodicSlope i).smooth z.1).comp smoothAt_fst)
    (transverse M n₀ S h)
  refine ⟨fun t => S.filling M (fun _ => diagram t.val), y, ?_, p,
    congrArg (S.op M).pack.insert (funext fun _ => RoundedSmoothing.base), k.symm, b⟩
  exact (RegularOpPlot.const (P := Topology.Prism.interval) (S.op M)).pack.insert_plot _
    (fun _ => smoothFamily)

end RoundedSmoothing

theorem first_braid (M : AnnularWords.Models) (m : ℕ) [EvenSize m] :
    CrossingBounds.Braid ((((crossingCircuit M m).station (first m)).op 0).pack) :=
  RoundedSmoothing.braid M (i := first m) (by rw [alternatingSign,oddIndex_first];rfl) (oneState _ (resolutionPath _ 0)) rfl

end CrossingBounds

end

end OAI.Geometry.ExoticSphere
