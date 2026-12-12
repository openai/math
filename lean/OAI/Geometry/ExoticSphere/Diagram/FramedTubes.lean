import OAI.Geometry.ExoticSphere.Diagram.StrandTemplates
import OAI.Geometry.Skein.FramedCurve.Winding

/-!
A prescribed framed arc extends to an oriented tube. A pair of such tubes models the two local
strands.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

abbrev CylinderModel := R.prod (TangleCategory.Euclidean 2)

abbrev rodDir : Orientation.Field CylinderModel :=
  Manifold.Orientation.leftFirst Manifold.Orientation.realOrientation
    (Manifold.Collars.euclidean 2).orientation

variable {M : OpenManifold 3} {o : Orientation.Field M}

def core {X Y : Type} (D : X × Skein.Euclidean 2 → Y) (x : X) := D (x, 0)

structure ArcTube (o : Orientation.Field M) (a : Ribbon M) (D : LocalCrossings.CylinderModel.X →
      M.X) (s : ℝ) :
    Prop where
  pos (x : ℝ) : |x| < 1 → Manifold.Orientation.PreservesOrientationAt rodDir o D (x,0)
  inj : InjOn (core D) {x : ℝ | |x| < 1}
  mem (x : ℝ) : |x| < 1 → core D x ∈ a.s
  agrees_on_core (x : ℝ) : |x| < s → normalVelocity M D x = a.v (core D x)

structure CircleTube (o : Orientation.Field M) (a : Ribbon M) (P : SolidTorusChart.X → M.X) :
    Prop where
  pos (z) : Manifold.Orientation.PreservesOrientationAt solidTorusWindingNumber o P (z, 0)
  embeddedCircle : EmbeddedCircle a (core P)
  agrees_on_core (z) : normalVelocity M P z = a.v (core P z)

variable {a b : Ribbon M} {D : LocalCrossings.CylinderModel.X → M.X} {P : SolidTorusChart.X → M.X}
  {s : ℝ}

lemma ArcTube.tube (h : ArcTube o a D s) {x : ℝ} (m : |x| < 1) :
    Tube rodDir o (core D) D x :=
  ⟨h.pos x m, .rfl⟩

lemma ArcTube.embeddedArc (h : ArcTube o a D s) : LocalCrossings.EmbeddedArc a (core D) :=
  ⟨fun _ m => (h.tube m).immersionAt, h.inj, h.mem⟩

section
variable [T2Space M.X] [SecondCountableTopology M.X]

lemma EmbeddedCircle.circleTube {f : Circle → M.X} (h : EmbeddedCircle a f)
    (o : Orientation.Field M)
    {K : Set Circle} (closed : IsClosed K)
    (t : ∀ z ∈ K, Tube solidTorusWindingNumber o f P z)
    (ok : ∀ z ∈ K, normalVelocity M P =ᶠ[𝓝 z] a.v ∘ f) :
    ∃ Q, CircleTube o a Q ∧ core Q = f ∧ (∀ z ∈ K, P =ᶠ[𝓝 (z, 0)] Q) := by
  let : T2Space circleModel.X := inferInstanceAs (T2Space Circle)
  let : SecondCountableTopology circleModel.X := inferInstanceAs (SecondCountableTopology Circle)
  obtain ⟨Q, q, e⟩ :=
    tube_rel (A := circleModel) solidTorusWindingNumber o (isCompact_univ (X := Circle))
      (fun z _ => h.reg z)
    (fun z j => (a.along _ (h.mem z)).pre ((h.reg z).smoothAt.smoothGermWithin) j (Eventually.of_forall h.mem))
    (fun z _ => by
      have r := a.out _ (h.mem z)
      rw [tangent_imm (h.reg z) (h.map z)] at r
      exact r)
    closed (subset_univ _) t (fun z m => (ok z m).filter_mono nhdsWithin_le_nhds)
  have ax : core Q = f := funext fun z => (q z trivial).1.val

  subst f
  exact ⟨Q, ⟨fun z => (q z trivial).1.positive, h, fun z => (q z trivial).2⟩, rfl, e⟩

def wrapCylinder : LocalCrossings.CylinderModel.X → SolidTorusChart.X := Prod.map circleParam id

def unwrapCylinder : SolidTorusChart.X → LocalCrossings.CylinderModel.X :=
  Prod.map angularCoordinate id

lemma wrapCylinder_pos :
    Manifold.Orientation.PreservesOrientation rodDir solidTorusWindingNumber wrapCylinder :=
  circleParam_pos.leftProd (Manifold.Orientation.PreservesOrientation.identity _)

lemma unwrapCylinder_wrapCylinder {x : ℝ} (m : |x| < 1) (v : Skein.Euclidean 2) :
    unwrapCylinder ∘ wrapCylinder =ᶠ[𝓝 (x, v)] id := by
  have k : ∀ᶠ y : ℝ in 𝓝 x, |y| < 1 :=
    continuous_abs.continuousAt.eventually (eventually_lt_nhds m)
  exact (continuous_fst.continuousAt.eventually k).mono fun _ j => Prod.ext
    (angularCoordinate_circleParam j.le) rfl

def LocalCrossingsGerm {Y : Type} (D : LocalCrossings.CylinderModel.X → Y)
    (P : SolidTorusChart.X → Y) (r : ℝ) :
    Prop :=
  ∀ x : ℝ, |x| ≤ r → D =ᶠ[𝓝 (x,0)] P ∘ wrapCylinder

lemma ArcTube.circleTube (h : ArcTube o a D s) {r : ℝ} (rp : 0 < r) (rs : r < s) (r1 : r < 1) :
    ∃ P, CircleTube o a P ∧ LocalCrossingsGerm D P r := by
  obtain ⟨f, c, e⟩ := h.embeddedArc.embeddedCircle rp r1
  let I := Icc (-r) r
  have cl : IsClosed (circleParam '' I) :=
    ((show IsCompact I from isCompact_Icc).image (show Continuous circleParam from continuous_iff_continuousAt.mpr (fun x => (circleParam_here x).continuous))).isClosed
  let G := D ∘ unwrapCylinder
  have eq (x : ℝ) (m : |x| ≤ r) :
      D =ᶠ[𝓝 (x, 0)] G ∘ wrapCylinder :=
    (unwrapCylinder_wrapCylinder (m.trans_lt r1) _).symm.fun_comp D

  have t (z) (n : z ∈ circleParam '' I) : Tube solidTorusWindingNumber o f G z := by
    obtain ⟨x, k, rfl⟩ := n
    have m := abs_le.mpr k
    refine ⟨(wrapCylinder_pos.pointwise (x, 0)).of_comp_right ((h.pos _ (m.trans_lt r1)).germ
          (eq x m)),
      (circleParam_here x).lift ?_⟩
    exact ((eq x m).comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)).symm.trans (e x m)
  have ok (z) (n : z ∈ circleParam '' I) : normalVelocity M G =ᶠ[𝓝 z] a.v ∘ f := by
    obtain ⟨x, k, rfl⟩ := n
    have m := abs_le.mpr k
    apply (circleParam_here x).lift
    have l : ∀ᶠ y : ℝ in 𝓝 x, |y| < 1 ∧ |y| < s :=
      continuous_abs.continuousAt.eventually
        ((eventually_lt_nhds (m.trans_lt r1)).and (eventually_lt_nhds (m.trans_lt rs)))
    filter_upwards [l, e x m] with y j w
    change normalVelocity M D (angularCoordinate (circleParam y)) = _
    rw [angularCoordinate_circleParam j.1.le, h.agrees_on_core y j.2, w]
    rfl
  obtain ⟨P, p, _, k⟩ := c.circleTube o cl t ok
  exact ⟨P, p, fun x m => (eq x m).trans
    ((k (circleParam x) ⟨x, abs_le.mp m, rfl⟩).comp_tendsto (LocalDiffeoAt.continuous (wrapCylinder_pos.regular (x, 0))))⟩

end

lemma d_wrapCylinder (x v w) :
    derivAt LocalCrossings.CylinderModel SolidTorusChart wrapCylinder (x, v) (0, w) = (0, w) := by
  rw [← (LocalDiffeoAt.smoothAt (wrapCylinder_pos.regular (x, v))).d_slice w]
  change derivAt (TangleCategory.Euclidean 2) SolidTorusChart (fun y => (circleParam x, id y)) v w =
    _
  rw [(smoothAt_const (B := circleModel) (circleParam x)).d_pair smoothAt_id, d_const, d_id]
  rfl

variable {r : ℝ}

lemma LocalCrossingsGerm.value (g : LocalCrossingsGerm D P r) {x : ℝ} (m : |x| ≤ r) :
    core D x = core P (circleParam x) :=
  (g x m).eq_of_nhds

lemma LocalCrossingsGerm.normal_derivative_eq (g : LocalCrossingsGerm D P r) (p : CircleTube o a P)
    {x : ℝ} (m : |x| ≤ r) (v) :
    derivAt LocalCrossings.CylinderModel M D (x, 0) (0, v) = derivAt SolidTorusChart M P
      (circleParam x, 0) (0, v) := by
  have s : SmoothAt SolidTorusChart M P (wrapCylinder (x, 0)) :=
    LocalDiffeoAt.smoothAt (p.pos _).regular
  rw [d_congr (g x m), s.d_comp (f := wrapCylinder) (LocalDiffeoAt.smoothAt
        (wrapCylinder_pos.regular _)),
    ContinuousLinearMap.comp_apply, d_wrapCylinder]
  rfl

open Skein.SeparatingCut.Phases OAI.Topology.HermitianLine

lemma CircleTube.twist_of_winding (p : CircleTube o a P) (ab : a.s = b.s)
    (away : EqOn a.v b.v (range (core P))ᶜ) {u : Circle → Circle}
    (c : Continuous u)
    (mer : ∀ z, b.v (core P z) = derivAt SolidTorusChart M P (z, 0) (0,
          rotationMatrix (u z) firstUnit)) :
    Ribbon.Twist o a b (windingNumber u) := by

  have push (z) : derivAt SolidTorusChart M P (z, 0) (0, firstUnit) = a.v (P (z, 0)) :=
    (LocalDiffeoAt.smoothAt (p.pos z).regular).normalVelocity_eq.symm.trans (p.agrees_on_core z)
  refine ⟨ab, P, p.pos, p.embeddedCircle.inj, p.embeddedCircle.mem, away, _, _, push,
    fun z => (mer z).symm, ?_⟩
  have e : (fun z => unitDirection (rotationMatrix (u z) firstUnit)) = u :=
    funext fun z => by rw [rotationMatrix_direction _ firstAxis_ne,direction_firstAxis,mul_one]
  dsimp
  rw [e]
  exact ⟨continuous_const, c, by rw [windingNumber_eq c, Hc.degreeMap_const, sub_zero]⟩

variable [T2Space M.X] [SecondCountableTopology M.X]

lemma ArcTube.twist (h : ArcTube o a D s) (ab : a.s = b.s)
    (rp : 0 < r) (rs : r < s) (r1 : r < 1)
    (away : EqOn a.v b.v (core D '' (Icc (-r) r : Set ℝ))ᶜ)
    (l : ℝ → ℝ)
    (sl : ∀ x, SmoothAt R R l x)
    (left : ∀ x, x < -r → l x = 0)
    (right : ∀ x, r < x → l x = -1)
    (mer : ∀ x : ℝ, |x| ≤ r →
      b.v (core D x) = derivAt LocalCrossings.CylinderModel M D (x, 0) (0, rotateNormal (l x) firstUnit)) :
    Ribbon.Twist o a b (-1) := by
  obtain ⟨P, p, g⟩ := h.circleTube rp rs r1
  have away' : EqOn a.v b.v (range (core P))ᶜ := by
    refine away.mono (compl_subset_compl.mpr ?_)
    rintro _ ⟨x, k, rfl⟩
    exact ⟨_, (g.value (abs_le.mpr k)).symm⟩
  obtain ⟨u, c, e, w⟩ := Winding.rotationMatrix_once
    (fun t => (sl _).comp (LocalDiffeoAt.smoothAt (angularParamBack_pos.regular t)))
    (by
      filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1/4 by norm_num)] with t k
      exact left (angularParamBack t) (by unfold angularParamBack; linarith))
    (by
      filter_upwards [eventually_gt_nhds (show (3/4 : ℝ) < 1 by norm_num)] with t k
      exact right (angularParamBack t) (by unfold angularParamBack; linarith))

  rw [← w]
  apply p.twist_of_winding ab away' (continuous_iff_continuousAt.mpr fun z => (c z).continuous)
  intro z
  obtain ⟨t, m, rfl⟩ := spin_bij.surjOn (mem_univ z)
  have ms := Ioc_subset_Icc_self m
  rw [e t ms, comp_apply]
  by_cases k : |angularParamBack t| ≤ r
  · have d := mer _ k
    rw [g.value k, g.normal_derivative_eq p k, circleParam, angularParam_tb] at d
    exact d
  have away_t : core P (spin t) ∉ core D '' (Icc (-r) r : Set ℝ) := by
    rintro ⟨x, m, v⟩
    have j := abs_le.mpr m
    rw [g.value j] at v
    have tx := angularParam_unique (j.trans r1.le) ms (p.embeddedCircle.inj v)
    exact k (by rwa [← tx, angularParam_bt])
  have n : spin (l (angularParamBack t)) = 1 := by
    rcases lt_abs.mp (not_le.mp k) with j|j
    · rw [right _ j]
      simpa using Winding.spin_int (-1)
    rw [left _ (lt_neg.mp j), Winding.spin_zero]
  rw [← away away_t, n, rotationMatrix_one, ← p.agrees_on_core]
  exact (LocalDiffeoAt.smoothAt (p.pos _).regular).normalVelocity_eq

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

structure FramedTubes (S : Solid → Prop) (D : Bool → LocalCrossings.CylinderModel.X → Solid) :
    Prop where
  pos (b x) : Manifold.Orientation.PreservesOrientationAt rodDir spaceOrientation (D b) (x, 0)
  vector (b x) : derivAt LocalCrossings.CylinderModel ambientSpace (D b) (x, 0) (0, firstUnit) = Diagram.vertical
  support_iff (q) : S q ↔ ∃ b x, core (D b) x = q
  unique {b c x y} : core (D b) x = core (D c) y → b = c ∧ x = y
  short (b x) : ‖normalCoords (core (D b) x)‖ ≤ 1/2
  depth (b) (x : ℝ) : max (1/2) |axisCoord (core (D b) x)| = max (1/2) |x|

namespace FramedTubes

variable {S : Solid → Prop} {D : Bool → LocalCrossings.CylinderModel.X → Solid}
variable {M : OpenManifold 3} {o : Orientation.Field M} {c : Chart o}

variable (h : FramedTubes S D)
include h
lemma small {q} (k : S q) : ‖normalCoords q‖ ≤ 1/2 := by
  obtain ⟨b, x, rfl⟩ := (h.support_iff q).mp k
  exact h.short ..

lemma stage (b x) : S (core (D b) x) :=
  (h.support_iff _).mpr ⟨_, _, rfl⟩

lemma range_le (b) (x : ℝ) {r : ℝ} (k : 1/2 ≤ r) :
    |axisCoord (core (D b) x)| ≤ r ↔ |x| ≤ r := by
  simpa only [max_le_iff, k, true_and] using congrArg (· ≤ r) (h.depth b x) |>.to_iff

lemma range_lt (b) (x : ℝ) {r : ℝ} (k : 1/2 < r) :
    |axisCoord (core (D b) x)| < r ↔ |x| < r := by
  simpa only [max_lt_iff, k, true_and] using congrArg (· < r) (h.depth b x) |>.to_iff

lemma bar (b) {x : ℝ} (k : |x| ≤ 1) : core (D b) x ∈ barrel :=
  ⟨(h.range_le b x (by norm_num)).mpr k, (h.short ..).trans (by norm_num)⟩

lemma mark {s a} (f : SupportInChart s c a S) (b) {x : ℝ} (k : |x| ≤ 1) :
    c.f (core (D b) x) ∈ a.s :=
  (f.support_iff _ (h.bar _ k)).mpr (h.stage ..)

lemma pos_f (c : Chart o) (b) {x : ℝ} (k : |x| ≤ 1) :
    Manifold.Orientation.PreservesOrientationAt rodDir o (c.f ∘ D b) (x, 0) :=
  (h.pos b x).comp (c.pos _ (h.bar _ k))

lemma push (c : Chart o) (b) {x : ℝ} (k : |x| ≤ 1) (v) :
    derivAt LocalCrossings.CylinderModel M (c.f ∘ D b) (x, 0) v =
      derivAt ambientSpace M c.f (core (D b) x) (derivAt LocalCrossings.CylinderModel ambientSpace
          (D b) (x, 0) v) := by
  have t : SmoothAt LocalCrossings.CylinderModel ambientSpace (D b) (x, 0) :=
    LocalDiffeoAt.smoothAt (h.pos b x).regular
  have a : SmoothAt ambientSpace M c.f (D b (x, 0)) :=
    LocalDiffeoAt.smoothAt (c.pos _ (h.bar b k)).regular
  rw [a.d_comp t]
  rfl

lemma arcTube {s a} (f : SupportInChart s c a S) (l : 1/2 ≤ s) (u : s ≤ 1) (b) :
    ArcTube o a (c.f ∘ D b) s where
  pos _ k := h.pos_f c b k.le
  inj := fun _ k _ m v =>
    (h.unique (c.inj (h.bar b k.le) (h.bar b m.le) v)).2
  mem _ k := h.mark f b k.le
  agrees_on_core x k := by
    have m := k.le.trans u
    rw [(LocalDiffeoAt.smoothAt (h.pos_f c b m).regular).normalVelocity_eq, h.push _ _ m, h.vector]
    exact (f.up _ (h.bar b m) ((h.range_le b x l).mpr k.le) (h.mark f b m)).symm

lemma tracks {a : Ribbon M} {b} {x : ℝ} (k : |x| < 1)
    (inc : ∀ t : ℝ, |t| ≤ 1 → c.f (core (D b) t) ∈ a.s) :
    tangent M a.s (c.f (core (D b) x)) =
      (derivAt R M (c.f ∘ core (D b)) x).toLinearMap.range := by
  have i : Tube rodDir o (c.f ∘ core (D b)) (c.f ∘ D b) x :=
    ⟨h.pos_f c b k.le, .rfl⟩

  refine tangent_imm i.immersionAt
    ((a.curveSet.curve _ (inc x k.le)).full i.immersionAt (tendsto_nhdsWithin_iff.mpr ⟨i.immersionAt.smoothAt.continuous, ?_⟩))
  exact (continuous_abs.continuousAt.eventually (eventually_lt_nhds k)).mono fun _ m => inc _ m.le

lemma sticks_out {s a} (f : SupportInChart s c a S) (b) {x : ℝ} (k : |x| < 1)
    {v : Skein.Euclidean 2} (nv : v ≠ 0) :
    derivAt ambientSpace M c.f (core (D b) x) (derivAt LocalCrossings.CylinderModel ambientSpace
        (D b) (x, 0) (0, v)) ∉
      tangent M a.s (c.f (core (D b) x)) := by
  rw [← h.push _ _ k.le, h.tracks k (fun _ m => h.mark f b m)]
  rintro ⟨t, e⟩
  have i := LocalDiffeoAt.immersionAt (h.pos_f c b k.le).regular

  exact nv (congrArg Prod.snd (i.inj (e.symm.trans (i.smoothAt.d_slice_left t))))

end FramedTubes

lemma diff_axialPoint {n} {A : OpenManifold n} {p : A.X} {x : A.X → ℝ} {w : A.X → Skein.Euclidean 2}
    (k : SmoothAt A R x p) (l : SmoothAt A (TangleCategory.Euclidean 2) w p) (v) :
    derivAt A ambientSpace (fun y => axialPoint (x y) (w y)) p v =
      axialPoint (derivAt A R x p v) (derivAt A (TangleCategory.Euclidean 2) w p v) := by
  let f := fun y => axialPoint (x y) (w y)
  change derivAt A ambientSpace f p v = _
  have s : SmoothAt A ambientSpace f p := smoothAt_axialPoint k l
  apply extPoint
  · rw [← d_axisCoord (f p)]
    exact (DFunLike.congr_fun ((smoothAt_axisCoord _).d_comp s) v).symm
  rw [normalCoord_axialPoint, ← d_normalCoords (f p)]
  have e := (smoothAt_normalCoords (f p)).d_comp s
  rw [show normalCoords ∘ f = w from funext fun y => normalCoord_axialPoint ..] at e
  exact (DFunLike.congr_fun e v).symm

def pointOfNormal : LocalCrossings.CylinderModel.X → Solid := uncurry axialPoint

lemma pointOfNormal_pos :
    Manifold.Orientation.PreservesOrientation rodDir spaceOrientation pointOfNormal := by
  apply positive_axisCoord.of_comp_left splitCoords.injective
  erw [show (fun p => (normalCoords p, axisCoord p)) ∘ pointOfNormal = Prod.swap from
    funext fun _ => Prod.ext (normalCoord_axialPoint ..) rfl]
  have h :=
    Manifold.Orientation.positive_swap Manifold.Orientation.realOrientation
      (Manifold.Collars.euclidean 2).orientation
  norm_num at h
  norm_num [rodDir, Manifold.Orientation.leftFirst, Manifold.Orientation.withSign]
  exact h

def guide (θ : ℝ → ℝ) (w : ℝ → Skein.Euclidean 2) (p : ℝ × Skein.Euclidean 2) : Solid :=
  axialPoint p.1 (w p.1 + rotateNormal (θ p.1) p.2)

variable {θ : ℝ → ℝ} {w : ℝ → Skein.Euclidean 2}

lemma guide_pos (t : ∀ x, SmoothAt R R θ x) (s : ∀ x, SmoothAt R (TangleCategory.Euclidean 2) w x) :
    Manifold.Orientation.PreservesOrientation rodDir spaceOrientation (guide θ w) := by
  let T (a : ℝ) (p : ℝ × Skein.Euclidean 2) :=
    (p.1, a • w p.1 + rotateNormal (a * θ p.1) p.2)
  have smooth (p) :
      SmoothAt (R.prod LocalCrossings.CylinderModel) LocalCrossings.CylinderModel (uncurry T) p :=
    smoothAt_snd.fst.pair
      ((smoothAt_fst.smul (smoothAt_snd.fst.comp_smoothMap (s _))).add
        (smoothAt_rotateNormal (smoothAt_fst.mul (smoothAt_snd.fst.comp_smoothMap (t _))) smoothAt_snd.snd))
  have reg (a p) :
      LocalDiffeoAt LocalCrossings.CylinderModel LocalCrossings.CylinderModel (T a) p := by
    let G (q : ℝ × Skein.Euclidean 2) := (q.1, rotateNormal ((-a)*θ q.1) (q.2 - a • w q.1))
    have e : G ∘ T a = id := funext fun q =>
      Prod.ext rfl (by dsimp [G, T]; rw [add_sub_cancel_left, neg_mul, rotateNormal_neg])

    have g (z) : SmoothAt LocalCrossings.CylinderModel LocalCrossings.CylinderModel G z :=
      smoothAt_fst.pair
        (smoothAt_rotateNormal ((smoothAt_const (B := R) (-a)).mul (smoothAt_fst.comp_smoothMap (t _)))
          (smoothAt_snd.sub ((smoothAt_const (B := R) a).smul (smoothAt_fst.comp_smoothMap (s _)))))
    have i : ImmersionAt LocalCrossings.CylinderModel LocalCrossings.CylinderModel (G ∘ T a) p :=
      e.symm ▸ localDiffeoAt_id.immersionAt
    exact (i.of_comp (smooth (a, p)).slice (g _)).localDiffeoAt rfl
  have start : T 0 = id := funext fun _ => Prod.ext rfl (by simp [T, rotateNormal_zero])
  have base : Manifold.Orientation.PreservesOrientation rodDir rodDir (T 1) :=
    Manifold.Orientation.PreservesOrientation.along (P := R) (u := rodDir) (v := rodDir) T (isPreconnected_Icc (a := (0 : ℝ)) (b := (1 : ℝ)))
      (fun _ _ _ => (smooth _).atPoint) (fun a _ => reg a) seg_zero seg_one
      (by rw [start]; exact Manifold.Orientation.PreservesOrientation.identity _)
  rw [show guide θ w = pointOfNormal ∘ T 1 from funext fun _ => by simp [guide, pointOfNormal, T]]
  exact base.comp pointOfNormal_pos

lemma guide_d (t : ∀ x, SmoothAt R R θ x) (s : ∀ x, SmoothAt R (TangleCategory.Euclidean 2) w x)
    (x v u) :
    derivAt LocalCrossings.CylinderModel ambientSpace (guide θ w) (x, v) (0, u) =
      axialPoint 0 (rotateNormal (θ x) u) := by
  let f := fun z : Skein.Euclidean 2 => w x + rotateNormal (θ x) z
  have q : SmoothAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) f v :=
    (smoothAt_const (B := TangleCategory.Euclidean 2) _).add (smoothAt_rotateNormal (smoothAt_const _) smoothAt_id)
  have d' :
      derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) f v =
        rotateNormal (θ x) := by
    erw [d_self]
    exact ((rotateNormal (θ x)).hasFDerivAt.const_add (w x)).fderiv
  rw [← (LocalDiffeoAt.smoothAt ((guide_pos t s).regular (x, v))).d_slice u]
  refine (diff_axialPoint (smoothAt_const (B := R) x) q u).trans ?_
  rw [d_const, d']
  rfl

abbrev quarterTurn := rotateNormal (1/4)

abbrev graphTube (w : ℝ → Skein.Euclidean 2) := guide (fun _ => 1/4) w

open Skein.SeparatingCut.Phases

lemma quarterTurn_apply (v) : quarterTurn v = zip2 (-v 1, v 0) := by
  apply inPlane.injective
  rw [quarterTurn, rotateNormal, rotationMatrix_plane, spin, Circle.coe_exp,
      Complex.exp_ofReal_mul_I,
    show 2 * Real.pi * (1/4) = Real.pi/2 by ring]
  apply Complex.ext <;>
    simp [inPlane, zip2_fst, zip2_snd, -Complex.ofReal_cos, -Complex.ofReal_sin]

lemma quarterTurn_zen : quarterTurn firstUnit = normalCoords vertical := by
  rw [quarterTurn_apply, firstUnit, zip2_fst, zip2_snd, neg_zero]
  rfl

lemma graphTube_pos (s : ∀ x, SmoothAt R (TangleCategory.Euclidean 2) w x) :
    Manifold.Orientation.PreservesOrientation rodDir spaceOrientation (graphTube w) :=
  guide_pos (fun _ => smoothAt_const (B := R) _) s

lemma graphTube_d (s : ∀ x, SmoothAt R (TangleCategory.Euclidean 2) w x) (x v u) :
    derivAt LocalCrossings.CylinderModel ambientSpace (graphTube w) (x, v) (0, u) =
      axialPoint 0 (quarterTurn u) :=
  guide_d (fun _ => smoothAt_const (B := R) _) s x v u

lemma graphTube_core (w x) : core (graphTube w) x = axialPoint x (w x) := by
  simp [core, graphTube, guide]

lemma framed_graph_tubes (S : Solid → Prop) (W : Bool → ℝ → Skein.Euclidean 2)
    (sm : ∀ b x, SmoothAt R (TangleCategory.Euclidean 2) (W b) x)
    (sz : ∀ b x, ‖W b x‖ ≤ 1/2)
    (uniq : ∀ x, Injective fun b => W b x)
    (scene : ∀ q, S q ↔ ∃ b, normalCoords q = W b (axisCoord q)) :
    FramedTubes S (graphTube ∘ W) := by
  unfold comp

  refine ⟨fun b x => (graphTube_pos (sm b)).pointwise _, fun b x => by
      rw [graphTube_d (sm b), quarterTurn_zen]; rfl,
    fun q => ?_, ?_,fun b x => by rw [graphTube_core,normalCoord_axialPoint]; exact sz b x,fun b x => rfl⟩
  · rw [scene]
    refine ⟨fun ⟨b, e⟩ => ⟨b, axisCoord q, by rw [graphTube_core, ← e]; rfl⟩, ?_⟩
    rintro ⟨b, x, rfl⟩; rw [graphTube_core]; exact ⟨b, normalCoord_axialPoint ..⟩
  · intro b c x y e
    obtain rfl : x = y := congrArg axisCoord e
    have t := congrArg normalCoords e
    rw [graphTube_core, normalCoord_axialPoint, graphTube_core, normalCoord_axialPoint] at t
    exact ⟨uniq x t, rfl⟩

abbrev straightTubeMap (b : Bool) := graphTube (fun _ => strandCenter b)

lemma straightTubeMap_apply (b x v) :
    straightTubeMap b (x, v) = point x (rowHeight b - v 1) (v 0) := by
  change axialPoint x (strandCenter b + quarterTurn v) = _
  rw [quarterTurn_apply]
  simp [axialPoint, strandCenter, horizontalNormal, zip2_fst, zip2_snd, sub_eq_add_neg]

lemma straightTubeMap_core (b x) : core (straightTubeMap b) x = point x (rowHeight b) 0 :=
  graphTube_core ..

lemma straightTubeMap_d (b x v u) :
    derivAt LocalCrossings.CylinderModel ambientSpace (straightTubeMap b) (x, v) (0, u) =
      axialPoint 0 (quarterTurn u) :=
  graphTube_d (w := fun _ => strandCenter b) (fun _ => smoothAt_const _) ..

lemma framed_tubes : FramedTubes ThroughLanes straightTubeMap :=
  framed_graph_tubes ThroughLanes (fun b _ => strandCenter b) (fun _ _ => smoothAt_const _)
    (fun b _ => (norm_strandCenter b).le) (fun _ => strandCenter_inj) (fun _ => Iff.rfl)

namespace BendProfile
variable (m : BendProfile)

abbrev twistedTube (e b : Bool) := graphTube (m.twistedCenter e b)

lemma realizes_tubes (e) : FramedTubes (m.crossingSupport e) (m.twistedTube e) :=
  framed_graph_tubes (m.crossingSupport e) (m.twistedCenter e) (m.smoothAt_twistedCenter e)
    (fun b x => (m.norm_twistedCenter e b x).le) (fun _ _ _ h => strandCenter_inj
        (rotateNormal_inj _ h))
    (fun _ => Iff.rfl)

lemma twistedTube_roundedAbs (e b x v u) :
    derivAt LocalCrossings.CylinderModel ambientSpace (m.twistedTube e b) (x, v) (0, u) =
      axialPoint 0 (quarterTurn u) :=
  graphTube_d (m.smoothAt_twistedCenter e b) ..

lemma twistedTube_west (e b x v) (h : x ≤ -m.parameter) :
    m.twistedTube e b (x, v) = straightTubeMap b (x, v) := by
  change axialPoint _ (m.twistedCenter e b x + _) = _
  rw [m.twistedCenter_west _ _ _ h]
  rfl

lemma twistedTube_east (e b x v) (h : m.parameter ≤ x) :
    m.twistedTube e b (x, v) = straightTubeMap (!b) (x, v) := by
  change axialPoint _ (m.twistedCenter e b x + _) = _
  rw [m.twistedCenter_east _ _ _ h]
  rfl

end BendProfile

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
