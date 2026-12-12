import OAI.Geometry.ExoticSphere.Diagram.FramedReversal

/-!
Rescaling the normal directions fits the tube around the split strands into the crossing chart.
-/

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

def scaleNormal (a : Circle → ℝ) (z : Circle × Skein.Euclidean 2) := (z.1, a z.1 • z.2)

lemma scaleNormal_left {a : Circle → ℝ} (p : ∀ z, 0 < a z) :
    LeftInverse (scaleNormal (fun z => (a z)⁻¹)) (scaleNormal a) :=
  fun _ => Prod.ext rfl (inv_smul_smul₀ (p _).ne' _)

lemma scaleNormal_smoothAt {a : Circle → ℝ} (s : ∀ z, SmoothAt circleModel R a z) (z) :
    SmoothAt SolidTorusChart SolidTorusChart (scaleNormal a) z :=
  smoothAt_fst.pair ((smoothAt_fst.comp_smoothMap (s z.1)).smul smoothAt_snd)

lemma scaleNormal_here {a : Circle → ℝ} (p : ∀ z, 0 < a z) (s : ∀ z, SmoothAt circleModel R a z)
    (z) :
    LocalDiffeoAt SolidTorusChart SolidTorusChart (scaleNormal a) z := by
  have q := scaleNormal_smoothAt (fun x => (s x).inv (p x).ne') (scaleNormal a z)
  have d := q.d_comp (scaleNormal_smoothAt s z)
  erw [(scaleNormal_left p).id, d_id] at d
  refine (scaleNormal_smoothAt s z).localDiffeoAt_inj (fun u v h => ?_) rfl
  change ContinuousLinearMap.id ℝ _ u = ContinuousLinearMap.id ℝ _ v
  rw [d, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]

lemma scaleNormal_pos {a : Circle → ℝ} (p : ∀ z, 0 < a z) (s : ∀ z, SmoothAt circleModel R a z) :
    Manifold.Orientation.PreservesOrientation solidTorusWindingNumber solidTorusWindingNumber
      (scaleNormal a) := by
  let b z := √(a z)
  have q (z) : 0 < b z := Real.sqrt_pos.mpr (p z)
  have sb (z) : SmoothAt circleModel R b z :=
    (s z).comp_smoothMap (show SmoothAt R R Real.sqrt (a z) from
      (eventually_ne_nhds (p z).ne').mono fun _ h => (Real.contDiffAt_sqrt h).contMDiffAt)
  rw [show scaleNormal a = scaleNormal b ∘ scaleNormal b from (funext fun z => Prod.ext rfl <| by
    change a z.1 • _ = √(a z.1) • √(a z.1) • _
    rw [smul_smul, Real.mul_self_sqrt (p z.1).le])]
  rcases Manifold.Orientation.positive_either solidTorusWindingNumber solidTorusWindingNumber (scaleNormal_here q sb)
      (inferInstanceAs (PreconnectedSpace (Circle × Skein.Euclidean 2))) with h|h
  · exact h.comp h
  simpa only [AtlasOrientation.neg_neg] using h.comp h.neg

lemma scaleNormal_const (a : ℝ) (z v) :
    derivAt SolidTorusChart SolidTorusChart (scaleNormal (fun _ => a)) z v = (v.1, a • v.2) := by
  have c := smoothAt_const (A := SolidTorusChart) (B := R) (x := z) a
  erw [smoothAt_fst.d_pair (c.smul smoothAt_snd), c.d_smul smoothAt_snd, d_const, d_snd, d_fst]
  simp
  rfl

lemma scaleNormal_core {a} {z} (s : SmoothAt circleModel R a z) (v) :
    derivAt SolidTorusChart SolidTorusChart (scaleNormal a) (z, 0) v =
      (v.1, (show ℝ from a z) • v.2) := by
  have c := smoothAt_fst (B := TangleCategory.Euclidean 2) (z := (z, 0)) |>.comp_smoothMap s
  erw [smoothAt_fst.d_pair (c.smul smoothAt_snd), c.d_smul smoothAt_snd, d_snd, d_fst]
  simp
  rfl

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

variable {M : OpenManifold 3} {o : Orientation.Field M}

abbrev boxChart (c : Chart o) : BoxChart o outerBox :=
  ⟨c.f, fun m => c.pos _ (outerBox_interior_subset m), c.inj.mono outerBox_interior_subset⟩

lemma outerBox_subset : outerBox.body ⊆ barrel := by
  rintro p ⟨a, d⟩
  simp [outerBox, AxialBox.dist_zero] at a d
  exact ⟨a.trans (by norm_num), d⟩

def entryComponent (c : Chart o) (a : Ribbon M) (b : Bool) :=
  connectedComponentIn a.s (c.f (entryPoint b))

lemma entryComponent_sub (c : Chart o) (a) (b) : entryComponent c a b ⊆ a.s :=
  connectedComponentIn_subset ..

structure SplitThrough (c : Chart o) (a : Ribbon M) : Prop where
  supportInChart : SupportInChart (9/10) c a ThroughLanes
  split : Split c a

variable {c : Chart o} {a : Ribbon M}

namespace SplitThrough
variable (h : SplitThrough c a)
include h

lemma entryPoint_mem (b) : c.f (entryPoint b) ∈ a.s :=
  (h.supportInChart.support_iff _ (LocalCrossings.entryPoint_mem b)).mpr (entryPoint_throughLanes _)

lemma disj : Disjoint (entryComponent c a false) (entryComponent c a true) :=
  Set.disjoint_left.mpr fun _ f t =>
    h.split (((connectedComponentIn_eq f).trans (connectedComponentIn_eq t).symm) ▸
      mem_connectedComponentIn (h.entryPoint_mem false))

lemma entryComponent_unique {b d x} (p : x ∈ entryComponent c a b) (q : x ∈ entryComponent c a d) :
    b = d := by
  cases b <;> cases d <;> try rfl
  · exact (Set.disjoint_left.mp h.disj p q).elim
  exact (Set.disjoint_left.mp h.disj q p).elim

lemma lies (b) {x : ℝ} (m : |x| ≤ 1) :
    c.f (core (straightTubeMap b) x) ∈ entryComponent c a b := by
  let f := c.f ∘ core (straightTubeMap b)
  have v : ContinuousOn f (Icc (-1) 1) :=
    fun _ k => ((LocalDiffeoAt.continuous (framed_tubes.pos_f c b (abs_le.mpr k)).regular).comp
      (f := fun y : ℝ => (y, (0 : Skein.Euclidean 2))) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  exact (isPreconnected_Icc.image f v).subset_connectedComponentIn
    ⟨-(3/4), by norm_num, congrArg c.f (straightTubeMap_core ..)⟩
    (image_subset_iff.mpr (fun _ k => framed_tubes.mark h.supportInChart b (abs_le.mpr k)))
    ⟨_, abs_le.mp m, rfl⟩

lemma bar_split {p} (m : p ∈ barrel) (k : c.f p ∈ a.s) :
    ∃ b, c.f p ∈ entryComponent c a b ∧ core (straightTubeMap b) (axisCoord p) = p := by
  obtain ⟨b, x, rfl⟩ := (framed_tubes.support_iff p).mp ((h.supportInChart.support_iff _ m).mp k)
  exact ⟨b, h.lies _ m.1, rfl⟩

lemma bar_hit {p} (m : p ∈ barrel) {b} (k : c.f p ∈ entryComponent c a b) :
    core (straightTubeMap b) (axisCoord p) = p := by
  obtain ⟨d, l, e⟩ := h.bar_split m (entryComponent_sub _ _ _ k)
  rw [h.entryComponent_unique k l]; exact e

lemma compact_entryComponent (b) : IsCompact (entryComponent c a b) :=
  (a.curveSet.component (h.entryPoint_mem b)).compact

end SplitThrough

lemma closed_rest [T2Space M.X] (c : Chart o) (a) (b) :
    IsClosed (a.s \ entryComponent c a b) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x n
  by_cases m : x ∈ a.s
  · have k : x ∈ entryComponent c a b := by_contra fun z => n ⟨m, z⟩
    rw [entryComponent, connectedComponentIn_eq k]
    filter_upwards [a.curveSet.component_germ m] with y e z
    exact z.2 (e.mp z.1)
  exact mem_of_superset (a.compact.isClosed.isOpen_compl.mem_nhds m)
    (fun _ j k => j k.1)

abbrev reach : ℝ := 7/8
/-- Width of compact piece to extend. -/
abbrev cut : ℝ := 43/50

abbrev closedArc (r : ℝ) := circleParam '' Icc (-r) r

abbrev openArc (r : ℝ) := circleParam '' Ioo (-r) r

lemma ct_circleParam : Continuous circleParam :=
  continuous_iff_continuousAt.mpr fun _ => (circleParam_here _).continuous

lemma compact_closedArc (r) : IsCompact (closedArc r) := isCompact_Icc.image ct_circleParam

lemma open_openArc (r) : IsOpen (openArc r) :=
  LocalDiffeoAt.isOpen_image (A := R) (B := circleModel) _
    (show IsOpen (Ioo (-r) r) from isOpen_Ioo) (fun _ _ => circleParam_here _)

/-- Strip of radius .1. -/
abbrev closedCollar : Set (Circle × Skein.Euclidean 2) :=
  closedArc LocalCrossings.cut ×ˢ Metric.closedBall 0 (1/10)

abbrev collarAndCore := closedCollar ∪ (univ ×ˢ {0})

lemma compact_closedCollar : IsCompact closedCollar :=
  (compact_closedArc _).prod (isCompact_closedBall ..)

lemma compact_collarAndCore : IsCompact collarAndCore :=
  compact_closedCollar.union (isCompact_univ.prod isCompact_singleton)

lemma closedCollar_surj {z} (m : z ∈ closedCollar) :
    ∃ x v, |x| ≤ LocalCrossings.cut ∧ ‖v‖ ≤ 1/10 ∧ z = (circleParam x,v) :=
  let ⟨⟨x, k, e⟩, l⟩ := m

  ⟨x, _, abs_le.mpr k, mem_closedBall_zero_iff.mp l, Prod.ext e.symm rfl⟩

lemma normalCoord_straightTube (b x v) :
    normalCoords (straightTubeMap b (x, v)) = strandCenter b + quarterTurn v :=
      normalCoord_axialPoint ..

lemma normalCoord_straightTube_dist (b x v) :
    AxialBox.dist (rowHeight b) (straightTubeMap b (x, v)) = ‖v‖ := by
  change ‖_ - strandCenter b‖ = _
  rw [normalCoord_straightTube, add_sub_cancel_left, norm_rotateNormal]

lemma straightTube_inj (b) : Injective (straightTubeMap b) := by
  rintro ⟨x, v⟩ ⟨y, u⟩ e
  refine Prod.ext (congrArg axisCoord e) ?_
  have h := congrArg normalCoords e
  rw [normalCoord_straightTube, normalCoord_straightTube] at h
  exact rotateNormal_inj _ (add_left_cancel h)

lemma straightTube_bar (b) {x : ℝ} (m : |x| ≤ reach) {v} (n : ‖v‖ ≤ 1/10) :
    straightTubeMap b (x, v) ∈ barrel := by
  refine ⟨m.trans (by norm_num [reach]), ?_⟩
  rw [normalCoord_straightTube]
  apply (norm_add_le ..).trans
  rw [norm_strandCenter, norm_rotateNormal]; linarith

lemma straightTube_clean (b x) {v} (n : ‖v‖ ≤ 1/10)
    (m : ThroughLanes (straightTubeMap b (x, v))) : v = 0 := by
  obtain ⟨d, h⟩ := m
  have l : AxialBox.dist (rowHeight b) (straightTubeMap b (x,v)) ≤ 1/10 := by rwa [normalCoord_straightTube_dist]
  rw [AxialBox.dist, h, strandCenter, horizontalNormal, horizontalNormal, ← map_sub] at l
  rw [show (rowHeight d, 0) - (rowHeight b, 0) = (rowHeight d-rowHeight b, (0 : ℝ)) by simp] at l
  change ‖horizontalNormal (rowHeight d - rowHeight b)‖ ≤ _ at l
  rw [norm_y] at l
  obtain rfl : b = d := by
    cases b <;> cases d <;> try rfl
    all_goals norm_num [rowHeight, sideSign] at l
  apply norm_eq_zero.mp
  rw [← normalCoord_straightTube_dist b x, AxialBox.dist, h, strandCenter, sub_self, norm_zero]

structure AttachesCoil (c : Chart o) (a : Ribbon M) (b : Bool) (t : CoilEmbedding o) : Prop where
  tubeAttachment : TubeAttachment (boxChart c) t b
  center : range (core t.f) = entryComponent c a b
  disjoint_complement : Disjoint t.image (a.s \ entryComponent c a b)
  sprout (z) : ∃ r : ℝ, 0 < r ∧
    derivAt SolidTorusChart M t.f (z, 0) (0, firstUnit) = r • a.v (core t.f z)

structure StraightTube (c : Chart o) (a : Ribbon M) (b : Bool) (P : SolidTorusChart.X → M.X) : Prop
    extends CircleTube o a P where
  exact_strip {x : ℝ} : |x| < reach → ∀ v, P (circleParam x,v) = c.f (straightTubeMap b (x,v))

lemma SplitThrough.straightTube [T2Space M.X] [SecondCountableTopology M.X]
    (h : SplitThrough c a) (b) : ∃ P, StraightTube c a b P := by
  obtain ⟨Q, q, g⟩ :=
    (framed_tubes.arcTube h.supportInChart (by norm_num) (by norm_num) b).circleTube
    (r := reach) (by norm_num [reach]) (by norm_num [reach]) (by norm_num [reach])
  let spell (z : Circle × Skein.Euclidean 2) := c.f (straightTubeMap b (angularCoordinate z.1, z.2))
  classical
  let P (z : Circle × Skein.Euclidean 2) :=
    if z.1 ∈ closedArc reach then spell z else Q z
  have germ (s : Circle) : Q =ᶠ[𝓝 (s, 0)] P := by
    by_cases m : s ∈ closedArc reach
    · obtain ⟨x, k, rfl⟩ := m
      apply (show LocalDiffeoAt LocalCrossings.CylinderModel SolidTorusChart wrapCylinder
          (x, 0) from wrapCylinder_pos.regular _).lift
      have hx := abs_le.mpr k
      have r1 : |x| < 1 := hx.trans_lt (by norm_num [reach])
      have ct : Continuous (fun z : ℝ × Skein.Euclidean 2 => |z.1|) :=
        continuous_fst.abs
      filter_upwards [g x hx, ct.continuousAt.eventually (eventually_lt_nhds r1)]
        with y e r
      unfold P; split
      · change _ = c.f (straightTubeMap b (angularCoordinate (circleParam y.1), y.2))
        rw [angularCoordinate_circleParam r.le]; exact e.symm
      rfl
    filter_upwards [continuous_fst.continuousAt
      ((compact_closedArc reach).isClosed.isOpen_compl.mem_nhds m)]
      with y n using (ite_eq_right n).symm

  have pos (s) : Manifold.Orientation.PreservesOrientationAt solidTorusWindingNumber o P (s, 0) :=
    (q.pos s).germ (germ s)
  have cq : core Q = core P := funext fun s => (germ s).eq_of_nhds
  refine ⟨P, ⟨pos, cq ▸ q.embeddedCircle, fun z => ?_⟩, ?_⟩
  · rw [(LocalDiffeoAt.smoothAt (pos z).regular).normalVelocity_eq, d_congr (germ z).symm,
      ← (LocalDiffeoAt.smoothAt (q.pos z).regular).normalVelocity_eq, q.agrees_on_core, cq]
  · intro x hx v
    rw [show P (circleParam x, v) = spell (circleParam x, v) from ite_eq_left ⟨x, abs_le.mp hx.le,
          rfl⟩]
    unfold spell
    rw [angularCoordinate_circleParam (hx.le.trans (by norm_num [reach]))]

variable {b : Bool} {P : SolidTorusChart.X → M.X}

lemma cut_reach : LocalCrossings.cut < reach := by norm_num [LocalCrossings.cut, reach]

namespace StraightTube
variable (p : StraightTube c a b P)
include p

lemma core_eq [T2Space M.X] : range (core P) = entryComponent c a b :=
  p.embeddedCircle.component ⟨circleParam (-(3/4)), (p.exact_strip (by norm_num [reach]) 0).trans
    (congrArg c.f (straightTubeMap_core ..))⟩

lemma tube_apply {x : ℝ} (m : |x| ≤ LocalCrossings.cut) (v) : P (circleParam x,v) = c.f (straightTubeMap b (x,v)) :=
  p.exact_strip (m.trans_lt cut_reach) v

lemma positive :
    ∀ z ∈ collarAndCore, Manifold.Orientation.PreservesOrientationAt solidTorusWindingNumber o P
      z := by
  rintro z (m | ⟨_,e⟩)
  · obtain ⟨x, v, k, n, rfl⟩ := closedCollar_surj m
    have r : |x| < reach := k.trans_lt cut_reach
    apply (wrapCylinder_pos.pointwise (x, v)).of_comp_right
    have d :
        Manifold.Orientation.PreservesOrientation rodDir spaceOrientation (straightTubeMap b) :=
      graphTube_pos (fun _ => smoothAt_const _)
    refine ((d.pointwise (x, v)).comp (c.pos _ (straightTube_bar _ r.le n))).germ ?_
    filter_upwards [
      (continuous_fst (X := ℝ) (Y := Skein.Euclidean 2)).abs.continuousAt.eventually (eventually_lt_nhds r)]
      with y h using (p.exact_strip h y.2).symm
  rw [show z = (z.1, 0) from Prod.ext rfl e]
  exact p.pos _

lemma only (h : SplitThrough c a) : ∀ z ∈ collarAndCore, P z ∈ a.s → z.2 = 0 := by
  rintro z (m|k) s
  · obtain ⟨x, v, k, n, rfl⟩ := closedCollar_surj m
    rw [p.tube_apply k] at s
    exact straightTube_clean b x n
      ((h.supportInChart.support_iff _ (straightTube_bar _ (k.trans cut_reach.le) n)).mp s)
  exact k.2

lemma inj (h : SplitThrough c a) : InjOn P collarAndCore := by
  intro z m w n e
  by_cases k : P z ∈ a.s
  · obtain ⟨z, v⟩ := z
    obtain ⟨w, u⟩ := w
    obtain rfl : v = 0 := p.only h _ m k
    obtain rfl : u = 0 := p.only h _ n (e ▸ k)
    exact Prod.ext (p.embeddedCircle.inj e) rfl
  have plume_of {z} (m : z ∈ collarAndCore) (k : P z ∉ a.s) : z ∈ closedCollar :=
    m.resolve_right fun m => k
      (show P z ∈ a.s by
        rw [show z = (z.1, 0) from Prod.ext rfl m.2]; exact p.embeddedCircle.mem _)
  obtain ⟨x, v, hx, hv, rfl⟩ := closedCollar_surj (plume_of m k)
  obtain ⟨y, u, hy, hu, rfl⟩ := closedCollar_surj (plume_of n (e ▸ k))
  rw [p.tube_apply hx, p.tube_apply hy] at e
  exact congrArg wrapCylinder (straightTube_inj b (c.inj
    (straightTube_bar _ (hx.trans cut_reach.le) hv)
    (straightTube_bar _ (hy.trans cut_reach.le) hu) e))

variable [T2Space M.X]

lemma support_iff_hit (h : SplitThrough c a) {z} (m : z ∈ collarAndCore)
    {u} (k : u ∈ outerBox.body) (e : P z = c.f u) :
    z.1 = circleParam (axisCoord u) := by
  rcases m with g|n
  · obtain ⟨x, v, hx, hv, rfl⟩ := closedCollar_surj g
    rw [p.tube_apply hx] at e
    rw [← c.inj (straightTube_bar _ (hx.trans cut_reach.le) hv) (outerBox_subset k) e]; rfl
  have t : core P z.1 = c.f u :=
    (congrArg P (show z = (z.1, 0) from Prod.ext rfl n.2).symm).trans e
  have s : c.f u ∈ entryComponent c a b := p.core_eq ▸ ⟨_, t⟩
  have x : |axisCoord u| ≤ cut :=
    (show |axisCoord u| ≤ 17/20 by simpa [outerBox] using k.1).trans (by norm_num [LocalCrossings.cut])
  apply p.embeddedCircle.inj
  exact t.trans ((p.tube_apply x 0).trans
    (congrArg c.f (h.bar_hit (outerBox_subset k) s))).symm

lemma exists_positive_neighborhood (h : SplitThrough c a) :
    ∃ U ∈ 𝓝ˢ collarAndCore, InjOn P U ∧ ∀ z ∈ U,
      Manifold.Orientation.PreservesOrientationAt solidTorusWindingNumber o P z ∧
      P z ∉ a.s \ entryComponent c a b ∧
      (P z ∈ c.f '' outerBox.body → z.1 ∈ openArc LocalCrossings.cut) := by
  obtain ⟨V, n, j⟩ := immersion_inj_near (A := SolidTorusChart) (B := M) compact_collarAndCore
    (fun _ m => LocalDiffeoAt.immersionAt (p.positive _ m).regular) (p.inj h)
  have good (z) (m : z ∈ collarAndCore) : P z ∉ a.s \ entryComponent c a b := by
    rintro ⟨s, r⟩
    exact r (p.core_eq ▸ ⟨z.1, congrArg P
      (show z = (z.1, 0) from Prod.ext rfl (p.only h _ m s)).symm⟩)
  have cl := (outerBox.compact_body.image_of_continuousOn
    (fun _ m => (c.regular (outerBox_subset m)).continuous.continuousWithinAt)).isClosed
  have outside (z) (m : z ∈ collarAndCore) :
      ∀ᶠ y in 𝓝 z, P y ∈ c.f '' outerBox.body → y.1 ∈ openArc cut := by
    by_cases k : P z ∈ c.f '' outerBox.body
    · obtain ⟨u, mu, e⟩ := k
      have x : |axisCoord u| < cut :=
        (show |axisCoord u| ≤ 17/20 by simpa [outerBox] using mu.1).trans_lt (by norm_num [LocalCrossings.cut])
      have a : z.1 ∈ openArc cut :=
        ⟨_, abs_lt.mp x, (p.support_iff_hit h m mu e.symm).symm⟩

      filter_upwards [continuous_fst.continuousAt ((open_openArc LocalCrossings.cut).mem_nhds a)]
        with y g _ using g
    filter_upwards [LocalDiffeoAt.continuous (p.positive _ m).regular (cl.isOpen_compl.mem_nhds k)]
      with y g e using (g e).elim
  refine ⟨V ∩ {z | Manifold.Orientation.PreservesOrientationAt solidTorusWindingNumber o P z ∧
      P z ∉ a.s \ entryComponent c a b ∧
      (P z ∈ c.f '' outerBox.body → z.1 ∈ openArc LocalCrossings.cut)},
    inter_mem n (mem_nhdsSet_iff_forall.mpr fun z m => ?_),
    j.mono inter_subset_left, fun _ k => k.2⟩
  filter_upwards [(p.positive z m).eventually,
    LocalDiffeoAt.continuous (p.positive _ m).regular ((closed_rest c a b).isOpen_compl.mem_nhds (good z m)),
    outside z m]
    with y d f g using ⟨d, f, g⟩

end StraightTube

lemma exists_adaptedRadius {U} (n : U ∈ 𝓝ˢ collarAndCore) :
    ∃ r : Circle → ℝ, (∀ z, 0 < r z) ∧ (∀ z, r z ≤ 1/10) ∧
      (∀ z, SmoothAt circleModel R r z) ∧
      (∀ x : ℝ, |x| < 17/20 → r (circleParam x) = 1/10) ∧
      MapsTo (scaleNormal r) coilBore U := by
  obtain ⟨G, o, k, g⟩ := mem_nhdsSet_iff_exists.mp n
  obtain ⟨A, B, _, ob, j, l, i⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton o
    (subset_union_right.trans k)
  obtain ⟨r, rp, s⟩ := Metric.mem_nhds_iff.mp (ob.mem_nhds (l rfl))
  obtain ⟨u, up, ul⟩ := exists_between (lt_min rp (by norm_num : (0 : ℝ) < 1/10))
  obtain ⟨ur, ut⟩ := lt_min_iff.mp ul
  let : T2Space circleModel.X := inferInstanceAs (T2Space Circle)
  let : SecondCountableTopology circleModel.X := inferInstanceAs (SecondCountableTopology Circle)
  have inside : closedArc (17/20) ⊆ openArc cut :=
    image_mono (fun _ m =>
      abs_lt.mp ((abs_le.mpr m).trans_lt (by norm_num [LocalCrossings.cut])))
  obtain ⟨f, hf, b, L, H⟩ := bump circleModel
    (open_openArc LocalCrossings.cut).isClosed_compl (compact_closedArc _).isClosed
    (disjoint_compl_left.mono_right inside)
  change Circle → ℝ at f

  let a z := u + (1/10-u) * f z
  have p (z) : 0 < a z :=
    add_pos_of_pos_of_nonneg up (mul_nonneg (sub_nonneg.mpr ut.le) (b z).1)
  have d (z) : a z ≤ 1/10 := by
    unfold a
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr ut.le) (b z).2]
  refine ⟨a, p, d, fun z => (smoothAt_const (B := R) u).add
    ((smoothAt_const (B := R) (1/10-u)).mul (hf z)), ?_, ?_⟩
  · intro x m
    have e : f (circleParam x) = 1 :=
      subset_of_mem_nhdsSet H ⟨x, abs_le.mp m.le, rfl⟩
    rw [show a _ = _ + _ * _ from rfl, e]; ring
  rintro ⟨z, v⟩ (m : ‖v‖ < 1)
  have w : ‖a z • v‖ ≤ a z := by
    rw [norm_smul, Real.norm_of_nonneg (p z).le]
    exact mul_le_of_le_one_right (p z).le m.le
  by_cases t : z ∈ openArc LocalCrossings.cut
  · exact g (k (.inl ⟨image_mono Ioo_subset_Icc_self t,
      mem_closedBall_zero_iff.mpr (w.trans (d z))⟩))
  have e : f z = 0 := subset_of_mem_nhdsSet L t
  have az : a z = u := by simp [a,e]
  exact g (i ⟨j trivial, s (mem_ball_zero_iff.mpr (w.trans_lt (az.trans_lt ur)))⟩)

lemma SplitThrough.exists_coil_embedding [T2Space M.X] [SecondCountableTopology M.X]
    (h : SplitThrough c a) (b) : ∃ t, AttachesCoil c a b t := by
  obtain ⟨P, p⟩ := h.straightTube b
  obtain ⟨U, n, j, v⟩ := p.exists_positive_neighborhood h
  obtain ⟨r, rp, d, s, l, i⟩ := exists_adaptedRadius n
  let t : CoilEmbedding o := ⟨P ∘ scaleNormal r,
    fun m => ((scaleNormal_pos rp s).pointwise _).comp (v _ (i m)).1,
    j.comp (scaleNormal_left rp).injective.injOn i⟩
  have z (x) : scaleNormal r (x, 0) = (x, 0) := Prod.ext rfl (smul_zero _)
  have k : core t.f = core P := funext fun x => congrArg P (z x)
  refine ⟨t, ?_, k.symm ▸ p.core_eq, Set.disjoint_left.mpr ?_, ?_⟩
  · intro u m y hy
    have x := ((mem_outerBoxInterior _).mp m).1
    constructor
    · intro e
      change c.f u = P (scaleNormal r y) at e
      obtain ⟨x', xm, xt⟩ := (v _ (i hy)).2.2 ⟨u, outerBox.interior_sub m, e⟩
      obtain ⟨y, w⟩ := y
      obtain rfl : circleParam x' = y := xt
      have q := (abs_lt.mpr xm).le
      have bnd : ‖r (circleParam x') • w‖ ≤ 1/10 := by
        rw [norm_smul, Real.norm_of_nonneg (rp _).le]
        exact (mul_le_of_le_one_right (rp _).le
          (show ‖w‖ < 1 from hy).le).trans (d _)

      have he := c.inj (outerBox_interior_subset m) (straightTube_bar b (q.trans cut_reach.le) bnd)
        (e.trans (p.tube_apply q _))
      obtain rfl : axisCoord u = x' := congrArg axisCoord he
      rw [l _ x] at he
      exact (congrArg (toCoil b) he).trans (toCoil_rescaleTube ..)
    · rintro rfl
      change c.f u = P (circleParam (axisCoord u), r (circleParam (axisCoord u)) • gauge b u)
      rw [l _ x, p.tube_apply (x.le.trans (by norm_num [LocalCrossings.cut]))]
      exact congrArg c.f (rescaleTube_gauge ..).symm
  · rintro _ ⟨y, m, rfl⟩
    exact (v _ (i m)).2.1
  · intro x
    have th : SmoothAt SolidTorusChart M P (scaleNormal r (x, 0)) := by
      rw [z]; exact LocalDiffeoAt.smoothAt (p.pos x).regular
    refine ⟨_, rp x, ?_⟩
    rw [k, ← p.agrees_on_core, (LocalDiffeoAt.smoothAt (p.pos x).regular).normalVelocity_eq,
        ← map_smul]
    erw [th.d_comp (scaleNormal_smoothAt s _),
      ContinuousLinearMap.comp_apply, scaleNormal_core (s x), z]
    exact congrArg _ (Prod.ext (smul_zero _).symm rfl)

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
