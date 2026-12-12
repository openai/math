import OAI.Geometry.ExoticSphere.Pages.ReducingSmoothing
import OAI.Geometry.ExoticSphere.Western.CheckerboardBraids

/-!
Smoothing a braid either preserves its connection data or produces a slice with fewer through
strands.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.Checkerboard
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts PageFibration Diagram
  Pages.StackResolution
open scoped ContDiff _root_.Topology

variable {M : PageCharts} {lab : ClassMultiplicity} {b : ColoredReturns M lab}

private abbrev between := Ioo (0 : ℝ) 1

private abbrev middle := Ioo (-(1/2) : ℝ) (1/2)

private lemma middle_subset_interior : middle ⊆ interior core := by
  rw [interior_Icc]
  exact Ioo_subset_Ioo (by norm_num) (by norm_num)

def pointAtPhase (M : PageCharts) (y : Circle) (t : ℝ) : ℂ :=
  M.centralAnnulus (y, invFun ramp t)

private lemma ramp_invFun {t} (m : t ∈ between) : ramp (invFun ramp t) = t :=
  smoothRamp_ramp.right_inv (Ioo_subset_Icc_self m)

private lemma unramp_core {t} (m : t ∈ between) : invFun ramp t ∈ core :=
  interior_subset (middle_subset_interior (smoothRamp_ramp.central (by rwa [ramp_invFun m])))

private lemma unramp_pos {t} (m : t ∈ between) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation (invFun ramp) t := by
  rw [← ramp_invFun m]
  have p := Manifold.Orientation.positiveAt_real (.of_forall fun _ => ramp_smooth.contDiffAt)
    (ramp_deriv (smoothRamp_ramp.central (by rwa [ramp_invFun m])))
  apply p.of_comp_right
  apply ((Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.realOrientation).pointwise _).germ
  have mem : ramp (invFun ramp t) ∈ between := by rwa [ramp_invFun m]
  filter_upwards [ramp_smooth.continuous.continuousAt (isOpen_Ioo.mem_nhds mem)] with y hy
  exact (smoothRamp_ramp.left_inv hy).symm

def view (M : PageCharts) (i : CrossingPoint) (z : Base) : ℂ :=
  pointAtPhase M (i.angle (z.1+i.time) z.2) (z.1+i.time)

lemma view_mid (i : CrossingPoint) : view M i 0 = pointAtPhase M (spin i.center) i.time := by
  simp [view, i.angle_mid]

lemma view_pos (M : PageCharts) (i : CrossingPoint) (m : i.time ∈ between)
    (g : 0 < i.halfVelocityGap) :
    Manifold.Orientation.PreservesOrientationAt planeOrientation
      Manifold.Orientation.complexOrientation (view M i) (0 : Base) := by
  let f := fun x => x + i.time
  have ft :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation f :=
    Manifold.Orientation.positive_real (contDiff_id.add contDiff_const) (by intro; simp [f])
  have h0 : f 0 ∈ between := by simpa [f]
  have x := (ft.pointwise 0).comp (unramp_pos h0)
  let L : Base → ℝ := fun z =>
    i.center + i.meanVelocity*(z.1+i.time-i.time) - i.halfVelocityGap*z.2
  have sm : SmoothAt (R.prod R) R L (0, 0) :=
    ((smoothAt_const _).add ((smoothAt_const _).mul
      ((smoothAt_fst.add (smoothAt_const _)).sub (smoothAt_const _)))).sub
      ((smoothAt_const _).mul smoothAt_snd)
  have y :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation.neg (fun y => L (0, y)) :=
    Manifold.Orientation.negative_real (by unfold L; dsimp; fun_prop)
      (by simpa [L, deriv_const_mul_field] using g)
  have p := Manifold.Orientation.positiveAt_skew_right sm x ((y.pointwise _).negL)
  rw [Manifold.Orientation.rightFirst_neg_right] at p
  have q :=
    p.comp ((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.realOrientation).prod spin_positive |>.pointwise _)
  have s :=
    q.comp ((Manifold.Orientation.positive_swap_tail_head Manifold.Orientation.realOrientation
          Manifold.Orientation.circleOrientation).pointwise _)
  exact s.comp (M.centralAnnulus_oriented _ (core_subset_belt (unramp_core h0)))

/-- Exterior corrections. Disjoint from every pass. -/
structure DisjointPeripherals (b : ColoredReturns M lab) (g h : Set ℂ) : Prop where
  apart : Disjoint (g ∪ h) b.returnRegion
  disj : Disjoint g h

lemma DisjointPeripherals.off {g h} (o : DisjointPeripherals b g h) {s} (hs : s ∈ core) (y) :
    M.centralAnnulus (y, s) ∉ g ∪ h :=
  fun m => disjoint_left.mp o.apart m (.inr ⟨_, ⟨trivial, hs⟩, rfl⟩)

def pick (q : Bool) (g h : Set ℂ) := if q then g else h

namespace Braid
variable (p : Braid b)

abbrev crossings := p.redCurves ∩ p.blueCurves

structure CrossingCharts where
  crossingPoint : p.crossings → CrossingPoint
  transverseCrossing (i) : TransverseCrossing p.red p.blue (crossingPoint i)
  center (i) : view M (crossingPoint i) 0 = i.val

private lemma middle_both {y t} (ht : t ∈ Icc (0 : ℝ) 1)
    (m : y ∈ p.red.angles t ∩ p.blue.angles t) : t ∈ between := by
  refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
  · rintro rfl; exact disjoint_left.mp p.pair.inlet_disjoint m.1 m.2
  · rintro rfl; exact disjoint_left.mp p.pair.outlet_disjoint m.1 m.2

lemma crossingCharts_exists {A} (a : 0 ≤ A) (f : p.SpeedGap A) : Nonempty p.CrossingCharts := by
  have (k : p.crossings) : ∃ i, TransverseCrossing p.red p.blue i ∧ view M i 0 = k.val := by
    have hc := p.overlap_core k.property
    obtain ⟨y, e⟩ :=
      M.centralAnnulus_reach (p.redCurves_clean.sub k.property.1) (core_subset_belt hc)
    have my := (p.redCurves_node hc y).mp (e.symm ▸ k.property.1)
    have ny := (p.blueCurves_node hc y).mp (e.symm ▸ k.property.2)
    have m := p.middle_both (smoothRamp_ramp.bounded _) ⟨my, ny⟩
    obtain ⟨j, rfl⟩ := my
    obtain ⟨l, eq⟩ := ny
    obtain ⟨i, d, r, y⟩ := exists_transverseCrossing m eq.symm (by linarith [f j l])
    exact ⟨i, d, by rw [view_mid, y, r, pointAtPhase, smoothRamp_ramp.left_inv m]; exact e⟩
  choose site hd he using this
  exact ⟨site, hd, he⟩

namespace CrossingCharts
variable {p} (d : p.CrossingCharts)

def chart (i) := view M (d.crossingPoint i)

lemma crossingFamily : CrossingFamily p.red p.blue d.crossingPoint := by
  refine ⟨d.transverseCrossing, ?_, ?_⟩
  · intro t ht y my
    have m := p.middle_both ht my
    have k : pointAtPhase M y t ∈ p.crossings := by
      simp only [crossings, pointAtPhase, mem_inter_iff, p.redCurves_node (unramp_core m),
          p.blueCurves_node (unramp_core m),
        ramp_invFun m]
      exact my
    let i : p.crossings := ⟨_, k⟩
    have r :
        pointAtPhase M (spin (d.crossingPoint i).center) (d.crossingPoint i).time =
          pointAtPhase M y t :=
      (view_mid _).symm.trans (d.center i)
    obtain ⟨a, b⟩ :=
      Prod.mk.inj (M.centralAnnulus_inj (core_subset_belt
            (unramp_core (d.transverseCrossing i).interior))
      (core_subset_belt (unramp_core m)) r)
    exact ⟨i, (ramp_invFun (d.transverseCrossing i).interior).symm.trans
      ((congrArg ramp b).trans (ramp_invFun m)), a⟩
  · intro i j t y
    apply Subtype.ext
    rw [← d.center i, ← d.center j, view_mid, view_mid, t, y]

lemma local_diagonals {g h} (o : DisjointPeripherals b g h) (i) :
    ∀ᶠ z in 𝓝 (0 : Base),
      (d.chart i z ∈ p.redCurves ∪ g ↔ z.2 = -z.1) ∧
      (d.chart i z ∈ p.blueCurves ∪ h ↔ z.2 = z.1) := by
  obtain ⟨r, iso, (rp : 0 < r)⟩ := (((d.transverseCrossing i).eventually_isolates).and
    self_mem_nhdsWithin).exists
  have sm : Icc (-r) r ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr rp) rp
  filter_upwards [prod_mem_nhds sm sm] with z hz
  have is := iso (z.1+(d.crossingPoint i).time) (by simpa using abs_le.mpr hz.1)
  have c := unramp_core is.middle
  have ne := o.off c ((d.crossingPoint i).angle (z.1+(d.crossingPoint i).time) z.2)
  simp only [mem_union, not_or] at ne
  simp only [chart, view, pointAtPhase, mem_union, p.redCurves_node c, p.blueCurves_node c,
      ramp_invFun is.middle,
    is.redAxis _ (abs_le.mpr hz.2), is.blueAxis _ (abs_le.mpr hz.2),
    ne, or_false, add_sub_cancel_right, and_self]

lemma pos (i) :
    Manifold.Orientation.PreservesOrientationAt planeOrientation
      Manifold.Orientation.complexOrientation (d.chart i) (0 : Base) :=
  view_pos M _ (d.transverseCrossing i).interior (d.transverseCrossing i).positive

lemma orientedCrossings {g h} (o : DisjointPeripherals b g h) (q : Bool) :
    Diagram.CrossingCharts Manifold.Orientation.complexOrientation
    (pick q (p.redCurves ∪ g) (p.blueCurves ∪ h))
    (pick q (p.blueCurves ∪ h) (p.redCurves ∪ g)) (fun _ => q) d.chart := by
  have inter : (p.redCurves ∪ g) ∩ (p.blueCurves ∪ h) ⊆ p.crossings := by
    rintro x ⟨a|a,c|c⟩
    · exact ⟨a, c⟩
    · exact (disjoint_left.mp o.apart (.inr c) (p.redCurves_sub a)).elim
    · exact (disjoint_left.mp o.apart (.inl a) (p.blueCurves_sub c)).elim
    · exact (disjoint_left.mp o.disj a c).elim
  refine ⟨?_, ?_, d.pos, ?_, ?_⟩
  · exact fun i j e => Subtype.ext ((d.center i).symm.trans (e.trans (d.center j)))
  · intro y m
    have u : y ∈ p.crossings := by cases q; exact inter ⟨m.2,m.1⟩; exact inter m
    exact ⟨⟨y, u⟩, d.center _⟩
  · intro i; filter_upwards [d.local_diagonals o i] with _ t
    cases q; exact t.2; exact t.1
  · intro i; filter_upwards [d.local_diagonals o i] with _ t
    cases q; exact t.1; exact t.2

include d in
lemma finite : Finite p.crossings := by
  have apart (i : p.crossings) : ∀ᶠ y in 𝓝 i.val, y ∈ p.crossings → y = i.val := by
    rw [← d.center i]
    apply LocalDiffeoAt.lift (d.pos i).regular
    have o : DisjointPeripherals b ∅ ∅ := ⟨by simp, by simp⟩
    filter_upwards [d.local_diagonals o i] with z t
    change ℝ × ℝ at z
    intro m
    apply congrArg (d.chart i)
    have := t.1.mp (.inl m.1)
    have := t.2.mp (.inl m.2)
    ext <;> simp <;> linarith
  have c := p.redCurves_clean.compact.inter_right p.blueCurves_clean.closed
  refine (c.finite (isDiscrete_iff_nhdsWithin.mpr fun x hx => ?_))
  refine le_antisymm (le_pure_iff.mpr ?_) (pure_le_nhdsWithin hx)
  exact eventually_nhdsWithin_iff.mpr (apart ⟨x, hx⟩)

abbrev SeparatedBoxes (r : ℝ) := CrossingBoxes p.red p.blue d.crossingPoint (2*r)

lemma eventually_separated : ∀ᶠ r in 𝓝[>] (0 : ℝ), d.SeparatedBoxes r := by
  have := d.finite
  have ct : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have w : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝 (2*0)) :=
      (continuous_const.mul continuous_id').continuousAt.continuousWithinAt
    rw [mul_zero] at w
    exact ⟨w, mem_of_superset self_mem_nhdsWithin fun _ h =>
      mul_pos (by norm_num : (0:ℝ) < 2) h⟩
  exact ct.eventually d.crossingFamily.eventually_crossingBoxes

variable {d : p.CrossingCharts} {r : ℝ}

abbrev IsResolution (d : p.CrossingCharts) (g h : Set ℂ) (q : Bool) :=
  Smoothing 3 (pick q (p.redCurves ∪ g) (p.blueCurves ∪ h)) (pick q (p.blueCurves ∪ h)
      (p.redCurves ∪ g))
    (fun _ => q) d.chart

private lemma window_core (good : d.SeparatedBoxes r)
    {x : ℂ} (mx : x ∈ ⋃ i, d.chart i '' window r) :
    ∃ s ∈ core, ∃ y, M.centralAnnulus (y, s) = x ∧
      ∃ i, y ∈ (d.crossingPoint i).box (2*r/2) (ramp s) := by
  obtain ⟨i, z, m, rfl⟩ := mem_iUnion.mp mx
  have h : |z.1 + (d.crossingPoint i).time - (d.crossingPoint i).time| ≤ 2*r/2 := by
    simpa using (abs_lt.mpr m.1).le
  have v := (good.isolates i _ (h.trans (by linarith [good.pos]))).middle
  refine ⟨_, unramp_core v, _, rfl, i, ?_⟩
  rw [ramp_invFun v]
  exact ⟨h, z.2, by simpa using (abs_lt.mpr m.2).le, rfl⟩

variable {g h : Set ℂ} {q : Bool} {dimple : ℝ → ℝ} {j : p.crossings → Fin 3} {θ : Set ℂ}

private lemma outside (f : d.IsResolution g h q r dimple j θ)
    {x} (n : x ∉ ⋃ i, d.chart i '' window r) :
    x ∈ θ ↔ x ∈ (p.redCurves ∪ p.blueCurves) ∪ (g ∪ h) := by
  rw [f.outside x n]
  cases q <;> simp [pick] <;> tauto

open Classical in
def slice (p : Braid b) (θ : Set ℂ) (s : ℝ) : Set Circle :=
  if s ∈ core then {y | M.centralAnnulus (y,s) ∈ θ}
  else p.red.angles (ramp s) ∪ p.blue.angles (ramp s)

lemma on_core {s} (hs : s ∈ core) (y) :
    y ∈ slice p θ s ↔ M.centralAnnulus (y,s) ∈ θ := by simp [slice,hs]

private lemma in_square (f : d.IsResolution g h q r dimple j θ) (good : d.SeparatedBoxes r)
    (i : p.crossings) {s u} (hit : |ramp s - (d.crossingPoint i).time| ≤ 2*r)
    (hu : |u| ≤ 2*r) :
    (d.crossingPoint i).angle (ramp s) u ∈ slice p θ s ↔
      if j i = smoothingIndex q then |u| = dimple (ramp s - (d.crossingPoint i).time)
      else |ramp s - (d.crossingPoint i).time| = dimple u := by
  have m := (good.isolates i _ hit).middle
  rw [on_core (interior_subset (middle_subset_interior (smoothRamp_ramp.central m)))]
  have e := f.inside i (ramp s - (d.crossingPoint i).time, u) ⟨abs_le.mp hit, abs_le.mp hu⟩
  simp only [chart, view, pointAtPhase, planarStencil, ite_eq_right (f.resolved i), sub_add_cancel,
    smoothRamp_ramp.left_inv m] at e
  exact e

lemma localSmoothing (o : DisjointPeripherals b g h) (f : d.IsResolution g h q r dimple j θ)
    (good : d.SeparatedBoxes r) :
    LocalSmoothing p.red p.blue d.crossingPoint (2*r) ramp (fun i => j i ≠ smoothingIndex q)
      (slice p θ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s y away
    by_cases c : s ∈ core
    · have n : M.centralAnnulus (y, s) ∉ ⋃ i, d.chart i '' window r := by
        intro m
        obtain ⟨t, k, z, e, i, box⟩ := window_core good m
        obtain ⟨rfl, rfl⟩ :=
          Prod.mk.inj (M.centralAnnulus_inj (core_subset_belt k) (core_subset_belt c) e)
        exact away i box
      rw [on_core c, outside f n, mem_union, or_iff_left (o.off c y), mem_union,
        p.redCurves_node c, p.blueCurves_node c, mem_union]
    simp [slice, c]
  · intro i through
    have eq : j i = smoothingIndex q := not_not.mp through
    have sm : ContDiff ℝ ∞ dimple :=
      contDiff_iff_contDiffAt.mpr fun x =>
        contMDiffAt_iff_contDiffAt.mp (mem_of_mem_nhds (f.round.smooth x))
    refine ⟨_, sm.comp (ramp_smooth.sub (contDiff_const (c := (d.crossingPoint i).time))), ?_⟩
    intro s hit
    dsimp
    refine ⟨f.round.pos _, ?_, ?_⟩
    · rcases lt_or_ge |ramp s - (d.crossingPoint i).time| r with v|v
      · linarith [f.round.small _ v, f.pos_radius]
      · rwa [f.round.collar _ (by linarith [f.pos_radius])]
    · intro y hy
      rw [in_square f good i hit hy, ite_eq_left eq, abs_eq (f.round.pos _).le]
  · intro i lost s e
    apply disjoint_left.mpr
    rintro _ m ⟨hit, u, hu, rfl⟩
    rw [in_square f good i hit hu, ite_eq_right lost, e, sub_self, abs_zero] at m
    exact (f.round.pos u).ne m

lemma connection_of_preservation (o : DisjointPeripherals b g h) (sub : g ∪ h ⊆ puncturedPlane 3)
    (f : d.IsResolution g h q r dimple j θ) (good : d.SeparatedBoxes r)
    (all : ∀ i, j i = smoothingIndex q) :
    ∃ C, b.Connects p.displacement C ∧ θ = b.close C ∪ (g ∪ h) := by
  have := d.finite
  have conn := p.connect_of_localSmoothing good (localSmoothing o f good) (fun i ne => ne (all i))
  refine ⟨slice p θ, conn, ?_⟩
  ext x
  by_cases hx : x ∈ puncturedPlane 3
  · by_cases c : M.height x ∈ core
    · obtain ⟨y, e⟩ := M.centralAnnulus_reach hx (core_subset_belt c)
      rw [← e, mem_union, or_iff_left (o.off c y), ColoredReturns.close,
        b.bicoloring.toReturnSystem.node_iff (conn.matchesEnds b.tips) M c, on_core c]
    have n : x ∉ ⋃ i, d.chart i '' window r := by
      intro m
      obtain ⟨s, k, y, rfl, -⟩ := window_core good m
      apply c; rwa [M.centralAnnulus_height _ (core_subset_belt k)]
    rw [outside f n, mem_union, p.far_close c (slice p θ)]; rfl
  exact iff_of_false (fun m => hx (f.planar.sub m))
    (fun m => hx (union_subset (b.clean_close conn).sub sub m))

lemma exists_smaller_slice (o : DisjointPeripherals b g h)
    (f : d.IsResolution g h q r dimple j θ) (good : d.SeparatedBoxes r)
    (lost : ∃ i, j i ≠ smoothingIndex q) :
    ∃ s ∈ middle, ∃ F : Set Circle,
      (∀ y, M.centralAnnulus (y, s) ∈ θ ↔ y ∈ F) ∧
      F.Finite ∧ F.ncard < b.endpoints.ncard ∧
      ∀ y ∈ F, ∃ a : ℝ → ℝ,
        ContDiff ℝ ∞ a ∧ spin (a s) = y ∧
        ∀ᶠ x in 𝓝 s, M.centralAnnulus (spin (a x), x) ∈ θ := by
  have := d.finite
  obtain ⟨s, m, fin, num, lift⟩ := (localSmoothing o f good).narrower good smoothRamp_ramp lost
  rw [b.two_add_blueCount] at num
  refine ⟨s, m, slice p θ s, fun y => (on_core (interior_subset (middle_subset_interior m)) y).symm,
      fin, num, ?_⟩
  intro y my
  obtain ⟨a, sm, eq, near⟩ := lift y my
  refine ⟨a, sm, eq, ?_⟩
  filter_upwards [near, mem_interior_iff_mem_nhds.mp (middle_subset_interior m)] with x a c
  exact (on_core c _).mp a

end CrossingCharts
end Braid
end Western.Checkerboard

end

end OAI.Geometry.ExoticSphere
