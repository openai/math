import OAI.Geometry.ExoticSphere.Sweep.CriticalPointCharts
import OAI.Geometry.Skein.CylinderReflection
import OAI.Geometry.Skein.FramedInsertion.DisjointSlots
import OAI.Geometry.Skein.FramedInsertion.MovingSlots

/-!
Thicken the planar charts at critical zeros to oriented boxes in the graph movie.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
  Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

abbrev zeroPoint : DiskCylinders.Box.X :=
  (⟨(0 : Plane), Metric.mem_ball_self (x := (0 : Plane)) zero_lt_one⟩, 0)

lemma preconn : IsPreconnected (univ : Set DiskCylinders.Box.X) := by
  have := isPreconnected_iff_preconnectedSpace.mp
    (convex_ball (0 : Plane) 1).isPreconnected
  have := isPreconnected_iff_preconnectedSpace.mp
    (convex_Ioo (-1 : ℝ) 1).isPreconnected
  exact @isPreconnected_univ (↥(Metric.ball (0 : Plane) 1) × ↥(Ioo (-1 : ℝ) 1)) _ _

lemma differential_pair (z v : ℝ × ℝ) : MapsTangent Grid z v Sheet pair (pair v) :=
  ((mapsTangent_id Grid z v).fst.pack (mapsTangent_id Grid z v).snd)

lemma pair_here (z : ℝ × ℝ) : LocalDiffeoAt Grid Sheet pair z :=
  (differential_pair z 0).smoothAt.localDiffeoAt_inj (fun _ _ e => pair.injective
    ((differential_pair z _).deriv_eq.symm.trans (e.trans (differential_pair z _).deriv_eq))) rfl

lemma pair_symm (x : Plane) : LocalDiffeoAt Sheet Grid pair.symm x := by
  obtain ⟨z, rfl⟩ := pair.surjective x
  exact (pair_here z).of_left (.of_forall pair.symm_apply_apply)

abbrev openMap (b : Bool) (x : PortCoordinates) : ClosedBox.X :=
  ((flipDepth b x.2, x.1 0), x.1 1)

lemma ft_zero (b : Bool) : flipDepth b 0 = 0 := by cases b; rfl; exact neg_zero

lemma openMap_zero (b : Bool) :
    openMap b 0 = ((0, 0), 0) := Prod.ext (Prod.ext (ft_zero b) rfl) rfl

lemma openMap_here (b : Bool) (x : PortCoordinates) :
    LocalDiffeoAt PortSpace ClosedBox (openMap b) x := by
  let f := Prod.map (pair.symm : Plane → ℝ × ℝ) (flipDepth b)
  let g (z : ClosedBox.X) : ClosedBox.X := ((z.2, z.1.1), z.1.2)
  have n z v : MapsTangent ClosedBox z v ClosedBox g (g v) :=
    let a := mapsTangent_id ClosedBox z v
    (a.snd.pair a.fst.fst).pair a.fst.snd
  have gi : Injective g :=
    fun _ _ e => Prod.ext (Prod.ext (congrArg Prod.snd (congrArg Prod.fst e)) (congrArg (Prod.snd : ClosedBox.X → ℝ) e))
      (congrArg Prod.fst (congrArg Prod.fst e))
  have h : LocalDiffeoAt ClosedBox ClosedBox g (f x) :=
    (n _ ((0, 0), 0)).smoothAt.localDiffeoAt_inj (fun _ _ e =>
      gi (((n _ _).deriv_eq.symm.trans e).trans (n _ _).deriv_eq)) rfl
  exact h.comp ((pair_symm x.1).prod (flipDepth_localDiffeoAt b x.2))

lemma openMap_inj (b : Bool) : Injective (openMap b) := by
  intro x y e
  refine Prod.ext (pair.symm.injective (Prod.ext (congrArg Prod.snd (congrArg Prod.fst e))
    (congrArg (Prod.snd : ClosedBox.X → ℝ) e))) ?_
  have k : flipDepth b x.2 = flipDepth b y.2 := congrArg Prod.fst (congrArg Prod.fst e)
  cases b
  · exact k
  · exact neg_inj.mp k

lemma cap_coord {x : Plane} (h : x ∈ cap) (i) : x i ∈ bar :=
  abs_le.mp ((PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.mp h))

lemma cap_wall {x : Plane} (h : ‖x‖ = 1) (e : x 1 = 0) : Wall (x 0) := by
  have k := EuclideanSpace.norm_sq_eq x
  rw [h, Fin.sum_univ_two, e, norm_zero, Real.norm_eq_abs, sq_abs] at k
  have : (x 0)^2 = (1:ℝ)^2 := by linarith
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp this).symm

lemma ft_bar (b) {u} (h : u ∈ bar) : flipDepth b u ∈ bar := by
  cases b
  · exact h
  · exact ⟨neg_le_neg h.2, neg_le.mp h.1⟩

lemma ft_wall (b) {u} (h : Wall u) : Wall (flipDepth b u) := by
  cases b
  · exact h
  · rcases h with rfl|rfl
    · exact .inr (neg_neg _)
    · exact .inl rfl

lemma openMap_fit (b) : MapsTo (openMap b) K cube :=
  fun _ h => ⟨⟨ft_bar b h.2, cap_coord h.1 0⟩, cap_coord h.1 1⟩

variable {k : ℕ} {A : OpenManifold k} {Y : Manifold.Collars.OrientedManifold 2}
  {D : GraphFamily A Y.toOpenManifold} {p : A.X}

namespace GraphFamily

abbrev graphChartMap (l : D.ChartData p) (b : Bool) : CylinderMap A.X Y.cylinder :=
  fun q => l.send q ∘ openMap b

lemma graphChartMap_smoothAt (l : D.ChartData p) (b) {q} (h : l.Small q) {z} (hz : z ∈ K) :
    SmoothAt (A.prod PortSpace) (Inner Y.cylinder) (uncurry (graphChartMap l b)) (q, z) :=
  (l.smoothAt h (openMap_fit b hz)).comp (A := A.prod PortSpace)
    (B := A.prod ClosedBox) (x := (q, z)) (f := fun a => (a.1, openMap b a.2))
    (smoothAt_fst.pair ((openMap_here b z).smoothAt.comp (A := A.prod PortSpace)
      (B := PortSpace) (x := (q, z)) (f := Prod.snd) smoothAt_snd))

lemma graphChartMap_here (l : D.ChartData p) (b) {q} (h : l.Small q) {z} (hz : z ∈ K) :
    LocalDiffeoAt PortSpace (Inner Y.cylinder) (graphChartMap l b q) z :=
  (l.here h (openMap_fit b hz)).comp (openMap_here b z)

lemma fitted_here (l : D.ChartData p) (b) {q} (h : l.Small q) (x) :
    LocalDiffeoAt DiskCylinders.Box (Inner Y.cylinder) (fitted (graphChartMap l b) q) x :=
  (graphChartMap_here l b h (interiorCoords_mem x)).comp (interiorCoords_localDiffeoAt x)

lemma graphChartMap_orient (l : D.ChartData p) :
    ∃ b u, u ∈ 𝓝 p ∧ ∀ s ⊆ u, EmbedsCylinder A s (graphChartMap l b) := by
  let P b :=
    Manifold.Orientation.PreservesOrientationAt Manifold.Collars.planeCylinder.inside.orientation
      Y.cylinder.inside.orientation (fitted (graphChartMap l b) p) zeroPoint
  obtain ⟨b, hb⟩ : ∃ b, P b := by
    rcases choose_pos Manifold.Collars.planeCylinder.inside.orientation Y.cylinder.inside.orientation
      (fitted_here l false l.safe zeroPoint) with h|h
    · exact ⟨false, h⟩
    · refine ⟨true, (Cylinder.flip_positive.pointwise zeroPoint).comp
        (w := Y.cylinder.inside.orientation) (g := fitted (graphChartMap l false) p) ?_⟩
      have m : Cylinder.flipBand Manifold.Collars.planeDisk zeroPoint = zeroPoint :=
        Prod.ext rfl (Subtype.ext neg_zero)
      rw [m]
      exact h.negL
  have sf : SmoothAt (A.prod DiskCylinders.Box) (Inner Y.cylinder)
      (uncurry (fitted (graphChartMap l b))) (p, zeroPoint) :=
    (graphChartMap_smoothAt l b l.safe (interiorCoords_mem zeroPoint)).comp (A := A.prod DiskCylinders.Box)
      (B := A.prod PortSpace) (x := (p, zeroPoint)) (f := fun a => (a.1, interiorCoords a.2))
      (smoothAt_fst.pair ((interiorCoords_localDiffeoAt zeroPoint).smoothAt.comp (A := A.prod DiskCylinders.Box)
        (B := DiskCylinders.Box) (x := (p, zeroPoint)) (f := Prod.snd) smoothAt_snd))
  have st :=
    Manifold.Orientation.stable_positiveAt (P :=
        A) Manifold.Collars.planeCylinder.inside.orientation Y.cylinder.inside.orientation
    (fitted (graphChartMap l b)) (fun _ => zeroPoint) sf.atPoint contMDiffAt_const
    (fitted_here l b l.safe zeroPoint)
  refine ⟨b, _, l.near_small.and st, fun s hs => ⟨?_, ?_, ?_⟩⟩
  · intro q hq z hz
    exact ⟨hq, (graphChartMap_smoothAt l b (hs hq).1 hz).smoothGermWithin,
        graphChartMap_here l b (hs hq).1 hz⟩
  · intro q hq _ hz _ hz' e
    exact openMap_inj b (l.inj (hs hq).1 (openMap_fit b hz) (openMap_fit b hz') e)
  · intro q hq
    have hr := fitted_here l b (hs hq).1
    have hp := ((hs hq).2 (hr zeroPoint)).mpr hb
    exact Manifold.Orientation.positive_of fun x => hp.extend preconn (fun z _ => hr z) trivial
      trivial

open Classical in
def levelFrame {m : ℕ} (T : OpenManifold m) (f : T.X → Plane) : Frame T :=
  fun x => if f x = 0 then derivAt T Sheet f x else 0

lemma levelFrame_off {m : ℕ} {T : OpenManifold m} {f : T.X → Plane} {x}
    (h : f x ≠ 0) : levelFrame T f x = 0 := ite_eq_right h

lemma levelFrame_on {m : ℕ} {T : OpenManifold m} {f : T.X → Plane} {x}
    (h : f x = 0) : levelFrame T f x = derivAt T Sheet f x := ite_eq_left h

lemma levelFrame_back {m n : ℕ} {T : OpenManifold m} {U : OpenManifold n} {f : T.X → Plane}
    {g : U.X → T.X} {x} (hg : SmoothAt U T g x) (hf : SmoothAt T Sheet f (g x)) :
    pullFrame U g (levelFrame T f) x = levelFrame U (f ∘ g) x := by
  by_cases k : (f ∘ g) x = 0
  · rw [levelFrame_on k, pullFrame_eq, levelFrame_on (show f (g x) = 0 from k), hf.d_comp hg]
  · rw [levelFrame_off k]
    exact blank_pullFrame (levelFrame_off k)

lemma levelFrame_germ {m : ℕ} {T : OpenManifold m} {f g : T.X → Plane} {x}
    (e : f =ᶠ[𝓝 x] g) : levelFrame T f x = levelFrame T g x := by
  unfold levelFrame
  rw [e.eq_of_nhds, d_congr e]

lemma graphLevelFrame (g : FramedInsertion.Graph Y.toOpenManifold) :
    g.frame = levelFrame (Spacetime Y.toOpenManifold) g.definingMap := by
  funext x
  by_cases h : g.Hit x
  · rw [g.jet h, levelFrame_on ((g.definingMap_zero _).mpr h)]; rfl
  · rw [g.off h, levelFrame_off (mt (g.definingMap_zero _).mp h)]

lemma sliceLevelFrame (q : A.X) :
    D.slice q = levelFrame (Inner Y.cylinder) (D.slicePhase q) := by
  unfold slice Graph.slice
  rw [graphLevelFrame]
  exact funext fun x => levelFrame_back (smoothAt_id.pair (smoothAt_const _))
    (((D.g q).definingMap_mapsTangent _ ((0, 0), 0)).smoothAt)

lemma slicePhase_smoothAt (D : GraphFamily A Y.toOpenManifold) (q : A.X) (x) :
    SmoothAt (A.prod (Inner Y.cylinder)) Sheet (uncurry D.slicePhase) (q, x) :=
  (D.smooth.definingMap _).comp (A := A.prod (Inner Y.cylinder))
    (B := A.prod (Spacetime Y.toOpenManifold))
    (x := (q, x)) (f := fun a => (a.1, (a.2, D.time a.1)))
    (smoothAt_fst.pair (smoothAt_snd.pair ((D.smooth_time _).comp smoothAt_fst)))

lemma slicePhase_blank {q : A.X} {x} (h : D.slicePhase q x ≠ 0) :
    D.slice q x = 0 := by rw [sliceLevelFrame]; exact levelFrame_off h

variable (l : D.ChartData p) (b : Bool)

abbrev pulledPhase (q : A.X) := D.slicePhase q ∘ graphChartMap l b q

lemma pulledPhase_continuous {z} (hz : z ∈ K) :
    ContinuousAt (uncurry (pulledPhase l b)) (p, z) :=
  (D.slicePhase_smoothAt p _).continuous.comp (x := (p, z))
    (f := «over» (uncurry (graphChartMap l b)))
    (continuousAt_fst.prodMk (graphChartMap_smoothAt l b l.safe hz).continuous)

lemma blank_graphChartMap {z} (hz : z ∈ K) (h : pulledPhase l b p z ≠ 0) :
    ∀ᶠ a in 𝓝 (p, z), copy (graphChartMap l b) D.slice a.1 a.2 = 0 :=
  ((pulledPhase_continuous l b hz).eventually_ne h).mono fun _ hy => blank_pullFrame
    (slicePhase_blank hy)

abbrev flattenedCoordinates (a : A.X × PortCoordinates) : Plane :=
  pair (D.low (a.1, l.correctedSurfacePatch a.1 (flipDepth b a.2.2, a.2.1 0)), l.r * a.2.1 1)

lemma pulledPhase_eventuallyEq {q} (hq : l.Small q) {z} (hz : z ∈ K) :
    uncurry (pulledPhase l b) =ᶠ[𝓝 (q, z)] flattenedCoordinates l b := by
  have tp : Tendsto (fun a => (a.1, openMap b a.2))
      (𝓝 (q, z)) (𝓝 (q, openMap b z)) :=
    (continuous_fst.tendsto _).prodMk_nhds
      ((openMap_here b z).continuous.tendsto.comp (continuous_snd.tendsto (q, z)))
  exact tp.eventually (l.slicePhase_send_eventuallyEq hq (openMap_fit b hz))

lemma flat {q} (hq : l.Small q) {z} (hz : z ∈ K)
    (h : pulledPhase l b q z = 0) :
    D.low (q, l.correctedSurfacePatch q (flipDepth b z.2, z.1 0)) = 0 ∧ z.1 1 = 0 := by
  have e := pair.map_eq_zero_iff.mp
    (show flattenedCoordinates l b (q, z) = 0 from (pulledPhase_eventuallyEq l b hq hz).eq_of_nhds.symm.trans h)
  exact ⟨congrArg Prod.fst e, (mul_eq_zero.mp (congrArg Prod.snd e)).resolve_left l.nz⟩

lemma copy_flat {q} (hq : l.Small q) {z} (hz : z ∈ K)
    (h : copy (graphChartMap l b) D.slice q z ≠ 0) : z.1 1 = 0 :=
  (flat l b hq hz (by_contradiction fun k => h (blank_pullFrame (slicePhase_blank k)))).2

lemma vanishes_near_boundary {z} (hz : lateralBoundary z) :
    ∀ᶠ a in 𝓝 (p, z), copy (graphChartMap l b) D.slice a.1 a.2 = 0 := by
  have m := lateralBoundary_mem hz
  apply blank_graphChartMap l b m
  intro h
  obtain ⟨e, f⟩ := flat l b l.safe m h
  have w := cap_wall hz.1 f
  have r : l.correctedSurfacePatch p (flipDepth b z.2, z.1 0) = l.graphChart.toFun (flipDepth b z.2, z.1 0) :=
    l.correction.top _ _ _ w
  rw [r] at e
  exact l.graphChart.blank _ (ft_bar b hz.2) _ w e

lemma ends_germ {z : PortCoordinates} (hz : z ∈ K) (he : ends z.2) :
    ∃ T, ∀ᶠ a in 𝓝 (p, z),
      copy (graphChartMap l b) D.slice a.1 a.2 = pullFrame PortSpace (B := Sheet) Prod.fst T
        a.2 := by
  by_cases nz : pulledPhase l b p z = 0
  swap
  · exact ⟨0, blank_graphChartMap l b hz nz⟩
  let x := flipDepth b z.2
  let ref : Plane → Plane := fun v =>
    pair (D.low (p, l.graphChart.toFun (x, v 0)), l.r * v 1)
  let pick (a : A.X × PortCoordinates) := ((a.1, flipDepth b a.2.2), a.2.1 0)
  have av := cap_coord hz.1 0
  have wx : Wall x := ft_wall b he
  have ce := (l.correction.close x wx).self_of_nhds (z.1 0) av (.inl (flat l b l.safe hz nz).1)
  have tp : Tendsto pick (𝓝 (p, z)) (𝓝 (pick (p, z))) :=
    let t := (openMap_here b z).continuous.tendsto.comp
      (continuous_snd.tendsto (p, z))
    (continuousAt_fst.prodMk_nhds t.fst_nhds.fst_nhds).prodMk_nhds t.fst_nhds.snd_nhds
  have eq : uncurry (pulledPhase l b) =ᶠ[𝓝 (p, z)] fun a => ref a.2.1 :=
    (pulledPhase_eventuallyEq l b l.safe hz).trans
      ((tp.eventually ce).mono fun _ k => congrArg pair (Prod.ext k rfl))
  have sr : SmoothAt Sheet Sheet ref z.1 := by
    have s := (pair_symm z.1).smoothAt
    exact smoothAt_pack ((D.smoothAt_low _).comp ((smoothAt_const p).pair
      ((l.graphChart.here (x, z.1 0) ⟨wx.mem, av⟩).smoothAt.comp (A := Sheet) (x := z.1)
        (B := Grid) (f := fun v => (x, v.ofLp 0)) ((smoothAt_const (A := Sheet) (B := R) x).pair s.fst))))
      ((smoothAt_const _).mul s.snd)
  refine ⟨levelFrame Sheet ref, ?_⟩
  filter_upwards [eq.eventually_nhds, (graphChartMap_smoothAt l b l.safe hz).near,
    ((continuous_fst.comp continuous_snd).tendsto (p, z)).eventually sr.near]
      with a e s r
  unfold copy
  rw [sliceLevelFrame, levelFrame_back smoothAt_fst r]
  have ss :
      SmoothAt (A.prod PortSpace) (Inner Y.cylinder) (uncurry (graphChartMap l b)) (a.1, a.2) := s
  have i : SmoothAt (Inner Y.cylinder) Sheet (D.slicePhase a.1) (graphChartMap l b a.1 a.2) :=
    (D.slicePhase_smoothAt _ _).slice
  have m : D.slicePhase a.1 ∘ graphChartMap l b a.1 =ᶠ[𝓝 a.2] ref ∘ Prod.fst :=
    (((continuous_const (y := a.1)).prodMk continuous_id).tendsto a.2).eventually e
  exact (levelFrame_back ss.slice i).trans (levelFrame_germ m)

private lemma finite_tube {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    {J : Type} [Nonempty J] {a : U} {L : Set V} (c : IsCompact L)
    (R : J → U × V → Prop)
    (h : ∀ z ∈ L, ∃ j, ∀ᶠ y in 𝓝 (a, z), R j y) :
    ∃ s ∈ 𝓝 a, ∀ z ∈ L, ∃ j, ∀ᶠ y in 𝓝 z, ∀ q ∈ s, R j (q, y) := by
  have step (z) : ∃ W ∈ 𝓝 z, ∃ s ∈ 𝓝 a, ∃ j,
      z ∈ L → ∀ y ∈ W, ∀ q ∈ s, R j (q, y) := by
    by_cases hz : z ∈ L
    · obtain ⟨j, i⟩ := h z hz
      obtain ⟨s, hs, W, hw, r⟩ := mem_nhds_prod_iff.mp i
      exact ⟨W, hw, s, hs, j, fun _ _ hy _ hq => r ⟨hq, hy⟩⟩
    · exact ⟨_, univ_mem, _, univ_mem, Classical.arbitrary J,
        fun e => False.elim (hz e)⟩
  choose W hw s hs j r using step
  obtain ⟨t, ht, cover⟩ := c.elim_nhds_subcover (fun z => interior (W z))
    (fun z _ => interior_mem_nhds.mpr (hw z))
  have m : ∀ᶠ q in 𝓝 a, ∀ w : ↥t, q ∈ s w.val :=
    eventually_all.mpr (fun w => hs _)
  refine ⟨_, m, ?_⟩
  intro z hz
  obtain ⟨i, hi, mz⟩ := mem_iUnion₂.mp (cover hz)
  refine ⟨j i, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp mz] with y hy q hq
  exact r i (ht i hi) y hy q (hq ⟨i, hi⟩)

lemma vanishesNearSide :
    ∃ u ∈ 𝓝 p, ∀ s ⊆ u, VanishesNearSide s (copy (graphChartMap l b) D.slice) := by
  let W := copy (graphChartMap l b) D.slice
  obtain ⟨v, vp, k⟩ := finite_tube (a := p)
    ((isCompact_sphere (0 : Plane) 1).prod (show IsCompact DiskCylinders.interval from isCompact_Icc))
    (fun (_ : Unit) a => W a.1 a.2 = 0)
    (fun _ hz => ⟨(), vanishes_near_boundary l b ⟨mem_sphere_zero_iff_norm.mp hz.1, hz.2⟩⟩)
  obtain ⟨u, up, i⟩ := finite_tube (a := p)
    ((show IsCompact cap from isCompact_closedBall _ _).prod Wall.compact)
    (fun (T : Frame Sheet) a => W a.1 a.2 = pullFrame PortSpace Prod.fst T a.2)
    (fun _ hz => ends_germ l b ⟨hz.1, Wall.mem hz.2⟩ hz.2)
  refine ⟨_, inter_mem vp up, fun s sub => ⟨?_, ?_⟩⟩
  · intro z hz
    obtain ⟨_, g⟩ := k z ⟨mem_sphere_zero_iff_norm.mpr hz.1, hz.2⟩
    exact g.mono fun _ r q hq => r q (sub hq).1
  · intro z hz he
    obtain ⟨T, g⟩ := i z ⟨mem_closedBall_zero_iff.mpr hz.le, he⟩
    exact ⟨T, g.mono fun _ r q hq => r q (sub hq).2⟩

def PlanarNormal (w : Frame PortSpace) (r : ℝ) :=
  ∀ z ∈ K, w z ≠ 0 → z.1 1 = 0 ∧
    w z (pair (0, 1), 0) = pair (0, r)

lemma planarNormal {q} (hq : l.Small q) :
    PlanarNormal (copy (graphChartMap l b) D.slice q) l.r := by
  intro z hz hot
  rcases z with ⟨y, a⟩
  have hy := copy_flat l b hq hz hot
  let line (t : ℝ) : PortCoordinates := (pair (y 0, t), a)
  have atLine : line 0 = (y, a) := by
    refine Prod.ext ?_ rfl
    exact (congrArg pair (show (y 0, 0) = pair.symm y from Prod.ext rfl hy.symm)).trans
      (pair.apply_symm_apply y)
  have li : MapsTangent R (0 : ℝ) (1 : ℝ) PortSpace line (pair (0, 1), 0) :=
    ((mapsTangent_const R _).pack (mapsTangent_id R _ _)).pair (mapsTangent_const R _)
  have nibSmooth : SmoothAt PortSpace Sheet (pulledPhase l b q) (y, a) :=
    (D.slicePhase_smoothAt _ _).slice.comp (graphChartMap_here l b hq hz).smoothAt
  have n0 : pulledPhase l b q (y, a) = 0 :=
    by_contradiction fun k => hot (blank_pullFrame (slicePhase_blank k))
  have si :
      copy (graphChartMap l b) D.slice q (y, a) = derivAt PortSpace Sheet (pulledPhase l b q)
        (y, a) := by
    unfold copy
    rw [sliceLevelFrame]
    exact (levelFrame_back (graphChartMap_here l b hq hz).smoothAt
        (D.slicePhase_smoothAt _ _).slice).trans
      (levelFrame_on n0)
  let m := D.low (q, l.correctedSurfacePatch q (flipDepth b a, y 0))
  let rule (t : ℝ) := pair (m, l.r * t)
  have k : MapsTangent R (0 : ℝ) (1 : ℝ) Sheet rule (pair (0, l.r)) :=
    ((mapsTangent_const R m).pack ((mapsTangent_id R (0 : ℝ) (1 : ℝ)).scale l.r)).revise
      (congrArg pair (Prod.ext rfl (mul_one _)))
  have tends : Tendsto (fun t => (q, line t)) (𝓝 0) (𝓝 (q, y, a)) :=
    tendsto_const_nhds.prodMk_nhds (by rw [← atLine]; exact li.smoothAt.continuous)
  have e : rule =ᶠ[𝓝 0] pulledPhase l b q ∘ line :=
    tends.eventually (pulledPhase_eventuallyEq l b hq hz).symm
  refine ⟨hy, ?_⟩
  rw [si, ← atLine]
  exact (li.test (show SmoothAt PortSpace Sheet (pulledPhase l b q) (line 0) from atLine.symm ▸
        nibSmooth)).deriv_eq.symm.trans
    (k.congr e).deriv_eq

structure MountedBox (D : GraphFamily A Y.toOpenManifold) (s : Set A.X)
    (f : CylinderMap A.X Y.cylinder) (r : ℝ) :
    Prop where
  mounted : EmbedsCylinder A s f
  vanishesNearSide : VanishesNearSide s (copy f D.slice)
  ne : r ≠ 0
  planarNormal : ∀ q ∈ s, PlanarNormal (copy f D.slice q) r

theorem exists_mountedBox_in_nhds [T2Space A.X] [SecondCountableTopology A.X]
    (D : GraphFamily A Y.toOpenManifold)
    (p : A.X)
    (fin : {y | D.time p = (D.g p).height y ∧ (D.g p).slope y = 0}.Finite)
    (y₀ : Y.X) {U} (hu : U ∈ 𝓝 (y₀, (D.g p).depth)) :
    ∃ (f : CylinderMap A.X Y.cylinder) (r : ℝ), f p (interiorCoords zeroPoint) =
      (y₀, (D.g p).depth) ∧
      (∀ᶠ q in 𝓝 p, MapsTo (f q) K U) ∧
      ∃ v ∈ 𝓝 p, ∀ s ⊆ v, MountedBox D s f r := by
  let : T1Space Y.toOpenManifold.X := inferInstanceAs (T1Space Y.X)
  obtain ⟨l, mid, small⟩ := D.exists_chartInNeighborhood p fin y₀ hu
  obtain ⟨b, u, up, m⟩ := graphChartMap_orient l
  obtain ⟨w, wp, k⟩ := vanishesNearSide l b
  refine ⟨graphChartMap l b, l.r, ?_, ?_, _, inter_mem (inter_mem up wp) l.near_small,
    fun s sub => ⟨m s (fun _ h => (sub h).1.1), k s (fun _ h => (sub h).1.2),
      l.nz, fun _ h => planarNormal l b (sub h).2⟩⟩
  · change l.send p (openMap b 0) = _
    rw [openMap_zero, l.mid, mid]
  · exact small.mono fun _ hs => hs.comp (openMap_fit b)

end GraphFamily
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
