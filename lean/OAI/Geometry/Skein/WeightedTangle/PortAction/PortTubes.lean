import OAI.Geometry.Skein.WeightedTangle.PortAction.TubeContraction

/-!
Sufficiently thin port tubes avoid the other parts of a tangle near the core and realize the
prescribed port charts.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra (Operation ObjectFamily Unary)
open PortCharts (All)
open OAI.CategoryTheory.DG.SubstitutionSystem

namespace PortTubes
open TubeContraction
open ArcSubdivision (disk ambientOrientation transverseOrientation halfTransverseOrientation inc_positive)

lemma inc_inj (b) : Injective (inc b) :=
  (show LeftInverse absoluteDepth (inc b) from absoluteDepth_inc b).injective

lemma absoluteDepth_positive {b} {z : PortCoordinates} (h : z.2 ∈ halfInterval b) :
    Manifold.Orientation.PreservesOrientationAt ambientOrientation (halfTransverseOrientation b)
      absoluteDepth z := by
  have k : IsOpen (halfInterval b) := by cases b <;> exact isOpen_Ioo
  exact ((inc_positive b).pointwise _).of_comp_left (inc_inj b)
    (((Manifold.Orientation.PreservesOrientation.identity ambientOrientation).pointwise _).germ
      (((continuous_snd.continuousAt (x := z)).eventually (k.eventually_mem h)).mono
        fun _ hc => (inc_absoluteDepth hc).symm))

def portHalfTube (s : Scale) (u : Port M) : PortCoordinates → M.inside.X :=
  u.half ∘ absoluteDepth ∘ shrinkTube s

variable {H : Topology.Prismᵒᵖ}

def varyingHalfTube (u : H.unop → Port M) (v : ScaleFamily) :
    TubeChart (stageProductParameter H v) M :=
  fun p => portHalfTube (scaleAt H v p) (u (basePt H v p))

def transverseChart (u : H.unop → Port M) (v : ScaleFamily) (p : stageProductParameter H v)
    (z : PortCoordinates) :=
  (u (basePt H v p)).chart (varyingContraction H v p z).1

variable {u : H.unop → Port M}

lemma transverseChart_smoothAlong (h : PortPlot u) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, SmoothAlong PortSpace M.bd (transverseChart u v)
      (PortAction.cylinder _ closedTube) := by
  let f (p : H.unop) (z : PortCoordinates) := (u p).chart z.1
  have a (p) : PlotAt PortSpace M.bd f p origin :=
    (h.2 p).comp (A := PortSpace) (B := ArcSubdivision.disk) (f := fun _ => Prod.fst) (.const smoothAt_fst)
  filter_upwards [uniform_contraction (H := H) (p := PlotAt PortSpace M.bd f)
    (fun q => (a q).around)] with v k
  exact SmoothAlong.compact (zone_compact closedTube_compact) fun z hz =>
    ((k z.1 z.2 hz).reindex (basePt H v)).comp (shrinkTube_plot (scaleAt_plot H v) _ _)

lemma varyingHalfTube_smoothAlong (h : PortPlot u) (b) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, SmoothAlong PortSpace (Inner M) (varyingHalfTube u v)
      (PortAction.cylinder _ (halfTube b)) := by
  filter_upwards [transverseChart_smoothAlong h] with v g
  have a :
      SmoothAlong PortSpace openUnitInterval (fun p z => (absoluteDepth
            (varyingContraction H v p z)).2) (PortAction.cylinder _ (halfTube b)) :=
    (absoluteDepth_smoothAlong b H v).trans (v := univ) (SmoothAlong.const fun _ _ => smoothAt_snd)
      (fun _ _ => trivial)
  exact ((g.mono (fun _ hz => halfTube_closed b hz)).pair a).trans
    (B := M.bd.prod openUnitInterval) (g := fun _ => M.body.innerCollar)
    (v := univ) (SmoothAlong.const fun _ _ => LocalDiffeoAt.smoothAt (M.body.innerCollar_local _))
      (fun _ _ => trivial)

lemma half_positive_at (b : Bool) (u : Port M) (x : Plane)
    (hx : Manifold.Orientation.PreservesOrientationAt transverseOrientation
        (if b then M.orientedBoundary.orientation else M.orientedBoundary.orientation.neg) u.chart
        x)
    (t : OpenUnit) :
    Manifold.Orientation.PreservesOrientationAt (halfTransverseOrientation b) M.inside.orientation
      u.half (x, t) := by

  have r :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          M.orientedBoundary.orientation Manifold.Orientation.openIntervalOrientation).neg
        M.inside.orientation M.body.innerCollar := by
    rw [← Manifold.Orientation.withOpenInterval_eq]
    exact Manifold.Orientation.positive_innerCollar M.cell.toRegionOver _
  have k :=
    hx.prod ((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.openIntervalOrientation).pointwise t)
  unfold halfTransverseOrientation
  split
  · rw [ite_eq_left (by assumption)] at k
    rw [Manifold.Orientation.rightFirst_neg_right]
    exact k.neg.comp (r.pointwise _)
  rw [ite_eq_right (by assumption), Manifold.Orientation.rightFirst_neg_left] at k
  exact k.comp (r.pointwise _)

lemma halfGerm_positive (h : PortPlot u) {b} (e : ∀ q, (u q).out = b) (p) :
    ∀ᶠ z in halfGerm p, Manifold.Orientation.PreservesOrientationAt (halfTransverseOrientation b)
      M.inside.orientation (u z.1).half z.2 := by
  have k := (u p).pos
  rw [e] at k
  filter_upwards [(halfGerm_port p).eventually ((h.2 p).positive_near k)] with z hz
  exact half_positive_at b _ _ hz _

lemma well_varyingHalfTube (h : PortPlot u) {b} (e : ∀ q, (u q).out = b) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, (varyingHalfTube u v).Regular (halfTube b) := by
  filter_upwards [varyingHalfTube_smoothAlong h b, halfInterval_halfGerm (H := H)
    (p := fun q => Manifold.Orientation.PreservesOrientationAt (halfTransverseOrientation b) M.inside.orientation (u q).half)
    (halfGerm_positive h e) b] with v g k
  refine ⟨g, fun p z hz => ?_⟩
  have a := (shrinkTube_positive (scaleAt H v p) hz.1).comp
    (absoluteDepth_positive (shrinks_half (scaleAt H v p) hz))
  exact a.comp (k p z hz)

variable (c : EnumeratedSiteFamily M H.unop) (n m : Fin c.n)

lemma equivariantModels_pin : PortPlot (c.pin n) := (c.runs n).plot c.plot

lemma chartDomain_deck :
    c.shape.chartDomain (some n) = halfTube (c.side n) :=
  congrArg tube (c.shape_pin n).axialInterval

private lemma liftAction_inj (M : Manifold.Collars.CollaredPiece 2) :
    Injective M.body.innerCollar := by

  intro x y p
  have e := M.body.collar.emb.injective
    (((M.body.map_innerCollar x).symm.trans (congrArg _ p)).trans (M.body.map_innerCollar y))
  exact Prod.ext (congrArg (fun z : M.bd.X × Half => z.1) e)
    (Subtype.ext (congrArg (fun z : M.bd.X × Half => z.2.val) e))

private lemma distinct_pin (p : H.unop) :
    ∀ᶠ z in 𝓝 (p, TubeContraction.origin, TubeContraction.origin),
      (c.pin n z.1).chart z.2.1.1 = (c.pin m z.1).chart z.2.2.1 →
        n = m ∧ z.2.1.1 = z.2.2.1 := by
  let d := (p, TubeContraction.origin, TubeContraction.origin)
  have a := (continuous_fst.continuousAt (x := d)).tendsto
  have b := (continuous_snd.continuousAt (x := d)).tendsto
  have h := (equivariantModels_pin c n).2 p
  by_cases k : n = m
  · subst m
    filter_upwards [h.eventually_inj (c.pin n p).pos.regular a
      b.fst_nhds.fst_nhds b.snd_nhds.fst_nhds] with z hz e
    exact ⟨rfl, hz e⟩
  let : T2Space M.bd.X := M.orientedBoundary.hausdorff
  have w : (c.pin n p).center ≠ (c.pin m p).center :=
    fun e => k (c.pin_injective ((c.runs n).eq (c.runs m) e))
  have t := h.tendsto.comp (a.prodMk_nhds b.fst_nhds.fst_nhds)
  have t' := ((equivariantModels_pin c m).2 p).tendsto.comp (a.prodMk_nhds b.snd_nhds.fst_nhds)
  filter_upwards [(t.prodMk_nhds t').eventually
    (isClosed_diagonal.isOpen_compl.eventually_mem w)] with z hz e
  exact (hz e).elim

lemma varyingHalfTube_separate :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, ∀ p, ∀ z ∈ halfTube (c.side n), ∀ y ∈ halfTube (c.side m),
      varyingHalfTube (c.pin n) v p z = varyingHalfTube (c.pin m) v p y → n = m ∧ z = y := by
  filter_upwards [uniform_contraction_pair (H := H) (p := fun q z y =>
    (c.pin n q).chart z.1 = (c.pin m q).chart y.1 → n = m ∧ z.1 = y.1)
    (distinct_pin c n m)] with v g p z hz y hy e
  have a := liftAction_inj M e
  obtain ⟨rfl, t⟩ := g p z (halfTube_closed _ hz) y (halfTube_closed _ hy) (congrArg Prod.fst a)
  have j :
      absoluteDepth (varyingContraction H v p z) = absoluteDepth (varyingContraction H v p y) :=
    Prod.ext t (congrArg (fun z : M.bd.X × OpenUnit => z.2) a)
  exact ⟨rfl, shrinkTube_inj _ hz.1 (((inc_absoluteDepth (shrinks_half _ hz)).symm.trans
    (congrArg _ j)).trans (inc_absoluteDepth (shrinks_half _ hy)))⟩

def truncatedHalfInterval (b : Bool) : Set ℝ := if b then Icc (-(1/2)) 0 else Icc 0 (1/2)

abbrev cap (b : Bool) : Set PortCoordinates :=
  closedTube ∩ Prod.snd ⁻¹' truncatedHalfInterval b

lemma cap_compact (b) : IsCompact (cap b) :=
  closedTube_compact.inter_right ((show IsClosed (truncatedHalfInterval b) by cases b <;> exact isClosed_Icc).preimage
    continuous_snd)

lemma deck_cap {b z} (hz : z ∈ halfTube b) (h : |z.2| ≤ 1/2) : z ∈ cap b := by
  refine ⟨halfTube_closed b hz, ?_⟩
  cases b
  · exact ⟨hz.2.1.le, (abs_le.mp h).2⟩
  · exact ⟨(abs_le.mp h).1, hz.2.2.le⟩

lemma deck_of_drop_ne {b z} (hz : z ∈ cap b) {s} (h : (shrinkTube s z).2 ≠ 0) :
    z ∈ halfTube b := by
  have k := (mul_ne_zero_iff.mp h)
  constructor
  · refine mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1.1).lt_of_ne ?_)
    intro e
    exact k.1 (by rw [depthScale, e];ring)
  · cases b
    · exact ⟨hz.2.1.lt_of_ne (Ne.symm k.2), lt_of_le_of_lt hz.2.2 (by norm_num)⟩
    · exact ⟨lt_of_lt_of_le (by norm_num) hz.2.1, hz.2.2.lt_of_ne k.2⟩

abbrev capFamily (H : Topology.Prismᵒᵖ) (v : ScaleFamily) (b : Bool) :=
  PortAction.cylinder (stageProductParameter H v) (cap b)

def depth {b z} (hz : z ∈ cap b) (s : Scale) : Half :=
  ⟨_, abs_nonneg _, abs_lt.mpr (shrinkTube_fullInterval s hz.1)⟩

def collarPoint (u : H.unop → Port M) {v b} (z : capFamily H v b) : M.X :=
  M.collar (transverseChart u v z.val.1 z.val.2) (depth (b := b) z.prop (scaleAt H v z.val.1))

variable {v : ScaleFamily} {b : Bool}

lemma collarPoint_agrees (z : capFamily H v b) (hz : z.val.2 ∈ halfTube b) :
    collarPoint u z = M.interiorInclusion (varyingHalfTube u v z.val.1 z.val.2) := by
  refine Eq.trans ?_ (M.body.map_innerCollar _).symm
  refine congrArg (M.collar _) (Subtype.ext ?_)
  exact (absoluteDepth_depth (shrinks_half _ hz)).symm

lemma collarPoint_inner (z : capFamily H v b) {x} (e : collarPoint u z = M.interiorInclusion x) :
    z.val.2 ∈ halfTube b ∧ varyingHalfTube u v z.val.1 z.val.2 = x := by
  have nz : (varyingContraction H v z.val.1 z.val.2).2 ≠ 0 := by
    intro h
    have d : depth (b := b) z.prop (scaleAt H v z.val.1) = 0 :=
      Subtype.ext (abs_eq_zero.mpr h)
    rw [collarPoint, d] at e
    exact M.body.inner_not_boundary x ⟨_, e⟩
  have g := deck_of_drop_ne (b := b) z.prop nz
  exact ⟨g, M.body.inner.open_emb.injective ((collarPoint_agrees z g).symm.trans e)⟩

lemma collarPoint_continuous (h : SmoothAlong PortSpace M.bd (transverseChart u v)
      (PortAction.cylinder _ closedTube)) :
    Continuous (fun z : capFamily H v b => collarPoint u z) := by
  have j : Continuous (fun z : capFamily H v b => transverseChart u v z.val.1 z.val.2) :=
    continuous_iff_continuousAt.mpr fun z =>
      ((h.germ (z := z.val) z.prop.1).tendsto).comp continuous_subtype_val.continuousAt
  have k : Continuous (fun z : capFamily H v b => varyingContraction H v z.val.1 z.val.2) :=
    continuous_iff_continuousAt.mpr fun z =>
      ((shrinkTube_plot (scaleAt_plot H v) z.val.1 z.val.2).tendsto).comp continuous_subtype_val.continuousAt
  have d : Continuous (fun z : capFamily H v b => depth (b := b) z.prop (scaleAt H v z.val.1)) :=
    k.snd.abs.subtype_mk _
  exact M.body.collar.emb.continuous.comp (j.prodMk d)

lemma eventually_avoids_core (h : PortPlot u) (b) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, ∀ p x, x ∉ varyingHalfTube u v p '' halfTube b →
      ∀ᶠ y in 𝓝 (p,x), ∀ z ∈ halfTube b, varyingHalfTube u v y.1 z = y.2 → 1/2 ≤ |z.2| := by
  filter_upwards [transverseChart_smoothAlong h] with v g p x e
  let : CompactSpace (capFamily H v b) :=
    isCompact_iff_compactSpace.mp (zone_compact (cap_compact b))
  let f (z : capFamily H v b) := (z.val.1, collarPoint u z)
  have c : IsClosed (range f) := (isCompact_range
    (continuous_subtype_val.fst.prodMk (collarPoint_continuous g))).isClosed
  have k : (p, M.interiorInclusion x) ∉ range f := by
    rintro ⟨z, r⟩
    obtain ⟨rfl, t⟩ := Prod.mk.inj r
    exact e ⟨_, collarPoint_inner z t⟩
  have i :
      Continuous (fun z : stageProductParameter H v × M.inside.X => (z.1,
            M.interiorInclusion z.2)) :=
    continuous_fst.prodMk (M.body.inner.open_emb.continuous.comp continuous_snd)
  filter_upwards [(i.continuousAt (x := (p, x))).eventually
      (c.isOpen_compl.eventually_mem k)] with y hy z hz t
  refine le_of_not_gt fun h => hy ⟨⟨(y.1, z), deck_cap hz h.le⟩, ?_⟩
  exact Prod.ext rfl ((collarPoint_agrees ⟨(y.1, z), deck_cap hz h.le⟩ hz).trans
      (congrArg M.interiorInclusion t))

lemma halfGerm_filled {s : P → WeightedTangle.Site M} {u} (h : IsPortSection s u) (a : SitePlot s)
    {x : ∀ q, DecoratedTangle ((s q).boundary)} (hx : DecoratedTanglePlot x) (p : P) (b : Bool) :
    ∀ᶠ y in halfGerm p, pullFrame HalfSpace (u y.1).half (frame (x y.1)) y.2 =
      pullFrame HalfSpace (B := PortSpace) (inc b) axis y.2 := by
  filter_upwards [port_stripe hx p (fun q => (u q).chart),
    (halfGerm_port p).eventually ((h.plot a).2 p).smoothGerm,
    (halfGerm_port p).eventually (h.foot a p)]
    with y st ys k
  let z (x : HalfCollar) := ((u y.1).chart x.1, x.2)
  have zs : SmoothAt HalfSpace (CollarDomain M) z y.2 :=
    (PlotAt.post smoothAt_fst ys).pair smoothAt_snd
  have d : LocalDiffeoAt (CollarDomain M) (Inner M) M.body.innerCollar (z y.2) :=
    M.body.innerCollar_local _
  calc
    _ = pullFrame HalfSpace (B := CollarDomain M) z (pullFrame (CollarDomain M) M.body.innerCollar (frame (x y.1))) y.2 :=
      (zs.pullFrame_comp d.smoothAt _).symm
    _ = pullFrame HalfSpace (B := CollarDomain M) z (pullFrame (CollarDomain M) Prod.fst (BoundaryFrame ((s y.1).boundary))) y.2 :=
      pullFrame_mono st
    _ = pullFrame HalfSpace (B := (Manifold.Collars.euclidean 2).toOpenManifold) Prod.fst
          (pullFrame (Manifold.Collars.euclidean 2).toOpenManifold (u y.1).chart (BoundaryFrame ((s y.1).boundary))) y.2 :=
      (zs.pullFrame_comp smoothAt_fst _).trans (smoothAt_fst.pullFrame_comp ys _).symm
    _ = _ := by
      rw [show axis = WeightedTangle.weightedAxis (u p).weight (u p).weight from (ite_eq_left rfl).symm,
        weightedAxis_inc]
      exact pullFrame_mono
        ((((s y.1).mergesWeights.back' (T := ArcSubdivision.disk) (u y.1).chart).only
          (fun _ n => (k _).trans (by simp [boundaryAxis,n.symm]))).trans
          (k (u p).weight))

private lemma clear_portHalfTube (s : Scale) (u : Port M) (w : FrameField M)
    {b z} (hz : z ∈ halfTube b)
    (hs : SmoothAt HalfSpace (Inner M) u.half (absoluteDepth (shrinkTube s z)))
    (k : pullFrame HalfSpace u.half w (absoluteDepth (shrinkTube s z)) =
      pullFrame HalfSpace (B := PortSpace) (inc b) axis (absoluteDepth (shrinkTube s z))) :
    pullFrame PortSpace (portHalfTube s u) w z = axis z := by
  have a := shrinkTube_positive s hz.1
  have d := LocalDiffeoAt.smoothAt (a.comp (absoluteDepth_positive (shrinks_half s hz))).regular
  have e : inc b ∘ (absoluteDepth ∘ shrinkTube s) =ᶠ[𝓝 z] shrinkTube s :=
    ((halfTube_open b).eventually_mem hz).mono fun _ hy => inc_absoluteDepth (shrinks_half s hy)
  rw [portHalfTube, ← d.pullFrame_comp hs]
  calc
    _ = pullFrame PortSpace (B := HalfSpace) (absoluteDepth ∘ shrinkTube s)
          (pullFrame HalfSpace (B := PortSpace) (inc b) axis) z := pullFrame_mono k
    _ = _ := by rw [d.pullFrame_comp (inc_here b _).smoothAt, pullFrame_germ axis e,
                          shrinkTube_axis s hz.1]

lemma varyingHalfTube_clear (a : ObjectFamily c.showColor) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, ∀ p, ∀ z ∈ halfTube (c.side n),
      (varyingHalfTube (c.pin n) v).Straightens p (frame (a.get (basePt H v p))) z := by
  filter_upwards [halfInterval_halfGerm (H := H)
    (p := fun q => Manifold.Orientation.PreservesOrientationAt (halfTransverseOrientation (c.side n)) M.inside.orientation (c.pin n q).half)
    (halfGerm_positive (equivariantModels_pin c n) (c.out_pin n)) (c.side n),
    halfInterval_halfGerm (H := H) (p := fun q y =>
      pullFrame HalfSpace (c.pin n q).half (frame (a.get q)) y =
      pullFrame HalfSpace (B := PortSpace) (inc (c.side n)) axis y)
      (fun q => halfGerm_filled (c.runs n) c.plot a.pp q _) (c.side n)]
    with v hs k p z hz
  exact clear_portHalfTube _ _ _ hz (LocalDiffeoAt.smoothAt (hs p z hz).regular) (k p z hz)

def portCharts (v : ScaleFamily) : PortCharts (c.showColor.pull (basePt H v)) c.shape where
  chart {n} h := varyingHalfTube (c.pin ⟨n, h⟩) v

lemma deck_of_chartDomain {n : ℕ} (h : n < c.shape.count) {z}
    (hz : z ∈ c.shape.chartDomain (some n)) : z ∈ halfTube (c.side ⟨n, h⟩) :=
  (chartDomain_deck c ⟨n, h⟩).le hz

lemma clean (a : ObjectFamily c.showColor) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, ∀ p, (portCharts c v).Clean p (a.get (basePt H v p)) := by
  filter_upwards [eventually_all.mpr (fun n => varyingHalfTube_clear c n a)] with v k p n h z hz
  exact k ⟨n, h⟩ p z (deck_of_chartDomain c h hz)

lemma name : Nonempty (ObjectFamily c.showColor) := by
  obtain ⟨_, a⟩ := c.plot.realizable
  exact ⟨⟨_, a.all c.plot⟩⟩

lemma eventually_disjoint_near_core :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, (portCharts c v).DisjointNearCore := by
  filter_upwards [eventually_all.mpr
    (fun n => eventually_avoids_core (equivariantModels_pin c n) (c.side n))] with v k p x h
  have a (n : Fin c.n) : x ∉ varyingHalfTube (c.pin n) v p '' halfTube (c.side n) := by
    rw [← chartDomain_deck]
    exact h _ n.isLt
  filter_upwards [eventually_all.mpr (fun n => k n p x (a n))]
    with y g n i z hz
  exact g ⟨n, i⟩ z (deck_of_chartDomain c i hz)

lemma good : ∀ᶠ v in ScaleFamily.smallScaleFilter, (portCharts c v).Good := by
  obtain ⟨a⟩ := name c
  filter_upwards [eventually_all.mpr
    (fun n => well_varyingHalfTube (equivariantModels_pin c n) (c.out_pin n)),
    eventually_all.mpr (fun n => eventually_all.mpr (varyingHalfTube_separate c n)),
    clean c a, eventually_disjoint_near_core c] with v well sep clear cold
  exact {
    validTube := fun {n} h => by
      have d := well ⟨n, h⟩
      rw [← chartDomain_deck] at d
      exact d
    separate := fun {n m h i p _ _} hz hy e => by
      obtain ⟨k, r⟩ :=
        sep ⟨n, h⟩ ⟨m, i⟩ p _ (deck_of_chartDomain c h hz) _ (deck_of_chartDomain c i hy) e
      exact ⟨congrArg Fin.val k, r⟩
    site := fun _ => c.not_strand
    disjointNearCore := cold
    sample := ⟨a.pull (basePt H v), clear⟩
  }

end PortTubes

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
