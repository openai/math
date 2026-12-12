import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.Normalization

/-!
Box coordinates give a collar embedding for a crossing chart. Pullback of the chart identifies port
sections and preserves the crossing resolution.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

lemma smoothGerm_down (v) : SmoothAt ChartSpace PortSpace id v := by
  have a : SmoothAt ChartSpace (TangleCategory.Euclidean 2) Prod.fst v :=
    (smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => contDiff_fst.contDiffAt)
  have b : SmoothAt ChartSpace R Prod.snd v :=
    (smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => contDiff_snd.contDiffAt)
  exact a.pair b

lemma d_down (v) : derivAt ChartSpace PortSpace id v = .id ℝ _ := by
  have a : SmoothAt ChartSpace (TangleCategory.Euclidean 2) Prod.fst v :=
    (smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => contDiff_fst.contDiffAt)
  have b : SmoothAt ChartSpace R Prod.snd v :=
    (smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => contDiff_snd.contDiffAt)
  refine (a.d_pair b).trans ?_
  erw [d_self, d_self, fderiv_fst, fderiv_snd]
  rfl

lemma pos_down : Manifold.Orientation.PreservesOrientation chartOrientation coordinateField id :=
  Manifold.Orientation.positive_of fun v => (smoothGerm_down v).positive_iff.mpr (by rw [d_down]; exact OrientedIso.id)

lemma pos_up : Manifold.Orientation.PreservesOrientation coordinateField chartOrientation id :=
  pos_down.inverse (fun _ => rfl) surjective_id

lemma smoothGerm_up (v) : SmoothAt PortSpace ChartSpace id v :=
  LocalDiffeoAt.smoothAt (pos_up.pointwise v).regular

lemma d_up (v) : derivAt PortSpace ChartSpace id v = .id ℝ _ := by
  have w :=
    (smoothGerm_up (id v)).d_comp (A := ChartSpace) (B := PortSpace) (f := fun x => x)
      (smoothGerm_down v)
  change derivAt ChartSpace ChartSpace id v = (derivAt PortSpace ChartSpace id v).comp
    (derivAt ChartSpace PortSpace id v) at w
  rw [d_down, d_id] at w
  exact w.symm

def boxCoordinates (z : Manifold.Collars.planeCylinder.inside.X) : PortCoordinates :=
  (z.1.val, z.2.val)

lemma localReparam_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Collars.planeCylinder.inside.orientation
      chartOrientation boxCoordinates :=
  have v :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand
          Manifold.Collars.planeDisk.orientation) coordinateField boxCoordinates := by
    rw [Manifold.Orientation.withBand_eq]; exact oval_positive.prod Manifold.Orientation.positive_band_val
  v.comp pos_up

lemma localReparam_smoothGerm (z) :
    SmoothAt (Inner Manifold.Collars.planeCylinder) ChartSpace boxCoordinates z :=
  LocalDiffeoAt.smoothAt (localReparam_pos.pointwise z).regular

lemma d_localReparam (z) :
    derivAt (Inner Manifold.Collars.planeCylinder) ChartSpace boxCoordinates z = .id ℝ _ := by
  apply ContinuousLinearMap.ext; intro v
  have n := FramedInsertion.mapsTangent_id (DiskManifold.prod openBand) z v
  exact (((n.fst.comp ⟨(oval_here _).smoothAt, DFunLike.congr_fun (d_oval _) v.1⟩).pair
        n.snd.band).comp
    ⟨smoothGerm_up _, DFunLike.congr_fun (d_up _) v⟩).deriv_eq

lemma localReparam_inj : Injective boxCoordinates := fun _ _ e =>
  Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

def unitBox : Set PortCoordinates := Metric.closedBall (0 : Plane) 1 ×ˢ Icc (-1) 1

lemma cp_unitBox : IsCompact unitBox :=
  (isCompact_closedBall _ _).prod isCompact_Icc

lemma unitBox_sub : unitBox ⊆ window := by
  intro v h
  exact ⟨lt_of_le_of_lt (by simpa [Metric.mem_closedBall] using h.1) one_lt_two,
    lt_of_le_of_lt (abs_le.mpr h.2) cutoffData.short⟩

lemma boxCoordinates_cylinder (z) : |(boxCoordinates z).2| < 1 := abs_lt.mpr z.2.prop

lemma localReparam_mem_box (z) : boxCoordinates z ∈ unitBox :=
  ⟨Metric.ball_subset_closedBall z.1.prop, abs_le.mp (boxCoordinates_cylinder z).le⟩

lemma localReparam_mem (z) : boxCoordinates z ∈ window := unitBox_sub (localReparam_mem_box z)

def insertionMap (d : CrossingChart M) := d.chart ∘ boxCoordinates

def boxImage (d : CrossingChart M) := d.chart '' unitBox

lemma slot_boxImage (d : CrossingChart M) : range (insertionMap d) ⊆ boxImage d :=
  fun _ ⟨_, e⟩ => ⟨_, localReparam_mem_box _, e⟩

lemma boxImage_chartImage (d : CrossingChart M) : boxImage d ⊆ chartImage d :=
  image_mono unitBox_sub

lemma CrossingChartPlot.cp {d : P → CrossingChart M} (a : CrossingChartPlot d) :
    IsCompact {z : P × M.inside.X | z.2 ∈ boxImage (d z.1)} := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  rw [show {z : P × M.inside.X | z.2 ∈ boxImage (d z.1)} = (PlotAt.total (A:=ChartSpace) (B:=Inner M)
    (fun p => (d p).chart)) '' (univ ×ˢ unitBox) by
      ext ⟨p, y⟩
      constructor
      · rintro ⟨v, m, e⟩
        exact ⟨(p, v), ⟨trivial, m⟩, Prod.ext rfl e⟩
      · rintro ⟨⟨p, v⟩, m, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨_, m.2, rfl⟩]
  exact (isCompact_univ.prod cp_unitBox).image_of_continuousOn fun z m =>
    ContinuousAt.continuousWithinAt (a.plot z.1 (unitBox_sub m.2)).tendsto_graph

lemma CrossingChartPlot.away {d : P → CrossingChart M} (a : CrossingChartPlot d) {p y}
    (h : y ∉ boxImage (d p)) :
    ∀ᶠ z in 𝓝 (p, y), z.2 ∉ boxImage (d z.1) :=
  a.cp.isClosed.isOpen_compl.eventually_mem h

lemma sorted_ne {k : Bool → ℝ} (h : Sorted k) : k false ≠ k true :=
  h.2.elim (fun e f => h.1 (f.trans e)) ne_of_gt

abbrev crossingSite (d : CrossingChart M) := Crossing.crossingSite d.weights d.framing

abbrev installed {d : CrossingChart M} (h : Sorted d.weights) :
    ColoredTangle (CollisionExtension.crossingSite d) :=
  coloredCrossing d.weights d.framing d.offset (Or.inl (sorted_ne h))

lemma CrossingChartPlot.crossingSite {d : P → CrossingChart M} (a : CrossingChartPlot d) :
    SitePlot (fun p => CollisionExtension.crossingSite (d p)) := by
  suffices ∀ k : P → Bool → ℝ, (∀ p q, k p = k q) →
      SitePlot (fun p => Crossing.crossingSite (k p) (d p).framing) from this _ a.key
  intro k b
  rw [show k = fun _ => k P.point from funext fun p => b p P.point]
  exact crossingSite_plot _ a.transverseFrame

lemma CrossingChartPlot.installed {d : P → CrossingChart M} (a : CrossingChartPlot d)
    (h : ∀ p, Sorted (d p).weights) :
    ColoredTanglePlot (fun p => CollisionExtension.installed (d := d p) (h p)) := by
  suffices ∀ k : P → Bool → ℝ, (∀ p q, k p = k q) → ∀ v : ∀ p, Legal (k p) (d p).offset,
      ColoredTanglePlot (fun p => coloredCrossing (k p) (d p).framing (d p).offset (v p)) from this _ a.key (fun p => Or.inl (sorted_ne (h p)))
  intro k b
  rw [show k = fun _ => k P.point from funext fun p => b p P.point]
  intro v
  exact coloredCrossing_plot _ a.transverseFrame a.offset _

section
variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {x : Term X g t s} {d : CrossingChart M}

def Fits.slot (h : Fits x d) : WeightedTangle.Placement Manifold.Collars.planeCylinder M :=
  ⟨insertionMap d,
    Manifold.Orientation.positive_of fun z => (localReparam_pos.pointwise z).comp
      (h.pos (localReparam_mem z)),
    fun _ _ e => localReparam_inj (h.inj (localReparam_mem _) (localReparam_mem _) e)⟩

lemma Fits.slot_chartImage (h : Fits x d) : range h.slot.f ⊆ CollisionExtension.chartImage d :=
  (slot_boxImage d).trans (boxImage_chartImage d)

lemma Fits.read (h : Fits x d) (c) :
    TangleCategory.pullFrame (Inner Manifold.Collars.planeCylinder) h.slot.f (x.profile c) =
      (installed (d := d) h.sort).profile c := by
  funext z
  have m := localReparam_mem z
  have j := h.pos m
  have pull : TangleCategory.pullFrame (Inner Manifold.Collars.planeCylinder) h.slot.f (x.profile c) z =
      TangleCategory.pullFrame ChartSpace d.chart (x.profile c) (boxCoordinates z) := by
    refine ((localReparam_smoothGerm z).pullFrame_comp (LocalDiffeoAt.smoothAt j.regular)
        (x.profile c)).symm.trans ?_
    change (TangleCategory.pullFrame ChartSpace d.chart (x.profile c) _).comp
      (derivAt (Inner Manifold.Collars.planeCylinder) ChartSpace boxCoordinates z) = _
    rw [d_localReparam]
    rfl
  rw [pull]
  by_cases n : x.profile c (d.chart (boxCoordinates z)) = 0
  · rw [pullFrame_mono (b' := 0) n, pullFrame_zero]
    refine Eq.symm (by_contra fun i => ?_)
    obtain ⟨j, rfl, e⟩ := (coloredCrossing_support _ _ z).mp i
    exact ((h.support m _).mpr ⟨j, rfl, e.symm⟩) n
  obtain ⟨i, rfl, e⟩ := (h.support m _).mp n
  exact (h.jet m i e).trans (coloredCrossing_eval _ _ z e.symm).symm

end

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)}
    {d : P → CrossingChart M}

lemma CrossingChartPlot.slot (a : CrossingChartPlot d) (h : ∀ p, Fits (x p) (d p)) :
    Cylinder.PlacementPiecewiseSmooth (fun p => (h p).slot) := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  apply Cylinder.plotFilter_iff.mpr
  filter_upwards [PlotAt.assembled (A := ChartSpace) (B := Inner M) (P := P)
    (isCompact_univ.prod cp_unitBox) (fun z m => a.plot _ (unitBox_sub m.2))]
    with s i p u
  obtain ⟨ρ, j, r, b, e⟩ := u.factor
  rw [e]
  refine Cylinder.PlacementFamily.reparam (f := fun y => (h (s.i (ρ y))).slot) ?_ b
  intro z m
  have k :=
    (i (s.i ⟨z.1, m⟩, boxCoordinates z.2) ⟨trivial, localReparam_mem_box _⟩).smoothGermOn m ρ j
  have v :
      SmoothAt ((vec P.E).prod (Inner Manifold.Collars.planeCylinder)) ((vec P.E).prod ChartSpace)
      (fun z => (z.1, boxCoordinates z.2)) z :=
    smoothAt_fst.pair (PlotAt.post smoothAt_snd (localReparam_smoothGerm _))
  exact k.comp (x := z) (s := Prod.fst ⁻¹' s.v) (A := (vec P.E).prod
      (Inner Manifold.Collars.planeCylinder)) (B := (vec P.E).prod ChartSpace)
    (f := fun z => (z.1, boxCoordinates z.2)) v.smoothGermWithin m self_mem_nhdsWithin

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

abbrev endpointFrame (m : Framing) (b i : Bool) := (endpoints m b).points i

abbrev portSlot (k : Bool → ℝ) (m : Framing) (b i) (n : k i ≠ 0) :=
  (endpointFrame m b i).port b (k i) n

def collarChart (m : Framing) (b i : Bool) (v : PortCoordinates) : PortCoordinates :=
  (((endpointFrame m b i).chart v.1).val, v.2 + tip b)

lemma collarChart_zero (m : Framing) (b i) :
    collarChart m b i 0 = (footprint b i, tip b) := by
  change ((Subtype.val ((endpointFrame m b i).chart 0), 0 + tip b) : PortCoordinates) = _
  rw [FramedPoint.chart_zero, zero_add]
  exact Prod.ext (endpoints_y m b i) rfl

lemma endpoint_mem (b i) : (footprint b i, tip b) ∈ window :=
  have d : |tip b| < cutoffData.edge := by cases b <;> simpa [tip] using cutoffData.short
  pos_tip plus.val i b ▸ tip_window (d := plus) d i

lemma collarChart_window (m : Framing) (b i) : collarChart m b i 0 ∈ window :=
  collarChart_zero m b i ▸ endpoint_mem b i

lemma collarChart_half {k : Bool → ℝ} (m : Framing) (b i) (n : k i ≠ 0) (z : HalfCollar) :
    boxCoordinates ((portSlot k m b i n).half z) = collarChart m b i (inc b z) := by
  rw [Port.half, FramedPoint.port_chart, comp_apply]
  cases b
  · rw [show cylinderEnd false = Sum.inl from rfl, Cylinder.cylinder_rise_inl]
    rfl
  · rw [show cylinderEnd true = Sum.inr from rfl, Cylinder.cylinder_rise_inr]
    exact Prod.ext rfl (show -(z.2.val - 1) = -z.2.val + 1 from by ring)

lemma collarChart_wrong (m : Framing) {b b'} (t : b ≠ b') (i) (z : HalfCollar) :
    1 ≤ |(collarChart m b i (inc b' z)).2| := by
  have u := z.2.prop.1
  cases b <;> cases b'
  · contradiction
  · change _ ≤ |-z.2.val + -1|
    exact (by linarith : (1 : ℝ) ≤ -(-z.2.val + -1)).trans (neg_le_abs _)
  · change _ ≤ |z.2.val + 1|
    exact (by linarith : (1 : ℝ) ≤ z.2.val + 1).trans (le_abs_self _)
  · contradiction

def capResolution (m : Framing) (b i : Bool) : Plane → Plane :=
  Subtype.val ∘ (endpointFrame m b i).chart

lemma resolution_zero (m) (b i) : capResolution m b i 0 = footprint b i :=
  congrArg Subtype.val (endpointFrame m b i).chart_zero |>.trans (endpoints_y m b i)

lemma resolution_here (m) (b i) :
    LocalDiffeoAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2)
      (capResolution m b i) 0 :=
  followed (endpointFrame m b i).chart_positive.regular (oval_here _)

lemma resolution_frame (m) (b i) :
    (endpointFrame m b i).frame.comp (derivAt (TangleCategory.Euclidean 2)
        (TangleCategory.Euclidean 2) (capResolution m b i) 0) = .id ℝ Plane := by
  erw [capResolution, (oval_here _).smoothAt.d_comp (LocalDiffeoAt.smoothAt
        (endpointFrame m b i).chart_positive.regular), d_oval]
  exact (endpointFrame m b i).chart_frame

lemma collarChart_here (m) (b i) :
    LocalDiffeoAt PortSpace ChartSpace (collarChart m b i) (0 : PortCoordinates) :=
  followed ((resolution_here m b i).prod
    (((Manifold.Collars.IncreasingDiffeo.translate (tip b)).positive.pointwise 0).regular))
    ((pos_up.pointwise _).regular)

lemma collarChart_frame (m) (b i) (r : ℝ) (v : PortCoordinates) :
    (endpointFrame m b i).frame (show PortCoordinates from derivAt PortSpace ChartSpace
        (collarChart m b i) ((0 : Plane), r) v).1 = v.1 := by
  have n := FramedInsertion.mapsTangent_id ( (TangleCategory.Euclidean 2).prod R) ((0 : Plane), r) v
  have k := (n.fst.test (resolution_here m b i).smoothAt).pair
    (n.snd.add (FramedInsertion.mapsTangent_const R (tip b)))
  rw [show derivAt PortSpace ChartSpace (collarChart m b i) ((0 : Plane), r) v =
      (derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) (capResolution m b i) 0 v.1, v.2 + (0 : ℝ)) from
      (k.comp ⟨smoothGerm_up _, DFunLike.congr_fun (d_up _) _⟩).deriv_eq]
  exact DFunLike.congr_fun (resolution_frame m b i) v.1

lemma resolution_plot {m : P → Framing} (a : FramingPlot m) (p : P) (b i) :
    PlotAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2)
      (fun q => capResolution (m q) b i) p (0 : Plane) :=
  have n := branch_plot (e := fun _ => plus) a (PlotVal.const _) i
  (FramedPoint.chart_plot (c := fun q => endpointFrame (m q) b i) (n.spot p (tip b)).at_fixed
    (n.frame p (tip b)).at_fixed).then_smoothGerm (oval_here _).smoothAt

lemma collarChart_plot {m : P → Framing} (a : FramingPlot m) (p : P) (b i) :
    PlotAt PortSpace ChartSpace (fun q => collarChart (m q) b i) p (0 : PortCoordinates) := by
  have r : PlotAt PortSpace R (fun _ v => v.2 + tip b) p (0 : PortCoordinates) :=
    .const (smoothAt_snd.add (smoothAt_const _))
  exact (((resolution_plot a p b i).comp (A := PortSpace) (B := TangleCategory.Euclidean 2)
        (x := (0 : PortCoordinates)) (f := fun _ => Prod.fst) (.const smoothAt_fst)).pair
      r).then_smoothGerm
    (smoothGerm_up _)

def pullChart (d : CrossingChart M) (b i : Bool) : PortCoordinates → M.inside.X :=
  d.chart ∘ collarChart d.framing b i

lemma pull_plot {d : P → CrossingChart M} (a : CrossingChartPlot d) (p : P) (b i) :
    PlotAt PortSpace (Inner M) (fun q => pullChart (d q) b i) p (0 : PortCoordinates) :=
  (a.plot p (collarChart_window _ b i)).comp (A := PortSpace) (B := ChartSpace)
    (f := fun q => collarChart (d q).framing b i)
    (collarChart_plot a.transverseFrame p b i)

lemma resolution_sep {m : P → Framing} (a : FramingPlot m) (p : P) (b i) :
    ∀ᶠ z in 𝓝 (p, (0 : Plane)), ∀ j, capResolution (m z.1) b i z.2 = footprint b j →
      i = j ∧ z.2 = 0 := by
  have r := resolution_plot a p b i
  refine eventually_all.mpr fun j => ?_
  by_cases e : i = j
  · subst j
    filter_upwards [r.eventually_inj (resolution_here _ b i) continuous_fst.continuousAt
      continuous_snd.continuousAt tendsto_const_nhds] with z n t
    exact ⟨rfl, n (t.trans (resolution_zero ..).symm)⟩
  have n : capResolution (m p) b i 0 ≠ footprint b j := by
    rw [resolution_zero, ← endpoints_y standardFraming b i, ← endpoints_y standardFraming b j]
    exact fun n => e ((endpoints standardFraming b).sep (Subtype.ext n))
  filter_upwards [r.tendsto.eventually (eventually_ne_nhds n)] with z n t
  exact (n t).elim

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)} {d : P → CrossingChart M}

lemma pull_jet {m : Framing} {e : Offset} {b i} {r : ℝ}
    (t : ConstantNearEnds (branch m e i).framedPoint r) {u : ℝ} (a : Crossing.far r b (u + tip b)) :
    ((branch m e i).jet (u + tip b)).comp
      (derivAt PortSpace ChartSpace (collarChart m b i) ((0 : Plane), u)) =
      ContinuousLinearMap.fst ℝ Plane ℝ := by
  apply ContinuousLinearMap.ext; intro v
  let w : PortCoordinates := derivAt PortSpace ChartSpace (collarChart m b i) ((0 : Plane), u) v
  change ((branch m e i).framedPoint (u+tip b)).frame (w.1 - (branch m e i).slope (u+tip b) w.2) = _
  rw [t _ _ a, (branch m e i).slope_tail t a, zero_apply,
    sub_zero, branch_toe]
  exact collarChart_frame ..

lemma CrossingChartPlot.collarChart_mem (a : CrossingChartPlot d) (p : P) (b i) :
    ∀ᶠ z in 𝓝 (p, (0 : PortCoordinates)), collarChart (d z.1).framing b i z.2 ∈ window :=
  (collarChart_plot a.transverseFrame p b i).tendsto.eventually
    (window_open.eventually_mem (collarChart_window ..))

lemma pull_through (a : CrossingChartPlot d) (h : ∀ p, Fits (x p) (d p))
    (p : P) (b i) :
    ∀ᶠ z in 𝓝 (p, (0 : PortCoordinates)), ∀ c,
      TangleCategory.pullFrame PortSpace (pullChart (d z.1) b i) ((x z.1).profile c) z.2 =
        weightedAxis ((d p).weights i) c z.2 := by
  obtain ⟨r, u, t⟩ := (branch_plot a.transverseFrame a.offset i).constantNearEnds
  have v := u.max interiorRadius_shape
  have c : Tendsto (fun z => z.2.2 + tip b) (𝓝 (p, (0 : PortCoordinates))) (𝓝 (tip b)) := by
    have n : Tendsto (fun z => z.2.2 + tip b) (𝓝 (p, (0 : PortCoordinates))) (𝓝 (0+tip b)) :=
      continuous_snd.snd.continuousAt.add tendsto_const_nhds
    rwa [zero_add] at n
  have j : Tendsto (fun z => (z.1, z.2.1)) (𝓝 (p, (0 : PortCoordinates))) (𝓝 (p, (0 : Plane))) :=
    (continuous_fst.prodMk continuous_snd.fst).continuousAt
  filter_upwards [a.collarChart_mem p b i, (collarChart_plot a.transverseFrame p b i).smoothGerm,
    j.eventually (resolution_sep a.transverseFrame p b i),
    c.eventually (v.far b).nhds] with ⟨q, y, r'⟩ m sg sep f c
  change Crossing.far _ _ (r' + tip b) at f
  change ∀ j, capResolution (d q).framing b i y = _ → _ at sep
  have endPt j : Crossing.pos (d q).offset.val j (r' + tip b) = footprint b j :=
    pos_far _ _ _ _ (f.sub (le_max_right ..))

  change TangleCategory.pullFrame PortSpace (pullChart (d q) b i) ((x q).profile c) (y, r') =
    weightedAxis ((d p).weights i) c (y, r')
  rw [a.key p q]
  by_cases k : (d q).weights i = c ∧ y = 0
  · rcases k with ⟨rfl, rfl⟩
    simp only [weightedAxis, ite_true, axis, indicator_of_mem
      (show ((0:Plane),r') ∈ ({x : PortCoordinates | x.1=0}) from rfl)]
    rw [pullChart]
    change SmoothAt PortSpace ChartSpace (collarChart (d q).framing b i) (0, r') at sg
    rw [← sg.pullFrame_comp (LocalDiffeoAt.smoothAt ((h q).pos m).regular),
      pullFrame_mono (b' := fun _ => (branch (d q).framing (d q).offset i).jet (r'+tip b))
        ((h q).jet m i ((resolution_zero ..).trans (endPt i).symm))]
    exact pull_jet (t q) (f.sub (le_max_left ..))
  have z : (x q).profile c (pullChart (d q) b i (y, r')) = 0 := by
    by_contra n
    obtain ⟨j, cj, e⟩ := ((h q).support m c).mp n
    obtain ⟨rfl, y0⟩ := sep j (e.trans (endPt j))
    exact k ⟨cj, y0⟩
  rw [pullFrame_mono (b' := 0) z, pullFrame_zero]
  unfold weightedAxis
  split
  · rename_i e
    exact (indicator_of_notMem (show (y,r') ∉ {x : PortCoordinates | x.1 = 0}
      from fun l => k ⟨e, l⟩) _).symm
  · rfl

lemma portSection_iff {m : P → Framing} {k : P → Bool → ℝ} (h : ∀ p q, k p = k q) (u) :
    IsPortSection (fun p => Crossing.crossingSite (k p) (m p)) u ↔
      ∃ b i, ∃ n : ∀ p, k p i ≠ 0, u = fun p => portSlot (k p) (m p) b i (n p) := by
  obtain ⟨k, rfl⟩ : ∃ k' : Bool → ℝ, k = fun _ => k' :=
    ⟨_, funext fun p => h p P.point⟩
  constructor
  · rintro ⟨j, s, e⟩
    let g : Fin (count k) := j P.point
    let d := portIndex k g
    refine ⟨d.1, d.2, fun _ => d.2.prop, ?_⟩
    funext p
    exact (e p).trans (congrArg (Crossing.crossingSite k (m p)).port
      (show j p = g from Fin.ext (s p P.point)))
  · rintro ⟨b, i, n, rfl⟩
    obtain ⟨j, t⟩ := (portIndex k).surjective (b, ⟨i, n P.point⟩)
    refine ⟨fun _ => j, fun _ _ => rfl, fun p => ?_⟩
    exact congrArg (portAt k (endpoints (m p))) t.symm

lemma Fits.hits_bound {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {x : Term X g t s} {d : CrossingChart M} (h : Fits x d)
    {v} (m : v ∈ unitBox) (n : d.chart v ∉ range (insertionMap d))
    {c} (j : x.profile c (d.chart v) ≠ 0) :
    ∃ b i, d.weights i = c ∧ v = (footprint b i, tip b) := by
  obtain ⟨i, rfl, e⟩ := (h.support (unitBox_sub m) _).mp j
  rcases lt_trichotomy |v.2| 1 with l|l|l
  · exfalso
    exact n ⟨(⟨v.1, e.symm ▸ pos_mem _ _ _⟩, ⟨_, abs_lt.mp l⟩), rfl⟩
  · have b : ∃ b, v.2 = tip b := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp l with l|l
      · exact ⟨true, l⟩
      exact ⟨false, l⟩
    obtain ⟨b, t⟩ := b
    rw [t, pos_tip] at e
    exact ⟨b, i, rfl, Prod.ext e t⟩
  · exact (not_lt.mpr (abs_le.mpr m.2) l).elim

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
