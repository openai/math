import OAI.Geometry.Skein.WeightedTangle.Crossing.Braids
import OAI.Geometry.Skein.WeightedTangle.SingleWeight

/-!
Weighted strands determine a crossing tangle and its boundary sites. The model also realizes the
straight strands.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

variable {I : Type} [Finite I]

lemma pullFrame_cylinderEnd (r : Bool → EndpointConfig I) (e : Bool) :
    pullFrame DiskManifold (cylinderEnd e) (BoundaryFrame (boundary r)) = (r e).spots.w := by
  cases e
  · exact Cylinder.point_plus_inl _ (r true).spots
  · exact Cylinder.point_plus_inr (r false).spots _

lemma boundaryFrame_cylinderEnd_ne_zero (r : Bool → EndpointConfig I) (e : Bool)
    (y : Manifold.Collars.DiskPoint) :
    BoundaryFrame (boundary r) (cylinderEnd e y) ≠ 0 ↔ ∃ i, (r e).pt i = y :=
  ((localDiffeoAt_cylinderEnd _ _).same (congrFun (pullFrame_cylinderEnd r e) y)).symm.trans ((r e).supp y)

lemma boundary_patch (r : Bool → EndpointConfig I) (e : Bool) (i : I) :
    pullFrame (TangleCategory.Euclidean 2) (cylinderEnd e ∘ ((r e).points i).chart)
      (BoundaryFrame (boundary r)) 0 =
      .id ℝ Plane := by
  have s : SmoothAt (TangleCategory.Euclidean 2) DiskManifold ((r e).points i).chart 0 :=
    LocalDiffeoAt.smoothAt (FramedPoint.chart_positive _).regular
  erw [← s.pullFrame_comp (localDiffeoAt_cylinderEnd _ _).smoothAt, pullFrame_cylinderEnd, pullFrame_eq,
    FramedPoint.chart_zero]
  erw [(r e).eval i]
  exact FramedPoint.chart_frame _

variable (k : I → ℝ) (r : Bool → EndpointConfig I)

abbrev Part (c : ℝ) := {i : I // k i = c}

def part (c : ℝ) (e : Bool) : EndpointConfig (Part k c) :=
  ⟨fun i => (r e).points i, (r e).sep.comp Subtype.val_injective⟩

abbrev strandBoundary (c : ℝ) := boundary (part k r c)

lemma boundary_mergesWeights :
    MergesWeights (fun c => BoundaryFrame (strandBoundary k r c)) (BoundaryFrame (boundary r)) where
  disjointWeights c d := cylinderBoundary_induction _ (by
    intro e y h j
    obtain ⟨i, a⟩ := (boundaryFrame_cylinderEnd_ne_zero _ _ _).mp h
    obtain ⟨z, b⟩ := (boundaryFrame_cylinderEnd_ne_zero _ _ _).mp j
    have E : i.val = z.val := (r e).sep (a.trans b.symm)
    exact i.prop.symm.trans ((congrArg k E).trans z.prop))
  any := cylinderBoundary_induction _ (by
    intro e y c h
    obtain ⟨i, rfl⟩ := (boundaryFrame_cylinderEnd_ne_zero _ _ _).mp h
    apply (localDiffeoAt_cylinderEnd _ _).cancel.mp
    erw [pullFrame_cylinderEnd, pullFrame_cylinderEnd, (part k r c e).eval i, (r e).eval i]
    rfl)
  none := cylinderBoundary_induction _ (by
    intro e y h
    by_contra j
    obtain ⟨i, rfl⟩ := (boundaryFrame_cylinderEnd_ne_zero _ _ _).mp j
    exact (boundaryFrame_cylinderEnd_ne_zero (part k r (k i)) e _).mpr ⟨⟨i, rfl⟩, rfl⟩ (h _))

structure WeightedStrands (v : I → Strand) : Prop where
  ends : ∀ e i, (v i).framedPoint (tip e) = (r e).points i
  sep : ∀ x i j, k i = k j → (v i).position x = (v j).position x → i = j

variable {k r} {v : I → Strand}

omit [Finite I] in
lemma Braid.weightedStrands (a : Braid I) (h : r = a.endpoints) (k) :
    WeightedStrands k r a.strands :=
  ⟨by rw [h]; exact fun _ _ => rfl, fun _ _ _ _ e => a.sep _ e⟩

def WeightedStrands.braid (p : WeightedStrands k r v) (c : ℝ) : Braid (Part k c) :=
  ⟨fun i => v i, fun x i j h => Subtype.ext (p.sep x _ _ (i.prop.trans j.prop.symm) h)⟩

omit [Finite I] in
lemma WeightedStrands.foot (p : WeightedStrands k r v) (c : ℝ) :
    part k r c = (p.braid c).endpoints :=
  funext fun e => EndpointConfig.ext (funext fun i => (p.ends e i).symm)

def WeightedStrands.act (p : WeightedStrands k r v) (c : ℝ) :
    DecoratedTangle (strandBoundary k r c) :=
  (p.braid c).act _ (p.foot c)

lemma WeightedStrands.support (p : WeightedStrands k r v) (c : ℝ) (z : Manifold.Collars.DiskPoint ×
      Band) :
    frame (p.act c) z ≠ 0 ↔ ∃ i, k i = c ∧ (v i).position z.2.val = z.1 := by
  rw [WeightedStrands.act, Braid.frame]
  refine ((p.braid c).support _).trans ?_
  exact ⟨fun ⟨i, h⟩ => ⟨i, i.prop, h⟩, fun ⟨_, j, h⟩ => ⟨⟨_, j⟩, h⟩⟩

lemma WeightedStrands.off (p : WeightedStrands k r v) (c : ℝ) (h : c ∉ range k) :
    frame (p.act c) = 0 := by
  funext z
  by_contra b
  obtain ⟨_, m, _⟩ := (p.support c z).mp b
  exact h ⟨_, m⟩

lemma WeightedStrands.finiteWeights (p : WeightedStrands k r v) :
    FiniteWeights (fun c => frame (p.act c)) :=
  (Set.finite_range k).subset fun c h => by_contra fun n => h (p.off c n)

lemma Braid.disjointWeights (a : Braid I) (p : WeightedStrands k r a.strands) :
    DisjointWeights (fun c => WeightedTangle.frame (p.act c)) := by
  intro c d z h j
  obtain ⟨i, rfl, x⟩ := (p.support c z).mp h
  obtain ⟨i', rfl, y⟩ := (p.support d z).mp j
  exact congrArg k (a.sep _ (x.trans y.symm))

variable (k r)

abbrev Realizable (r : Bool → EndpointConfig I) := ∃ a : Braid I, r = a.endpoints

abbrev PortIndices := Bool × {i : I // k i ≠ 0}

abbrev count := Nat.card (PortIndices k)

def portIndex : Fin (count k) ≃ PortIndices k := (Finite.equivFin (PortIndices k)).symm

def portAt (j : PortIndices k) : Port Manifold.Collars.planeCylinder :=
  ((r j.1).points j.2).port j.1 (k j.2) j.2.prop

omit [Finite I] in
lemma portAt_center (j : PortIndices k) :
    (portAt k r j).center = cylinderEnd j.1 ((r j.1).pt j.2) :=
  FramedPoint.port_center ..

omit [Finite I] in
lemma portAt_sep : Injective (fun j => (portAt k r j).center) := by
  rintro ⟨e, i⟩ ⟨d, t⟩ h
  simp only [portAt_center, cylinderEnd_eq_iff] at h
  obtain ⟨rfl, h⟩ := h
  exact Prod.ext rfl (Subtype.ext ((r e).sep h))

lemma portAt_mark (j : PortIndices k) :
    pullFrame (Manifold.Collars.euclidean 2).toOpenManifold (portAt k r j).chart
      (BoundaryFrame (strandBoundary k r ((portAt k r j).weight))) 0 = .id ℝ Plane :=
  boundary_patch (part k r (k j.2)) j.1 ⟨j.2, rfl⟩

def braidSite (u : Realizable r) : WeightedTangle.Site Manifold.Collars.planeCylinder where
  boundary := boundary r
  fiber := strandBoundary k r
  mergesWeights := boundary_mergesWeights k r
  count := count k
  port i := portAt k r (portIndex k i)
  injective_center := (portAt_sep k r).comp (portIndex k).injective
  marked _ := portAt_mark k r _
  covers := by
    intro c hc
    apply cylinderBoundary_induction
    intro e y h
    obtain ⟨i, rfl⟩ := (boundaryFrame_cylinderEnd_ne_zero _ _ _).mp h
    obtain ⟨j, hj⟩ := (portIndex k).surjective (e, ⟨i, fun t => hc (i.prop.symm.trans t)⟩)
    refine ⟨j, ?_⟩
    rw [hj]
    exact ⟨i.prop, portAt_center ..⟩
  realizable := by
    obtain ⟨a, h⟩ := u
    let p := a.weightedStrands h k
    exact ⟨p.act, a.disjointWeights p, p.finiteWeights⟩

variable {k r}

def WeightedStrands.coloredTangle (p : WeightedStrands k r v) (u : Realizable r) :
    ColoredTangle (braidSite k r u) :=
  ⟨p.act, p.finiteWeights⟩

lemma WeightedStrands.coloredTangle_support (p : WeightedStrands k r v) (u : Realizable r)
    (c : ℝ) (z : Manifold.Collars.DiskPoint × Band) :
    (p.coloredTangle u).profile c z ≠ 0 ↔ ∃ i, k i = c ∧ (v i).position z.2.val = z.1 :=
  p.support c z

lemma WeightedStrands.coloredTangle_eval (p : WeightedStrands k r v) (u : Realizable r)
    (i : I) (x : Band) :
    (p.coloredTangle u).profile (k i) ((v i).position x.val, x) = (v i).jet x.val :=
  (Braid.frame (p.braid (k i)) _ (p.foot (k i)) ((v i).position x.val, x)).trans
    ((p.braid (k i)).eval ⟨i, rfl⟩ x.val)

variable {P : Topology.Prism}

lemma coloredTangle_plot {v : P → I → Strand} (w : ∀ i, StrandPlot (fun p => v p i))
    {r : P → Bool → EndpointConfig I} (u : ∀ p, Realizable (r p))
    (t : ∀ p, WeightedStrands k (r p) (v p)) :
    ColoredTanglePlot (fun p => (t p).coloredTangle (u p)) :=
  ⟨fun c => braid_plot (a := fun p => (t p).braid c) (fun i => w i) (fun p => (t p).foot c),
   (Set.finite_range k).subset fun c h => by_contra fun n => h
     (funext fun p => (t p).off c n)⟩

lemma FramedPoint.port_chart (e : Bool) (c : ℝ) (h : c ≠ 0) (b : FramedPoint) :
    (b.port e c h).chart = cylinderEnd e ∘ b.chart := rfl

lemma FramedPoint.wt_port (e : Bool) (c : ℝ) (h : c ≠ 0) (b : FramedPoint) :
    (b.port e c h).weight = c := rfl

lemma FramedPoint.out_port (e : Bool) (c : ℝ) (h : c ≠ 0) (b : FramedPoint) :
    (b.port e c h).out = e := rfl

lemma FramedPoint.port_plot (e : Bool) (c : ℝ) (h : c ≠ 0)
    (b : P → FramedPoint)
    (hy : PlotVal (TangleCategory.Euclidean 2) (fun q => (b q).y))
    (hf : PlotVal FrameSpace (fun q => (b q).frame)) :
    PortPlot (fun q => (b q).port e c h) := by
  refine ⟨fun p q => ⟨
    ((b p).wt_port e c h).trans ((b q).wt_port e c h).symm,
    ((b p).out_port e c h).trans ((b q).out_port e c h).symm⟩,
    fun p => ?_⟩
  rw [show (fun q => ((b q).port e c h).chart) = (fun q u => cylinderEnd e ((b q).chart u)) from
    funext fun _ => FramedPoint.port_chart ..]
  exact (FramedPoint.chart_plot (hy p) (hf p)).then_smoothGerm (localDiffeoAt_cylinderEnd e _).smoothAt

omit [Finite I] in
lemma portAt_plot (k : I → ℝ)
    {a : P → Braid I} (w : ∀ i, StrandPlot (fun p => (a p).strands i))
    {r : P → Bool → EndpointConfig I} (h : ∀ p, r p = (a p).endpoints)
    (j : PortIndices k) :
    PortPlot (fun p => portAt k (r p) j) := by
  rw [funext h]
  exact FramedPoint.port_plot _ _ _ (fun p => ((a p).endpoints j.1).points j.2)
    (fun p => ((w j.2).spot p (tip j.1)).at_fixed)
    (fun p => ((w j.2).frame p (tip j.1)).at_fixed)

lemma braidSite_plot (k : I → ℝ)
    {a : P → Braid I} (w : ∀ i, StrandPlot (fun p => (a p).strands i))
    {r : P → Bool → EndpointConfig I} (h : ∀ p, r p = (a p).endpoints) :
    SitePlot (fun p => braidSite k (r p) ⟨a p, h p⟩) where
  sig := (braid_plot (a := a) w h).background
  realizable := by
    let t p := (a p).weightedStrands (h p) k
    exact ⟨fun p => ⟨(t p).coloredTangle ⟨a p, h p⟩, (a p).disjointWeights (t p)⟩,
        coloredTangle_plot (k := k) (v := fun p => (a p).strands) (r := r)
      w (fun p => ⟨a p, h p⟩) t⟩
  count _ _ := rfl
  port i fi := by
    change P → Fin (count k) at i
    change PortPlot (fun p => portAt k (r p) (portIndex k (i p)))
    have : i = fun _ => i P.point := funext fun _ => Fin.ext (fi ..)
    rw [this]
    exact portAt_plot k (a := a) w h _

end

end OAI.Geometry.Skein.WeightedTangle.Crossing

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

open _root_.CategoryTheory

/-- Cross-section blackboard matrix, on coordinates y,z. -/
def standardFrame : FrameMap where
  toFun v := pair (v 1, -v 0)
  map_add' := by
    intro u v
    rw [← map_add]
    exact congrArg pair (Prod.ext rfl (neg_add _ _))
  map_smul' := by
    intro c v
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg pair (Prod.ext rfl (smul_neg c (v 0)).symm)
  cont := by fun_prop

lemma standardFrame_det : standardFrame.det = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, b]
  simp [standardFrame, pair_fst, pair_snd]

structure Framing where
  frame : Bool → ℝ → FrameMap
  pos : ∀ i x, 0 < (frame i x).det
  smooth : ∀ i, ContDiff ℝ ∞ (frame i)
  constantNearEnds : ∃ r, InteriorRadius r ∧ ∀ i, ConstantNearEnds (frame i) r

def standardFraming : Framing where
  frame _ _ := standardFrame
  pos _ _ := by rw [standardFrame_det]; exact zero_lt_one
  smooth _ := contDiff_const
  constantNearEnds := ⟨_, interiorRadius_shape, fun _ _ _ _ => rfl⟩

variable {P Q : Topology.Prism}

structure FramingPlot (m : P → Framing) : Prop where
  frame : ∀ i p x, PlotAt R FrameSpace (fun q => (m q).frame i) p x
  constantNearEnds : ∃ r, InteriorRadius r ∧ ∀ p i, ConstantNearEnds ((m p).frame i) r

lemma FramingPlot.const (m : Framing) : FramingPlot (fun _ : P => m) where
  frame i _ _ := .const (smoothAt_id.post _ (m.smooth i) rfl)
  constantNearEnds := let ⟨_, d, t⟩ := m.constantNearEnds; ⟨_, d, fun _ => t⟩

lemma FramingPlot.reindex {m : P → Framing} (w : FramingPlot m) (j : Q ⟶ P) :
    FramingPlot (fun q => m (j q)) where
  frame i _ _ := (w.frame i _ _).reindex j
  constantNearEnds := let ⟨_, d, t⟩ := w.constantNearEnds; ⟨_, d, fun _ => t _⟩

abbrev OffsetPlot (d : P → Offset) := PlotScalar (fun q => (d q).val)

lemma FramedPoint.ext {a b : FramedPoint} (e : a.y = b.y) (h : a.frame = b.frame) : a = b := by
  cases a; cases b; congr

def spot (m : Framing) (e : Offset) (i : Bool) (x : ℝ) : FramedPoint :=
  ⟨_, pos_mem e i x, m.frame i x, m.pos i x⟩

lemma InteriorRadius.max {r s} (a : InteriorRadius r) (b : InteriorRadius s) :
    InteriorRadius (max r s) :=
  ⟨lt_max_of_lt_left a.1, max_lt a.2 b.2⟩

lemma spot_constantNearEnds {m : Framing} (e : Offset) {i : Bool} {r : ℝ}
    (t : ConstantNearEnds (m.frame i) r) :
    ConstantNearEnds (spot m e i) (max r (3/4)) :=
  fun _ _ h => FramedPoint.ext
    ((pos_far e.val i _ _ (h.sub (le_max_right ..))).trans (pos_tip ..).symm)
    (t _ _ (h.sub (le_max_left ..)))

def branch (m : Framing) (e : Offset) (i : Bool) : Strand where
  framedPoint := spot m e i
  smooth_position := (pos_smooth i).comp (contDiff_const.prodMk contDiff_id)
  smooth := m.smooth i
  constantNearEnds := let ⟨_, d, t⟩ := m.constantNearEnds; ⟨_, d.max interiorRadius_shape, spot_constantNearEnds _ (t i)⟩

lemma branch_plot {m : P → Framing} {e : P → Offset}
    (w : FramingPlot m) (v : OffsetPlot e) (i) :
    StrandPlot (fun p => branch (m p) (e p) i) where
  spot _ _ := (v.use.prodVec PlotAt.identityMap).apply_smooth _ (pos_smooth i) (TangleCategory.Euclidean 2).atlas.dim
  frame := w.frame i
  constantNearEnds := let ⟨_, d, t⟩ := w.constantNearEnds
          ⟨_, d.max interiorRadius_shape, fun p => spot_constantNearEnds _ (t p i)⟩

lemma branch_sep (m : Framing) (e : Offset) (he : e.val ≠ 0) (x : ℝ) :
    Injective fun i => (branch m e i).position x := by
  have d : (branch m e false).position x ≠ (branch m e true).position x :=
    fun h => he ((pos_collision e.val x).mp (congrArg Subtype.val h)).2
  rintro (_|_) (_|_) h
  · rfl
  · exact (d h).elim
  · exact (d h.symm).elim
  · rfl

def crossing (m : Framing) (e : Offset) (he : e.val ≠ 0) : Braid Bool :=
  ⟨branch m e, branch_sep m e he⟩

def endpoints (m : Framing) : Bool → EndpointConfig Bool :=
  (crossing m plus plus_pos.ne').endpoints

lemma branch_toe (m : Framing) (e : Offset) (i t : Bool) :
    (branch m e i).framedPoint (tip t) = (endpoints m t).points i :=
  FramedPoint.ext ((pos_tip e.val i t).trans (pos_tip plus.val i t).symm) rfl

lemma endpoints_y (m : Framing) (t i : Bool) :
    ((endpoints m t).points i).y = footprint t i :=
  pos_tip plus.val i t

lemma crossing_foot (m : Framing) (e : Offset) (he : e.val ≠ 0) :
    endpoints m = (crossing m e he).endpoints :=
  funext fun t => EndpointConfig.ext (funext fun i => (branch_toe m e i t).symm)

def underlyingCrossing (m : Framing) (e : Offset) (he : e.val ≠ 0) :
    DecoratedTangle (boundary (endpoints m)) :=
  (crossing m e he).act _ (crossing_foot ..)

lemma underlyingCrossing_plot {m : P → Framing} {e : P → Offset}
    (w : FramingPlot m) (v : OffsetPlot e) (h : ∀ p, (e p).val ≠ 0) :
    DecoratedTanglePlot (fun p => underlyingCrossing (m p) (e p) (h p)) :=
  braid_plot (a := fun p => crossing (m p) (e p) (h p))
    (branch_plot w v) (fun _ => crossing_foot ..)

lemma endpoints_viable (m : Framing) : Realizable (endpoints m) :=
  ⟨crossing m plus plus_pos.ne', rfl⟩

def crossingSite (k : Bool → ℝ) (m : Framing) : WeightedTangle.Site Manifold.Collars.planeCylinder :=
  braidSite k (endpoints m) (endpoints_viable m)

lemma crossingSite_plot (k : Bool → ℝ) {m : P → Framing} (w : FramingPlot m) :
    SitePlot (fun p => crossingSite k (m p)) :=
  braidSite_plot k (a := fun p => crossing (m p) plus plus_pos.ne')
    (branch_plot w (e := fun _ => plus) (PlotVal.const _)) (fun _ => rfl)

abbrev Legal (k : Bool → ℝ) (e : Offset) := k false ≠ k true ∨ e.val ≠ 0

lemma planned {k : Bool → ℝ} {e : Offset} (m : Framing) (h : Legal k e) :
    WeightedStrands k (endpoints m) (branch m e) where
  ends _ _ := branch_toe ..
  sep x i j a b := by
    rcases h with h|h
    · cases i <;> cases j
      · rfl
      · exact (h a).elim
      · exact (h a.symm).elim
      · rfl
    · exact branch_sep m e h x b

def coloredCrossing (k : Bool → ℝ) (m : Framing) (e : Offset)
    (h : Legal k e) : ColoredTangle (crossingSite k m) :=
  (planned m h).coloredTangle (endpoints_viable m)

lemma coloredCrossing_plot (k : Bool → ℝ) {m : P → Framing} {e : P → Offset}
    (w : FramingPlot m) (v : OffsetPlot e) (h : ∀ p, Legal k (e p)) :
    ColoredTanglePlot (fun p => coloredCrossing k (m p) (e p) (h p)) :=
  coloredTangle_plot (branch_plot w v)
    (fun _ => endpoints_viable _) (fun p => planned _ (h p))

variable {k : Bool → ℝ} {m : Framing} {e : Offset}

lemma coloredCrossing_support (h : Legal k e) (c : ℝ) (z : Manifold.Collars.DiskPoint × Band) :
    (coloredCrossing k m e h).profile c z ≠ 0 ↔
      ∃ i, k i = c ∧ pos e.val i z.2.val = z.1.val := by
  rw [coloredCrossing, WeightedStrands.coloredTangle_support]
  apply exists_congr
  intro i
  apply and_congr Iff.rfl
  exact (Subtype.val_inj (a := (branch m e i).position z.2.val) (b := z.1)).symm

lemma coloredCrossing_eval (h : Legal k e) (i : Bool) (z : Manifold.Collars.DiskPoint × Band)
    (a : pos e.val i z.2.val = z.1.val) :
    (coloredCrossing k m e h).profile (k i) z = (branch m e i).jet z.2.val := by
  obtain ⟨y, x⟩ := z
  obtain rfl : y = (branch m e i).position x.val := Subtype.ext a.symm
  exact (planned m h).coloredTangle_eval (endpoints_viable m) i x

lemma coloredCrossing_disjointWeights (h : Legal k e) :
    DisjointWeights (coloredCrossing k m e h).profile ↔ e.val ≠ 0 := by
  constructor
  · intro j x
    let b : Band := ⟨0, by constructor <;> norm_num⟩
    let y : Manifold.Collars.DiskPoint := ⟨_, pos_mem e false 0⟩
    have t := j _ _ (y, b)
      ((coloredCrossing_support _ _ _).mpr ⟨false, rfl, rfl⟩)
      ((coloredCrossing_support _ _ _).mpr ⟨true, rfl,
        ((pos_collision ..).mpr ⟨rfl, x⟩).symm⟩)
    exact h.elim (· t) (· x)
  · intro he
    exact (crossing m e he).disjointWeights (planned m h)

def regularCrossing (k : Bool → ℝ) (m : Framing) (e : Offset) (he : e.val ≠ 0) :
    RegularTangle (crossingSite k m) :=
  ⟨coloredCrossing k m e (.inr he), (coloredCrossing_disjointWeights _).mpr he⟩

lemma Braid.mergesWeights {I : Type} [Finite I] (a : Braid I) {k : I → ℝ}
    {r : Bool → EndpointConfig I} (h : r = a.endpoints)
    (p : WeightedStrands k r a.strands) (u : Realizable r) :
    MergesWeights (p.coloredTangle u).profile (WeightedTangle.frame (a.act r h)) where
  disjointWeights := a.disjointWeights p
  any := by
    rintro ⟨y, x⟩ c j
    obtain ⟨i, rfl, t⟩ := (p.coloredTangle_support u c _).mp j
    change (a.strands i).position x.val = y at t
    subst y
    exact ((a.frame r h ((a.strands i).position x.val, x)).trans (a.eval i x.val)).trans
      ((p.coloredTangle_eval u i x).symm)
  none := by
    intro z j
    rw [Braid.frame]
    by_contra e
    obtain ⟨i, t⟩ := (a.support _).mp e
    exact (p.coloredTangle_support u _ _).mpr ⟨i, rfl, t⟩ (j _)

lemma coloredCrossing_mergesWeights (h : Legal k e) (he : e.val ≠ 0) :
    MergesWeights (coloredCrossing k m e h).profile (frame (underlyingCrossing m e he)) :=
  (crossing m e he).mergesWeights (crossing_foot m e he)
    (planned m h) (endpoints_viable m)

def resolvedCrossing (k : Bool → ℝ) (m : Framing) (e : Offset) (he : e.val ≠ 0) :
    ResolvedTangle (crossingSite k m) :=
  ⟨regularCrossing k m e he, underlyingCrossing m e he, coloredCrossing_mergesWeights (.inr he) he⟩

end

end OAI.Geometry.Skein.WeightedTangle.Crossing

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

variable {I : Type} [Finite I]

def FramedPoint.strand (b : FramedPoint) : Strand where
  framedPoint _ := b
  smooth_position := contDiff_const
  smooth := contDiff_const
  constantNearEnds := ⟨_, interiorRadius_shape, fun _ _ _ => rfl⟩

namespace EndpointConfig

def constantBraid (r : EndpointConfig I) : Braid I where
  strands i := (r.points i).strand
  sep _ := r.sep

omit [Finite I] in
theorem realizable (r : EndpointConfig I) : Realizable (fun _ => r) :=
  ⟨r.constantBraid, rfl⟩

def through (r : EndpointConfig I) : DecoratedTangle (boundary (fun _ => r)) :=
  r.constantBraid.act _ rfl

variable {J : Type} [Finite J]

theorem same_spots {r : EndpointConfig I} {s : EndpointConfig J}
    (e : I ≃ J) (h : ∀ i, s.points (e i) = r.points i) :
    r.spots = s.spots := by
  have p (i) : s.pt (e i) = r.pt i := congrArg FramedPoint.pt (h i)
  apply spot_ext
  funext x
  by_cases m : x ∈ TangleCategory.support r.spots.w
  · obtain ⟨i, rfl⟩ := (r.supp _).mp m
    rw [r.eval, ← p i, s.eval, h i]
  rw [not_not.mp m]
  symm
  by_contra n
  obtain ⟨j, rfl⟩ := (s.supp x).mp n
  obtain ⟨i, rfl⟩ := e.surjective j
  exact m ((r.supp _).mpr ⟨i, (p i).symm⟩)

end EndpointConfig

namespace Braid

def tangleAt (a : Braid I) (r : Bool → EndpointConfig I)
    (h : ∀ t, (a.endpoints t).spots = (r t).spots) : DecoratedTangle (boundary r) :=
  changeBoundary (a.act _ rfl) (by
    have e : boundary a.endpoints = boundary r := by
      unfold boundary edgePair; rw [h, h]
    exact congrArg BoundaryFrame e)

end Braid

/-- Actual wire is literally cut from this braid. -/
def Realizes {s : WeightedTangle.Boundary Manifold.Collars.planeCylinder} (a : DecoratedTangle s)
    (b : Braid I) :
    Prop :=
  ∀ z : Manifold.Collars.DiskPoint × Band, frame a z = b.w (z.1, z.2.val)

namespace Realizes

variable {s : WeightedTangle.Boundary Manifold.Collars.planeCylinder} {a : DecoratedTangle s}
  {b : Braid I}

lemma act (b : Braid I) (r) (h : r = b.endpoints) : Realizes (b.act r h) b :=
  b.frame r h

lemma tangleAt (b : Braid I) (r) (h) : Realizes (b.tangleAt r h) b := act b _ rfl

lemma through (r : EndpointConfig I) : Realizes r.through r.constantBraid :=
  act _ _ rfl

lemma underlyingCrossing (m : Framing) (e : Offset) (he) :
    Realizes (Crossing.underlyingCrossing m e he) (crossing m e he) :=
  act _ _ _

omit [Finite I] in
lemma support (h : Realizes a b) (x : Band) (y : Manifold.Collars.DiskPoint) :
    (y, x) ∈ TangleCategory.support (frame a) ↔ ∃ i, (b.strands i).position x.val = y := by
  change frame a (y, x) ≠ 0 ↔ _
  rw [h]
  exact b.support _

omit [Finite I] in
lemma eval (h : Realizes a b) (x : Band) (i) :
    frame a ((b.strands i).position x.val, x) = (b.strands i).jet x.val := by
  rw [h, b.eval]

end Realizes

lemma endpoints_swap (i) :
    (endpoints standardFraming true).points (!i) = (endpoints standardFraming false).points i :=
  FramedPoint.ext (by rw [endpoints_y, endpoints_y]; cases i <;> rfl) rfl

lemma endpoints_same (t) :
    (endpoints standardFraming false).spots = (endpoints standardFraming t).spots := by
  cases t
  · rfl
  · exact EndpointConfig.same_spots ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ endpoints_swap

def straightEnds := endpoints standardFraming false

def straight : DecoratedTangle (boundary (endpoints standardFraming)) :=
  straightEnds.constantBraid.tangleAt _ endpoints_same

lemma realizes_straight : Realizes straight straightEnds.constantBraid := Realizes.tangleAt _ _ _

lemma braidSite_singleWeight (r : Bool → EndpointConfig I) (k : ℝ) (u : Realizable r) :
    SingleWeight k (braidSite (fun _ => k) r u) := by
  intro c n
  funext x
  by_contra h
  have w : BoundaryFrame (strandBoundary (fun _ => k) r c) x ≠ 0 := h
  induction x using cylinderBoundary_induction with
  | _ t y =>
    obtain ⟨i, _⟩ := (boundaryFrame_cylinderEnd_ne_zero _ _ _).mp w
    exact n i.prop.symm

lemma regularCrossing_all (k) (m : Framing) (e : Offset) (he) :
    (regularCrossing k m e he).all = underlyingCrossing m e he :=
  frame_ext ((regularCrossing k m e he).mergesWeights.eq.trans (coloredCrossing_mergesWeights
        (.inr he) he).eq.symm)

end

end OAI.Geometry.Skein.WeightedTangle.Crossing
