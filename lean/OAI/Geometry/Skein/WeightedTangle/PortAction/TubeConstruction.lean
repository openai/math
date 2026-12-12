import OAI.Geometry.Skein.WeightedTangle.PortAction.PortTubes

/-!
Standard charts and contracting collars construct a regular system of port tubes.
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

namespace StrandCharts

open ThroughStrand
open ArcSubdivision (ambientOrientation transverseOrientation disk)
open FramedInsertion

private lemma segalTransport_tilt (x : Plane) :
    centralFrame.value x = Crossing.standardFrame x := by
  change Crossing.standardFrame (x-0) = _
  rw [sub_zero]

lemma segalTransport_center : centralFrame.value 0 = 0 := by
  rw [segalTransport_tilt, map_zero]

lemma segalTransport_norm (x : Plane) : ‖centralFrame.value x‖ = ‖x‖ := by
  rw [segalTransport_tilt, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
  change √(‖x 1‖^2 + ‖-x 0‖^2) = _
  rw [norm_neg, add_comm]

lemma segalTransport_disc (x : Plane) : centralFrame.value x ∈ disc ↔ x ∈ disc := by
  simp only [disc, Metric.mem_ball, dist_zero_right, segalTransport_norm]

def coordinates (x : Manifold.Collars.planeCylinder.inside.X) : PortCoordinates :=
  (centralFrame.value x.1.val, x.2.val)

abbrev tubeDomain := tube fullInterval

lemma segalTransport_inj : Injective centralFrame.value := by
  intro x y e
  rw [segalTransport_tilt, segalTransport_tilt] at e
  exact centralFrame.bijective.1 e

lemma coordinates_axis (x) : (coordinates x).1 = 0 ↔ x.1 = centralFrame.pt :=
  (by rw [← segalTransport_center, segalTransport_inj.eq_iff, segalTransport_center] : centralFrame.value x.1.val = 0 ↔ x.1.val = 0).trans
    (Subtype.val_inj (a := x.1) (b := centralFrame.pt))

lemma coordinates_positive :
    Manifold.Orientation.PreservesOrientation Manifold.Collars.planeCylinder.inside.orientation
      ArcSubdivision.ambientOrientation coordinates := by
  change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand
      Manifold.Collars.planeDisk.orientation) _ _
  rw [Manifold.Orientation.withBand_eq]
  exact (Crossing.oval_positive.comp centralFrame.value_positive).prod
    Manifold.Orientation.positive_band_val

lemma coordinates_inj : Injective coordinates :=
  fun _ _ e => Prod.ext (Subtype.ext (segalTransport_inj (congrArg Prod.fst e)))
    (Subtype.ext (congrArg Prod.snd e))

lemma coordinates_in (x) : coordinates x ∈ tubeDomain :=
  ⟨(segalTransport_disc _).mpr x.1.prop, x.2.prop⟩

lemma coordinates_onto {z} (hz : z ∈ tubeDomain) : z ∈ range coordinates :=
  ⟨(⟨centralFrame.affineChart z.1, (segalTransport_disc _).mp
    (by rw [centralFrame.value_affineChart]; exact hz.1)⟩, ⟨z.2,hz.2⟩),
    Prod.ext (centralFrame.value_affineChart _) rfl⟩

lemma coordinates_flip (x) :
    coordinates (Cylinder.flipBand Manifold.Collars.planeDisk x) = inversion (coordinates x) := rfl

lemma verticalArc_frame :
    frame verticalArc = pullFrame (Inner Manifold.Collars.planeCylinder)
      (B := Manifold.Collars.planeDisk.toOpenManifold) Prod.fst spots.w :=
  congrArg Field.frame (Cylinder.ExtendedDecoration.act_through (unphasedBoundary spots))

lemma segalTransport_d (y : Manifold.Collars.planeDisk.X) :
    derivAt Manifold.Collars.planeDisk.toOpenManifold ArcSubdivision.disk (centralFrame.value ∘
        Subtype.val) y = centralFrame.frame := by
  have e := (LocalDiffeoAt.smoothAt (centralFrame.value_positive.regular _)).d_comp
    (LocalDiffeoAt.smoothAt (Crossing.oval_positive.regular y))
  erw [centralFrame.d_value, Crossing.d_oval] at e
  exact e

lemma coordinates_frame :
    pullFrame (Inner Manifold.Collars.planeCylinder) (B := PortSpace) coordinates axis =
      frame verticalArc := by
  rw [verticalArc_frame]
  funext x
  have t : x.1 ∈ spots.sites ↔ (coordinates x).1 = 0 :=
    Finset.mem_singleton.trans (coordinates_axis x).symm
  unfold pullFrame TangleCategory.FramedPoints.w
  split_ifs with h
  · rw [ArcSubdivision.span_axis (t.mp h)]
    have e :=
      (smoothAt_fst (A := ArcSubdivision.disk)).d_comp (LocalDiffeoAt.smoothAt
          (coordinates_positive.regular x))
    rw [d_fst] at e
    have d :=
      (LocalDiffeoAt.smoothAt ((Crossing.oval_positive.comp centralFrame.value_positive).regular
            _)).d_comp
      (smoothAt_fst (A := Manifold.Collars.planeDisk.toOpenManifold) (z := x) (B := openBand))
    erw [segalTransport_d] at d
    exact e.symm.trans d
  · rw [not_not.mp (mt ArcSubdivision.axis_support.mp (mt t.mpr h))]
    rfl

private lemma atInput : Nonempty Manifold.Collars.planeCylinder.inside.X :=
  ⟨(centralFrame.pt, ⟨0, by constructor <;> norm_num⟩)⟩

attribute [local instance] atInput

def chart : PortCoordinates → Manifold.Collars.planeCylinder.inside.X := invFun coordinates

lemma unaryFunctor {z} (hz : z ∈ tubeDomain) : coordinates (chart z) = z :=
  invFun_eq (coordinates_onto hz)

lemma chart_coordinates (x) : chart (coordinates x) = x :=
  coordinates_inj (unaryFunctor (coordinates_in x))

lemma chart_pos {z} (hz : z ∈ tubeDomain) :
    Manifold.Orientation.PreservesOrientationAt ArcSubdivision.ambientOrientation
      Manifold.Collars.planeCylinder.inside.orientation chart z :=
  (coordinates_positive.pointwise _).of_comp_left coordinates_inj
    (((Manifold.Orientation.PreservesOrientation.identity ArcSubdivision.ambientOrientation).pointwise z).germ
        (((chartDomain_open strand none).eventually_mem hz).mono
      (fun _ hy => (unaryFunctor hy).symm)))

lemma chart_frame {z} (hz : z ∈ tubeDomain) :
    pullFrame PortSpace (B := Inner Manifold.Collars.planeCylinder) chart (frame verticalArc) z =
      axis z := by
  rw [← coordinates_frame, (LocalDiffeoAt.smoothAt (chart_pos hz).regular).pullFrame_comp
    (LocalDiffeoAt.smoothAt (coordinates_positive.regular _))]
  have e : coordinates ∘ chart =ᶠ[𝓝 z] id :=
    ((chartDomain_open strand none).eventually_mem hz).mono (fun _ hy => unaryFunctor hy)
  rw [pullFrame_germ axis e, pullFrame_id]

lemma chart_flip {z} (hz : z ∈ tubeDomain) :
    Cylinder.flipBand Manifold.Collars.planeDisk (chart z) = chart (inversion z) := by
  have k : inversion z ∈ tubeDomain :=
    chartDomain_flip (s := strand) (t := none) |>.mpr hz
  refine coordinates_inj ?_
  rw [coordinates_flip, unaryFunctor hz, unaryFunctor k]

lemma chart_spine (x : Manifold.Collars.planeCylinder.inside.X) :
    ∃ z ∈ tubeDomain, chart z = x ∧
      (x.1 = centralFrame.pt → z.1 = 0) :=
  ⟨_, coordinates_in x, chart_coordinates x, (coordinates_axis x).mpr⟩

def portCharts (P : Topology.Prism) :
    PortCharts (enumeratedSiteFamily (P := P)).showColor strand where
  chart _ _ := chart

lemma clean (p : P) : (portCharts P).Clean p verticalArc :=
  fun _ _ _ hz => chart_frame hz

lemma good (P : Topology.Prism) : (portCharts P).Good := by
  have e (p x) : ¬ (portCharts P).Core p x :=
    fun h => h 0 (Nat.zero_lt_succ _) ⟨_, coordinates_in x, chart_coordinates x⟩
  refine {
    validTube := fun _ => ⟨SmoothAlong.const (fun _ hz => LocalDiffeoAt.smoothAt (chart_pos hz).regular),
      fun _ _ hz => chart_pos hz⟩
    separate := ?_
    site := fun h => (e _ _ h).elim
    disjointNearCore := fun _ _ h => (e _ _ h).elim
    sample := ⟨SpatialAlgebra.constantFamilyObjectFamily P verticalArc, clean⟩
  }
  intro n m hn hm p z z' hz hz' t
  change n < 1 at hn
  change m < 1 at hm
  exact ⟨by omega, (unaryFunctor hz).symm.trans ((congrArg coordinates t).trans (unaryFunctor hz'))⟩

end StrandCharts

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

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

namespace TubeConstruction
open TubeContraction
open ArcSubdivision (OrientedChart)

/-- Complete a chart by limits at the cut. -/
def finish (f : TubeChart P M) (p : P) (z : PortCoordinates) : M.inside.X :=
  if _h : z.2 = 0 then
    letI : Nonempty M.inside.X := ⟨f p z⟩
    limUnder (𝓝[flanks] z) (f p)
  else f p z

lemma finish_flank (f : TubeChart P M) (p) {z} (hz : z ∈ flanks) :
    finish f p z = f p z :=
  dite_eq_right hz

lemma finish_germ {f g : TubeChart P M} {p : P}
    (k : OrientedChart M.inside g p TubeContraction.origin)
    (h : ∀ᶠ z in 𝓝 (p, TubeContraction.origin), z.2 ∈ flanks → f z.1 z.2 = g z.1 z.2) :
    uncurry (finish f) =ᶠ[𝓝 (p, TubeContraction.origin)] uncurry g := by
  filter_upwards [k.near, h, eventually_eventually_nhds.mpr h]
    with ⟨q, x⟩ a b d
  change finish f q x = g q x
  by_cases e : x.2 = 0
  swap
  · exact (finish_flank f q e).trans (b e)

  have := flanks_neBot x
  have j : Tendsto (f q) (𝓝[flanks] x) (𝓝 (g q x)) := by
    refine (a.localDiffeoAt.continuous.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    exact eventually_nhdsWithin_iff.mpr
      (((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually d).mono
        fun z k hz => (k hz).symm)
  let : Nonempty M.inside.X := ⟨f q x⟩
  rw [finish, dite_eq_left e]
  exact j.limUnder_eq

variable {H : Topology.Prismᵒᵖ} {x : ∀ i, EnumeratedSiteFamily (L i) H.unop}
  {s : EnumeratedSiteFamily M H.unop}
  {A : PartialOp x s}

abbrev face (a : A.UsedPort) (q : H.unop) (z : PortCoordinates) :=
  A.leg q a.arm.prop ((a.equivariantModels q).half (absoluteDepth z))

def joinHalfCharts (a b : A.UsedPort) (q : H.unop) (z : PortCoordinates) :=
  if z.2 < 0 then face a q z else face b q z

def joinedChart (a b : A.UsedPort) : TubeChart H.unop M := finish (joinHalfCharts a b)

abbrev operationFamily (A : PartialOp x s) := fun q => (A.admissibleOp q).toColoredOp

variable {a b : A.UsedPort}

lemma joinedChart_left {q} {z : PortCoordinates} (e : z.2 < 0) :
    joinedChart a b q z = face a q z :=
  (finish_flank _ _ e.ne).trans (ite_eq_left e)

lemma joinedChart_right {q} {z : PortCoordinates} (e : 0 < z.2) :
    joinedChart a b q z = face b q z :=
  (finish_flank _ _ e.ne').trans (ite_eq_right e.not_gt)

lemma face_near {p g c d}
    (r : AtInput (operationFamily A) p g c d a.arm a.equivariantModels) :
    ∀ᶠ z in 𝓝 (p, TubeContraction.origin),
      (if d then z.2.2 < 0 else 0 < z.2.2) → face a z.1 z.2 = g z.1 z.2 := by
  refine halfGerm_visit (r := fun z => face a z.1 z.2 = g z.1 z.2) d ?_
  filter_upwards [r.2.2] with z hz
  rw [face, absoluteDepth_inc]
  exact hz

lemma joinedChart_germ {p g c}
    (k : OrientedChart M.inside g p TubeContraction.origin)
    (r : AtInput (operationFamily A) p g c true a.arm a.equivariantModels)
    (u : AtInput (operationFamily A) p g c false b.arm b.equivariantModels) :
    uncurry (joinedChart a b) =ᶠ[𝓝 (p, TubeContraction.origin)] uncurry g := by
  refine finish_germ k ?_
  filter_upwards [face_near (a := a) r, face_near (a := b) u] with z n m h
  rcases lt_or_gt_of_ne h with e|e
  · exact (ite_eq_left e).trans (n e)
  · exact (ite_eq_right e.not_gt).trans (m e)

variable [Finite I]

/-- A cut point is exterior, through for every total input. -/
def Cut (A : PartialOp x s) (p : H.unop)
    (w : PortCoordinates → M.inside.X) (z : PortCoordinates) :=
  Off A.operationFamily p (w z) ∧
    ∀ u, pullFrame PortSpace w (frame (evalAt A.operationFamily p u)) z = axis z

lemma cut_of_exterior (p : H.unop) (w : PortCoordinates → M.inside.X) (z c)
    (h : w z ∈ Exterior (A.admissibleOp p).placements)
    (k : ∀ d, pullFrame PortSpace w ((A.admissibleOp p).profile d) z = WeightedTangle.weightedAxis c d z) :
    Cut A p w z := by
  refine ⟨fun i u e => h (mem_iUnion.mpr ⟨⟨i, u⟩, e⟩), ?_⟩
  intro u
  calc
    _ = pullFrame PortSpace w (gather (A.admissibleOp p).profile) z :=
      pullFrame_mono ((A.admissibleOp p).pack_exterior (fun i => u i) h)
    _ = pullFrame PortSpace w ((A.admissibleOp p).profile c) z :=
      ((A.admissibleOp p).disjointWeights.mergesWeights.back' (T := PortSpace) w).only (fun d e => (k d).trans
        (by rw [WeightedTangle.weightedAxis,ite_eq_right e.symm]; rfl))
    _ = _ := by rw [k,WeightedTangle.weightedAxis,ite_eq_left rfl]

lemma Cut.congr {p w z} (h : Cut A p w z)
    {w'} (e : w =ᶠ[𝓝 z] w') : Cut A p w' z :=
  ⟨e.self_of_nhds ▸ h.1, fun u => (pullFrame_germ _ e.symm).trans (h.2 u)⟩

lemma cut_near {p f c} (h : Seam (operationFamily A) p f c) :
    ∀ᶠ z in 𝓝 (p, TubeContraction.origin), z.2.2 = 0 → Cut A z.1 (f z.1) z.2 := by
  have i := ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
    (x := (p, TubeContraction.origin)))
  filter_upwards [i.eventually h.cut, h.through] with ⟨q, y, t⟩ j k e
  obtain rfl : t = 0 := e
  exact cut_of_exterior _ _ _ _ j (k j)

def Oriented (A : PartialOp x s) (w : TubeChart H.unop M) (p) (z) :=
  OrientedChart M.inside w p z ∧ (z.2 = 0 → Cut A p (w p) z)

lemma oriented_near (k : a.Joins b) (l : a.side = true) (r : b.side = false) (p) :
    ∀ᶠ z in 𝓝 (p, TubeContraction.origin), Oriented A (joinedChart a b) z.1 z.2 := by
  obtain ⟨_, h, u, v⟩ := seam_of_joinsInputs A.plot a.runs b.runs (k p)
  rw [a.out, l] at u
  rw [b.out, r] at v
  have d := ArcSubdivision.atInput_orientedChart h u
  have e := joinedChart_germ (a := a) (b := b) d u v
  filter_upwards [d.near, eventually_eventually_nhds.mpr e.symm, cut_near h] with z d' e' c
  exact ⟨d'.congr e', fun t => (c t).congr (ArcSubdivision.slice_eq e')⟩

variable {v : ScaleFamily}

def seamTube (a b : A.UsedPort) (v : ScaleFamily) : TubeChart (stageProductParameter H v) M :=
  fun p => joinedChart a b (basePt H v p) ∘ varyingContraction H v p

def Cutting (A : PartialOp x s) (w : TubeChart (stageProductParameter H v) M) :=
  ∀ p, ∀ z ∈ tube fullInterval, z.2 = 0 → Cut A (basePt H v p) (w p) z

def Inlet (a : A.UsedPort) (w : TubeChart (stageProductParameter H v) M) :=
  ∀ p, ∀ z ∈ halfTube a.side,
    A.leg (basePt H v p) a.arm.prop (PortTubes.varyingHalfTube a.equivariantModels v p z) = w p z

omit [Finite I] in
lemma seamTube_inlets (l : a.side = true) (r : b.side = false) (v : ScaleFamily) :
    Inlet a (seamTube a b v) ∧ Inlet b (seamTube a b v) := by
  constructor
  · intro p z hz
    rw [l] at hz
    exact (joinedChart_left (shrinks_half (scaleAt H v p) hz).2).symm
  · intro p z hz
    rw [r] at hz
    exact (joinedChart_right (shrinks_half (scaleAt H v p) hz).1).symm

lemma eventually_cutting (k : a.Joins b) (l : a.side = true) (r : b.side = false) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, (seamTube a b v).Regular (tube fullInterval) ∧
      Cutting A (seamTube a b v) := by
  filter_upwards [uniform_contraction (H := H) (p := Oriented A (joinedChart a b))
      (oriented_near k l r)] with v d
  refine ⟨⟨?_, fun p z hz =>
    (shrinkTube_positive _ hz.1).comp (d _ _ (tube_closed hz)).1.pos⟩, ?_⟩
  · exact (SmoothAlong.compact (zone_compact closedTube_compact) (fun ⟨p, z⟩ hz =>
      ((d p z hz).1.plot.reindex (basePt H v)).comp (shrinkTube_plot (scaleAt_plot H v) p z))).mono
      (fun _ hz => tube_closed hz)
  intro p z hz e
  obtain ⟨g, c⟩ := d p z (tube_closed hz)
  specialize c (by simp [varyingContraction, shrinkTube, e])
  refine ⟨c.1, fun u => ?_⟩
  rw [seamTube, ← (LocalDiffeoAt.smoothAt (shrinkTube_positive _ hz.1).regular).pullFrame_comp
      g.localDiffeoAt.smoothAt]
  exact (pullFrame_mono (b' := axis) (c.2 u)).trans (shrinkTube_axis _ hz.1)

lemma eventually_inlet {n : Fin s.n} (k : a.ConnectsToOutput n) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, Inlet a (PortTubes.varyingHalfTube (s.pin n) v) :=
  halfInterval_halfGerm (H := H) (p := fun p z =>
    A.leg p a.arm.prop ((a.equivariantModels p).half z) = (s.pin n p).half z)
    (fun p => (k.carries p).2.2) a.side

structure Serves (A : PartialOp x s) (v : ScaleFamily) : Prop where
  root (n : Fin s.n) : Inlet (A.source n) (PortTubes.varyingHalfTube (s.pin n) v)
  joinsInputs (a b : A.UsedPort) (k : a.Joins b) (l : a.side = true) (r : b.side = false) :
    (seamTube a b v).Regular (tube fullInterval) ∧ Cutting A (seamTube a b v)

lemma finite_tacks (A : PartialOp x s) : Finite A.UsedPort :=
  Finite.of_surjective
    (fun z : Σ i : A.dom, Fin (x i).n => PartialOp.UsedPort.mk z.1 z.2)
    (fun a => ⟨⟨a.arm, a.n⟩, rfl⟩)

lemma serves (A : PartialOp x s) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, Serves A v := by
  have := finite_tacks A
  have knots : ∀ᶠ v in ScaleFamily.smallScaleFilter, ∀ a b : A.UsedPort, a.Joins b →
      a.side = true → b.side = false →
      (seamTube a b v).Regular (tube fullInterval) ∧ Cutting A (seamTube a b v) := by
    simp only [eventually_all]
    exact fun _ _ => eventually_cutting
  filter_upwards [knots, eventually_all.mpr (fun n => eventually_inlet (A.source_joinsOutput n))]
    with _ k l
  exact ⟨l, k⟩

end TubeConstruction

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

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

namespace PortTubeSystem
open TubeContraction
variable {K : ChamberFamily.{0}} {H : Topology.Prismᵒᵖ}

def portCharts (c : ExtendedSitePresheaf K H) (v : ScaleFamily) :
    PortCharts (associatedBareSite (H, v) c) c.shape := by
  induction c using ExtendedSite.cases with
  | actor => exact StrandCharts.portCharts _
  | site _ x => exact PortTubes.portCharts x v

lemma rebase {H' : Topology.Prismᵒᵖ} {v w : ScaleFamily} (c : ExtendedSitePresheaf K H)
    (e : H ⟶ H') (j : v ⟶ w) :
    portCharts (c.pull e.unop) w = (portCharts c v).pull (productMap e j) := by
  induction c using ExtendedSite.cases with
  | actor => rfl
  | site i x =>
    refine congrArg (PortCharts.mk) ?_
    funext n h p
    exact congrArg (fun s => PortTubes.portHalfTube s
      (x.pin ⟨n, h⟩ (e.unop (basePt H' w p)))) (j.ok (Topology.Prism.right p)).symm

def tubeSystem (K : ChamberFamily.{0}) : TubeSystem K where
  portCharts := portCharts
  rebase := rebase
  validStrand _ _ := StrandCharts.good _
  verticalArc _ _ := StrandCharts.clean

lemma easy (c : ExtendedSitePresheaf K H) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, (tubeSystem K).ValidCharts c v := by
  induction c using ExtendedSite.cases with
  | actor => exact .of_forall ((tubeSystem K).validStrand H)
  | site i x => exact PortTubes.good x

lemma within (a : Port M) {ε : ℝ} (b) (s : Scale) (he : s.val < ε) :
    TubeSystem.WithinEquivariantModels a ε (PortTubes.portHalfTube s a) (halfTube b) := by
  intro z hz
  refine ⟨_, (absoluteDepth (shrinkTube s z)).2, (radialContraction_bound s _).trans he, ?_, rfl,
      ?_⟩
  · rw [absoluteDepth_depth (shrinks_half s hz)]
    exact (norm_snd_le (shrinkTube s z)).trans_lt
      ((shrinkTube_bound s (halfTube_closed b hz)).trans_lt he)
  exact fun e => (congrArg (radialContraction s) e).trans (radialContraction_zero s)

lemma approximatesPorts (K : ChamberFamily.{0}) : (tubeSystem K).ApproximatesPorts where
  spine _ _ := StrandCharts.chart_spine
  pure _ s a := PortTubes.clean (H := TubeSystem.pointPrism) (.const s) (SpatialAlgebra.constantFamilyObjectFamily _ a)
  tight j s n _ h := by
    filter_upwards [eventually_scale_lt TubeSystem.pointPrism h] with v hv p z hz
    exact within _ _ _ (hv p) z (PortTubes.deck_of_chartDomain
      (H := TubeSystem.pointPrism) (.const s) n.isLt hz)

lemma equivariant (K : ChamberFamily.{0}) :
    (tubeSystem (ChamberFamily.inputPoints K)).Equivariant := by
  intro H c v
  refine ⟨ExtendedSite.shape_minus c, reflection_surjective c v, ?_⟩
  induction c using ExtendedSite.cases with
  | actor => exact fun _ _ _ _ hz => StrandCharts.chart_flip hz
  | site i x =>
    intro n h _ p z _
    exact congrArg ((x.pin ⟨n, h⟩ (basePt H v p)).half)
      ((absoluteDepth_flip _).symm.trans (congrArg absoluteDepth (flip_shrinkTube (scaleAt H v p) z).symm))

lemma vent_pin (c : ExtendedSitePresheaf K H) (n : Fin c.interior.n) (v : ScaleFamily)
    (h : n.val < c.shape.count) :
    ((tubeSystem K).portCharts c v).chart h = PortTubes.varyingHalfTube (c.interior.pin n) v := by
  induction c using ExtendedSite.cases with
  | actor => exact Fin.elim0 n
  | site => rfl

end PortTubeSystem

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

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

namespace PortTubeSystem
open TubeContraction TubeConstruction

variable {K : ChamberFamily.{0}} {H : Topology.Prismᵒᵖ} [Finite I]
    {x : I → ExtendedSitePresheaf K H} {c : ExtendedSitePresheaf K H}
    (W : DecoratedOp x c) {v : ScaleFamily}

omit [Finite I] in
abbrev collapseStrands (x : I → ExtendedSitePresheaf K H) := Wiring.expand (Wiring.nonStrandVar (shapes x))

lemma shadow_line {t l} (e : W.wiring.Line t l) :
    W.underlyingOp.outline.Line t (collapseStrands x l) :=
  W.underlyingWiring.symm ▸ Wiring.line_erase _ e

lemma bound_interior (d : ExtendedSitePresheaf K H) (site : d.shape ≠ strand)
    {n} (h : n < d.shape.count) : n < d.interior.n := by
  rw [d.on_site site] at h
  exact h

lemma meets_inputs {w : TubeChart (stageProductParameter H v) c.chamber} {l}
    (matchup : ∀ a : W.underlyingOp.UsedPort, a.inputPort ∈ collapseStrands x l → Inlet a w) :
    Inlets ((tubeSystem K).orderedProfiles x v) (W.base v) l w := by
  intro i n m h u p z hz
  have g := (W.mem_dom.mp u).2
  let j : Fin (x i).interior.n := ⟨n, bound_interior _ g h⟩
  let a : W.underlyingOp.UsedPort := ⟨⟨i, u⟩, j⟩
  have k : a.inputPort.Pin (shapes x) a.side := (x i).interior_pin j

  have zm : z ∈ halfTube a.side := (congrArg tube k.axialInterval).le hz
  have e := vent_pin (x i) j v h
  calc
    _ = embeddingAt (W.base v) p u (PortTubes.varyingHalfTube a.equivariantModels v p z) :=
      congrArg _ (congrFun (congrFun e p) z)
    _ = _ := matchup a (Wiring.pin_expand k m) p z zm

lemma root_meets_inputs (r : Serves W.underlyingOp v) (site : c.shape ≠ strand)
    {n} (h : n < c.shape.count) :
    Inlets ((tubeSystem K).orderedProfiles x v) (W.base v) (W.wiring.root n)
      (((tubeSystem K).portCharts c v).chart h) := by
  let j : Fin c.interior.n := ⟨n, bound_interior _ site h⟩
  have e := Eq.trans (shadow_line W (W.wiring.root_line n)) (W.underlyingOp.outline_root j)
  rw [vent_pin c j v h]
  refine meets_inputs W (fun a m => ?_)
  rw [e] at m
  rw [PartialOp.UsedPort.inputPort_injective (List.mem_singleton.mp m)]
  exact r.root j

lemma works_of (r : Serves W.underlyingOp v)
    (hx : ∀ i, (tubeSystem K).ValidCharts (x i) v) (hc : (tubeSystem K).ValidCharts c v) :
    (tubeSystem K).Adapted W v := by
  by_cases site : c.shape = strand
  · exact (tubeSystem K).strand_adapted W site hx
  have s := (tubeSystem K).compatibleCharts W hx hc
  refine ⟨s, ?_⟩
  rintro (_ | n) l e h
  swap
  · cases e
    exact ⟨_, s.tubeOverLine_site_root site h (root_meets_inputs W r site h)⟩
  obtain ⟨a, b, k, ha, j⟩ := shadow_line W e
  have hb := Bool.eq_false_iff.mpr (fun p => k.side (ha.trans p.symm))
  obtain ⟨well, cut⟩ := r.joinsInputs a b k ha hb
  refine ⟨seamTube a b v, s.tubeOverLine_site site e h well
    (by intro _ e; cases e) (meets_inputs W ?_) ?_⟩
  · intro d m
    rw [← j] at m
    simp [PartialOp.UsedPort.inputPort_injective.eq_iff] at m
    rcases m with rfl|rfl
    · exact (seamTube_inlets ha hb v).1
    · exact (seamTube_inlets ha hb v).2
  · intro _ p z hz et
    have c := cut p z hz et
    exact ⟨c.1, fun u _ => c.2 u⟩

lemma works : ∀ᶠ v in ScaleFamily.smallScaleFilter, (tubeSystem K).Adapted W v := by
  filter_upwards [serves W.underlyingOp, eventually_all.mpr (fun i => easy (x i)),
    easy c] with v r hx hc
  exact works_of W r hx hc

lemma regular (K : ChamberFamily.{0}) : (tubeSystem K).EventuallyAdapted where
  validCharts := easy
  adapted := works

end PortTubeSystem

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
