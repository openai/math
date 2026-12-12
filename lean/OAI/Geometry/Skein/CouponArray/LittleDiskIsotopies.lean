import OAI.Geometry.Skein.CouponArray.EndCollars
import OAI.Geometry.Skein.CouponArray.Substitution
import OAI.Geometry.Skein.Cylinder.Reconstruction
import OAI.Geometry.Skein.FramedFamily.IsotopyStability
import OAI.Geometry.Skein.PhasedTangle.IsotopyTransport

/-!
Paths of disjoint little disks induce isotopies of the placed diagrams.
-/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Cylinder

open EnhancedSewing
variable {P Q : Topology.Prism} {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}
  {c : P → Background h M}

lemma extend_act_at (w : BackgroundPlot c) (p : P) (a : DecoratedTangle (c p)) :
    ∃ b : ∀ q, DecoratedTangle (c q), DecoratedTanglePlot b ∧ b p = a :=
  let ⟨F, _, f, _, e, _, _⟩ := w.trivialize P.cell p
  ⟨_, f.insert_plot (fun _ _ => a) (fun _ => .const _), by rw [e]; rfl⟩

lemma extend_act (w : BackgroundPlot c)
    (i : Q ⟶ P) (r : P ⟶ Q) (k : ∀ q, r (i q) = q)
    {a : ∀ q, DecoratedTangle (c (i q))} (ha : DecoratedTanglePlot a) :
    ∃ b : ∀ p, DecoratedTangle (c p), DecoratedTanglePlot b ∧ ∀ q, b (i q) = a q := by
  obtain ⟨F, G, f, g, _, _, e⟩ := w.trivialize P.cell P.point
  let x (q : Q) := (G (i q)).insert (fun _ => a q)
  have hx : DecoratedTanglePlot x :=
    (g.reindex (Topology.Prism.piecewiseLinear i)).insert_plot _ fun _ => ha
  refine ⟨_, f.insert_plot (fun p _ => x (r p)) (fun _ => hx.reindex
        (Topology.Prism.piecewiseLinear r)), ?_⟩
  intro q
  rw [k]
  exact congrArg (fun u => Insertion.insert u (fun _ => a q)) (e (i q)).2

lemma hasTangleFamilies : HasTangleFamilies := by
  intro P c
  obtain ⟨a⟩ := c.feasible P.point
  obtain ⟨b, w, _⟩ := extend_act_at c.boundaries.pp _ a
  exact ⟨⟨_, Tangle.fromIsPlot P.cell w⟩⟩

lemma hasConfigTransport : HasConfigTransport := by
  intro Q x hx
  let y := VertexLabel.ofDiskConfig x hx
  let z : LabelPair (Q.prod Q) :=
    (y.pull (Topology.Prism.fst Q Q), y.pull (Topology.Prism.snd Q Q))
  let i := Topology.Prism.liftProd (𝟙 Q) (𝟙 Q)
  have e (q) : y.diskConfigAt q = x q := VertexLabel.round ..
  let v (q : Q) : Diagram.Tangle (boundary z (i q)) :=
    ⟨WiredDiagram.vertical (x q), (e q).symm, (e q).symm, rfl⟩
  have hv : WiredDiagram.plot.IsPlot (fun q => (v q).toWiredDiagram) :=
    hx.map (Topology.AffinePlot.Map.piece WiredDiagram.vertical_map)
  obtain ⟨b, hb, k⟩ :=
    extend_act z.pp i (Topology.Prism.fst Q Q) (fun _ => rfl) (Tangle.actIsPlot Q.cell hv)
  let t (p : Q.prod Q) : Diagram.Tangle (boundary z p) := Tangle.fromAct (b p)
  refine ⟨fun p => (t p).toWiredDiagram, Tangle.fromIsPlot (Topology.Prism.cell _) hb,
    fun a b => ⟨(Tangle.bot_eq _).trans (e a), (Tangle.top_eq _).trans (e b), Diagram.Tangle.empty _⟩,
    fun q => ?_⟩
  have l : t (i q) = v q := by dsimp [t]; rw [k,Tangle.fromAct_act]
  exact congrArg Tangle.toWiredDiagram l

def gridOperations := gridAction hasTangleFamilies

end

end OAI.Geometry.Skein.CouponArray.Diagram

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Cylinder

def BoxPlacement.embedding (a : Diagram.BoxPlacement) : Rect Manifold.Collars.planeDisk Manifold.Collars.planeDisk :=
  ⟨DiskPlace.place a.disk, a.strip⟩

lemma BoxPlacement.embedding_place (a : Diagram.BoxPlacement) : a.embedding.placement = a.place :=
  Manifold.Collars.OrientedEmbedding.ext_fun (funext fun z => openCylinder_inj
      (a.openCylinder_f z).symm)

def cylinderInclusion : OpenInclusion InfiniteCylinder smoothBox :=
  ⟨infiniteCylinderVal, infiniteCylinder_isLocalDiffeomorph,
    fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (without_expected_type congrArg Prod.snd h)⟩

lemma infiniteCylinder_vanishesOutside {x : BoxCoordinates} (h : x ∉ range cylinderInclusion.f) :
    1 ≤ ‖x.1‖ :=
  le_of_not_gt fun l => h ⟨(⟨_, (in_disk _).mpr l⟩, x.2), rfl⟩

lemma post_send_inj {m n} {A : OpenManifold m} {B : OpenManifold n} (p : OpenInclusion A B) :
    Injective p.push :=
  LeftInverse.injective (g := pull A p.f) (p.pull_push ·)

def ofFrame {m} (A : OpenManifold m) : Frame A →+ Field A where
  toFun w := makeField w 1
  map_zero' := rfl
  map_add' _ _ := Field.ext rfl (mul_one _).symm

lemma drawPen_zero {m} (A : OpenManifold m) {w : Frame A} {x} (h : w x = 0) :
    ofFrame A w x = 0 := Fiber.ext h rfl

lemma pick_infiniteCylinder (t : WireFrame) :
    pull InfiniteCylinder cylinderInclusion.f (ofFrame smoothBox t) =
      makeField (t ∘ infiniteCylinderVal) 1 :=
  Field.ext (back_infiniteCylinder t) rfl

lemma infiniteCylinder_sent {c : Diagram.Boundary} (u : Diagram.Tangle c) :
    cylinderInclusion.push u.act.flat.field = ofFrame smoothBox u.wire := by
  rw [Tangle.act, ExtendedDecoration.act_extendedDecoration]
  exact (cylinderInclusion.eq_send (pick_infiniteCylinder _) fun _ h =>
    drawPen_zero smoothBox (u.side (infiniteCylinder_vanishesOutside h))).symm

lemma infiniteCylinder_root (c : Diagram.Boundary) :
    cylinderInclusion.push c.edge.sourceMark = ofFrame smoothBox
      (straight (asDiskConfig c.1).frame) := by
  refine (cylinderInclusion.eq_send ?_ fun x h => drawPen_zero smoothBox
      (straight_eq_zero_iff.mpr ?_)).symm
  · rw [pick_infiniteCylinder, ← look_tip, gaugePull_one]
    rfl
  · exact Classical.byContradiction fun e => not_lt.mpr (infiniteCylinder_vanishesOutside h)
      ((asDiskConfig c.1).inside _ e)

lemma infiniteCylinder_delta {c : Diagram.Boundary} (u : Diagram.Tangle c) :
    cylinderInclusion.push (u.act.flat.field - c.edge.sourceMark) = ofFrame smoothBox u.delta := by
  rw [map_sub, infiniteCylinder_sent, infiniteCylinder_root, DiagramData.delta, u.bot_eq, map_sub]

def ProductScale.embedding (a : ProductScale) : OpenInclusion smoothBox smoothBox :=
  ⟨a.f, a.isLocalDiffeomorph, LeftInverse.injective a.inv_cancel⟩

lemma ProductScale.sent (a : ProductScale) (t : WireFrame) :
    a.embedding.push (ofFrame smoothBox t) = ofFrame smoothBox (a.push t) :=
  a.embedding.push_inv a.inv_cancel a.f_inv _

lemma infiniteCylinder_embedding (a : Diagram.BoxPlacement) (p : Field InfiniteCylinder) :
    cylinderInclusion.push (a.embedding.push p) = a.productScale.embedding.push
      (cylinderInclusion.push p) := by
  rw [Rect.push, ← OpenInclusion.push_seq, ← OpenInclusion.push_seq]
  rfl

lemma acts_on_sample {ι : Type} [Finite ι] {c : ι → Diagram.Boundary} {d : Diagram.Boundary}
    (r : ι → Diagram.BoxPlacement) (F : Insertion (fun i => (c i).signature) d.signature)
    (hp : ∀ i, F.placements i = (r i).place)
    (u : ∀ i, Diagram.Tangle (c i)) (v : Diagram.Tangle d) (h : F.insert (fun i => (u i).act) =
        v.act)
    (hv : v.delta = ∑ᶠ i, (r i).productScale.push (u i).delta) :
    Realizes (a := fun i => (c i).edge) (b := d.edge)
      (fun i => (r i).embedding) 0 F := by
  let := Fintype.ofFinite ι
  refine Realizes.of_sample (fun i => (hp i).trans (BoxPlacement.embedding_place _).symm)
    (fun i => (u i).act) ?_ (map_zero _)
  rw [h, glueMarks, zero_add, add_comm, ← sub_eq_iff_eq_add]
  apply post_send_inj cylinderInclusion
  rw [infiniteCylinder_delta, hv]
  simp only [finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [infiniteCylinder_embedding, infiniteCylinder_delta, ProductScale.sent]

lemma total_subtype {ι G : Type} [Finite ι] [AddCommMonoid G] (p : ι → Prop) (f : ι → G) :
    total p f = ∑ᶠ i : Subtype p, f i := by
  let := Fintype.ofFinite (Subtype p)
  rw [total, finsum_eq_sum_of_fintype]
  exact Finset.sum_subtype _ (mem_collect p) _

open CouponArray (Labels ArrayIdx Cell LabelPair Bar BarFamily Layout VertexLabel)

variable {P Q : Topology.Prism} {a b : ArrayIdx}

abbrev pairBoundaryPrism (x : LabelPair P) : BoundaryPrism .bare Manifold.Collars.planeDisk P :=
  ⟨fun p => (boundary x p).edge, ⟨x.1.pp, x.2.pp⟩⟩

abbrev cellBoundaryPrism (x : Layout P a) (i : Cell a) : BoundaryPrism .bare Manifold.Collars.planeDisk P :=
  pairBoundaryPrism (x.frame.edge i)

theorem acts_on_tangles {f : BarFamily P a b} {x y} (e : gridOperations.Acts f x y) (j : Cell b)
    (p : P) :
    Realizes (a := fun i : (gridOperations.induce e j).used => (cellBoundaryPrism x i).get p)
      (b := (cellBoundaryPrism y j).get p)
      (fun i => ((f.eval p).rectangles i).embedding)
      0 ((gridOperations.induce e j).op p) := by
  obtain ⟨u⟩ := cellTangles_exists x p
  let z := GridAction.substitution hasTangleFamilies e j
  refine acts_on_sample (c := fun i : z.used => boundary (x.frame.edge i) p)
    (d := boundary (y.frame.edge j) p)
    (fun i => (f.eval p).rectangles i) (z.op p) ?_ (fun i => u i)
    ((GridAction.substitution hasTangleFamilies e j).applyTangles p u)
    (Substitution.act_applyTangles z p u).symm ?_
  · intro i
    rw [← GridAction.zone hasTangleFamilies e j p i.prop]
    exact (Substitution.place_zone z p i.prop).symm
  · rw [GridAction.render]
    exact ((f.eval p).mapGrid_delta (tangleGrid x.frame p u) j).trans (total_subtype _ _)

end

end OAI.Geometry.Skein.CouponArray.Diagram

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Cylinder

open CouponArray (DisjointTuple DiskTuple Disk surface HorizontalBar HeightTuple Bar BarFamily VertexLabel Layout)

variable {P : Topology.Prism} {ι : Type} {m n : ℕ}

namespace DiskPlace

lemma mem (d : LittleDisk Diagram.Plane) (z : surface.X) :
    z ∈ range (place d).f ↔ diskVal z ∈ d.openBall := by
  constructor
  · rintro ⟨x, rfl⟩
    exact (d.openBall_f _).mpr ((in_disk _).mp x.prop)
  · intro h
    exact ⟨⟨_, (in_disk _).mpr h⟩, Subtype.ext (d.f_inv _)⟩

lemma back_core (d : LittleDisk Diagram.Plane) {v w : DiskFrame}
    (h : ∀ x ∈ d.openBall, w x = pushMark d.toHomothety v x) :
    pullFrame surface (B := surface) (place d).f (w ∘ diskVal) = v ∘ diskVal := by
  have k (z) : (w ∘ diskVal) (f d z) = (pushMark d.toHomothety v ∘ diskVal) (f d z) :=
    h _ ((mem _ _).mp ⟨_, rfl⟩)
  funext z
  refine Eq.trans ((isLocalDiffeomorph d z).cancel.mpr (k z)) ?_
  rw [← back_diskVal, ← back_diskVal, (isLocalDiffeomorph d z).smoothAt.pullFrame_comp
      (isLocalDiffeomorph_diskVal _).smoothAt]
  rw [show diskVal ∘ f d = d.toHomothety.f ∘ diskVal from rfl,
    ← (isLocalDiffeomorph_diskVal z).smoothAt.pullFrame_comp (isLocalDiffeomorph_Y d.toHomothety _).smoothAt]

  have e : pushMark d.toHomothety⁻¹ (pushMark d.toHomothety v) = v := by
    rw [← pushMark_mul, inv_mul_cancel, pushMark_one]
  change pullFrame smoothPlane (B := smoothPlane) (d.toHomothety⁻¹)⁻¹.f _ = _ at e
  rw [inv_inv] at e
  rw [e]

end DiskPlace

def littleDiskPlacement (a : DisjointTuple (LittleDisk Diagram.Plane) ι) :
    DisjointPlacements (fun _ : ι => Manifold.Collars.planeDisk) Manifold.Collars.planeDisk where
  e i := DiskPlace.place (a.get i)
  disjointImages := fun _ _ ne => disjoint_left.mpr fun _ l r =>
    disjoint_left.mp (a.separated ne) (openBall_subset_closedBall ((DiskPlace.mem _ _).mp l))
      (openBall_subset_closedBall ((DiskPlace.mem _ _).mp r))

def familyPlacement (a : DiskTuple P ι) (p : P) :
    DisjointPlacements (fun _ : ι => Manifold.Collars.planeDisk) Manifold.Collars.planeDisk :=
  littleDiskPlacement (a.eval p)

lemma cast_placement [Finite ι] (f : HorizontalBar (Disk P) m n) (x : Fin m → VertexLabel P)
    (j : Fin n)
    (a : DiskTuple P ι) (r : ι → Fin m)
    (h : ∀ i, f.hit (r i) j) (d : ∀ i, a.get i = f.put (h i))
    (surj : ∀ k, f.hit k j → k ∈ range r) (p : P) :
    (f.cast x j).conf p = (familyPlacement a p).conf (fun i => (x (r i)).conf p) := by
  have pp (x : VertexLabel P) : (x.conf p).w = (x.diskConfigAt p).frame ∘ diskVal :=
    (extendFrame_val _).symm
  have zone (i) : (a.eval p).get i = (f.eval p).hor.zone (r i) := by
    change (a.get i).get p = (f.eval p).zone (r i)
    rw [Incidence.mapAlgebra (f := (f.eval p).toIncidence) (h i), d]
    rfl
  refine DisjointPlacements.sets_unique ?_ (DisjointPlacements.sets ..)
  refine ⟨fun i => ?_, fun hz => ?_⟩
  · rw [pp, pp, f.diskConfigAt_cast]
    apply DiskPlace.back_core ((a.eval p).get i)
    rw [zone]
    exact fun _ hz => HorizontalPlacement.mark_at (h i) (openBall_subset_closedBall hz)
  · rw [pp, f.diskConfigAt_cast]
    apply HorizontalPlacement.mark_out
    intro k hk hz'
    obtain ⟨i, rfl⟩ := surj k hk
    apply hz
    exact mem_iUnion.mpr ⟨i, (DiskPlace.mem ((a.eval p).get i) _).mpr (zone i ▸ hz')⟩

lemma cast_littleDisks (a : DiskTuple P (Fin m)) (x : Fin m → VertexLabel P) (p : P) :
    (a.horizontalBar.cast x 0).conf p = (familyPlacement a p).conf (fun i => (x i).conf p) :=
  cast_placement a.horizontalBar x 0 a id (fun _ => trivial) (fun _ => rfl)
    (fun i _ => ⟨i, rfl⟩) p

variable (a : DiskTuple P (Fin m)) (b : HeightTuple P n)
    {x : Layout P (m, n)} {y : Layout P (1, 1)}

lemma hitBar_edge (e : gridOperations.Acts (a.hitBar b) x y) (p : P) :
    (cellBoundaryPrism y (0, 0)).get p = (familyPlacement a p).boundary
      (fun i => Boundary.bare ((x.frame i 0).conf p) ((x.frame i (Fin.last _)).conf p)) := by
  cases e
  exact Boundary.bare_ext (cast_littleDisks a _ p) (cast_littleDisks a _ p)

lemma acts_on_littleDisks (e : gridOperations.Acts (a.hitBar b) x y) (p : P) :
    Realizes (a := fun i : (gridOperations.induce e (0, 0)).used => (cellBoundaryPrism x i).get p)
      (b := (cellBoundaryPrism y (0, 0)).get p)
      (fun i => ⟨(familyPlacement a p).e i.val.1, (b.get i.val.2).get p⟩)
      0 ((gridOperations.induce e (0, 0)).op p) := by
  suffices ∀ i, ((((a.hitBar b).eval p).rectangles i).embedding) =
      (⟨(familyPlacement a p).e i.1, (b.get i.2).get p⟩ : Rect Manifold.Collars.planeDisk Manifold.Collars.planeDisk) by
    simpa only [this] using acts_on_tangles e (0, 0) p
  intro i
  have hit : ((a.hitBar b).eval p).hit i (0, 0) := a.hit b i (0, 0)
  rw [Bar.rectangles, Incidence.mapAlgebra hit.1, Incidence.mapAlgebra hit.2]
  rfl

end

end OAI.Geometry.Skein.CouponArray.Diagram

/-! Paths through horizontal active placements. -/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Cylinder

open CouponArray (DisjointTuple DiskTuple)

abbrev LittleDisks := DisjointTuple (LittleDisk Diagram.Plane)

abbrev openUnitDisk := Metric.ball (0 : Diagram.Plane) 1

lemma unitDisk_iff (x : Diagram.Plane) : x ∈ openUnitDisk ↔ ‖x‖ < 1 := by
  rw [Metric.mem_ball, dist_zero_right]

lemma center_mem_openUnitDisk (d : LittleDisk Diagram.Plane) : d.c ∈ openUnitDisk :=
  (unitDisk_iff _).mpr (by linarith [d.bound, d.pos])

variable {ι : Type}

lemma unitDisk_move [Finite ι] (a b : ι → Diagram.Plane)
    (ai : Injective a) (bi : Injective b)
    (ha : ∀ i, a i ∈ openUnitDisk) (hb : ∀ i, b i ∈ openUnitDisk)
    (D : ι → Diagram.Plane →L[ℝ] Diagram.Plane) (hd : ∀ i, 0 < (D i).det) :
    ∃ r : CompactIsotopy smoothPlane, r.Within openUnitDisk ∧
      ∀ i, r.f 1 (a i) = b i ∧ derivAt smoothPlane smoothPlane (r.f 1) (a i) = D i := by
  have dim : 1 < Module.finrank ℝ Plane :=
    lt_of_lt_of_eq (by decide : 1 < 2) smoothPlane.atlas.dim.symm
  obtain ⟨r, h, f⟩ := AffineGerms.move dim Metric.isOpen_ball
    (convex_ball ..).isPreconnected a b ai bi ha hb D hd
  exact ⟨⟨r.f, r.start, r.smooth, r.support⟩, h, fun i => ⟨(f i).1, (f i).2.1⟩⟩

namespace LittleDiskPath

private lemma uniform {f : ℝ → ℝ} (hf : Continuous f) (g : ∀ t, 0 < f t) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t : UnitSeg, ε < f t := by
  obtain ⟨t, _, h⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)) hf.continuousOn
  exact (eventually_lt_nhds (g t)).mono fun _ he u => lt_of_lt_of_le he (h u.prop)

lemma exists_commonRadius [Finite ι] (f : ℝ → ι → Diagram.Plane)
    (cf : ∀ i, Continuous fun t => f t i)
    (hf : ∀ t i, f t i ∈ openUnitDisk) (fi : ∀ t, Injective (f t)) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∀ i (t : UnitSeg), ‖f t i‖ + ε ≤ 1) ∧
      ∀ i j, i ≠ j → ∀ t : UnitSeg, ε + ε < dist (f t i) (f t j) := by
  rw [eventually_and, eventually_all, eventually_all]
  constructor
  · intro i
    have e := uniform (continuous_const.sub (cf i).norm)
      (fun t => sub_pos.mpr ((unitDisk_iff _).mp (hf t i)))
    filter_upwards [e] with ε h t
    exact (add_lt_of_lt_sub_left (h t)).le
  · intro i
    rw [eventually_all]
    intro j
    by_cases h : i = j
    · exact .of_forall fun _ k => (k h).elim
    have e := uniform (((cf i).dist (cf j)).div_const 2)
      (fun t => half_pos (dist_pos.mpr ((fi t).ne h)))
    filter_upwards [e] with ε u _ t
    linarith [u t]

def ofCommonRadius (c : ι → Diagram.Plane) {ε : ℝ} (pe : 0 < ε)
    (b : ∀ i, ‖c i‖ + ε ≤ 1)
    (d : ∀ i j, i ≠ j → ε + ε < dist (c i) (c j)) : Diagram.LittleDisks ι where
  get i := ⟨⟨_, _, pe⟩, b i⟩
  separated := by
    intro i j ne
    refine disjoint_left.mpr fun x u v => (d i j ne).not_ge
      ((dist_triangle (c i) x (c j)).trans (add_le_add ?_ ?_))
    · rw [dist_comm, dist_eq_norm]
      exact (Homothety.mem_closedBall _ _).mp u
    · rw [dist_eq_norm]
      exact (Homothety.mem_closedBall _ _).mp v

def center (a : Diagram.LittleDisks ι) (i : ι) := (a.get i).c

lemma inj (a : Diagram.LittleDisks ι) : Injective (center a) :=
  fun i j h => Classical.byContradiction fun ne => disjoint_left.mp (a.separated ne)
    (a.get i).center
    (show center a i ∈ _ from h.symm ▸ (a.get j).center)

def smoothStep (x : ℝ) : UnitSeg :=
  ⟨Real.smoothTransition x,
    Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma left {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 :=
  Subtype.ext (Real.smoothTransition.zero_of_nonpos h)

lemma right {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 :=
  Subtype.ext (Real.smoothTransition.one_of_one_le h)

lemma smooth_comp {f : ℝ → ℝ} {x} (hf : SmoothAt R R f x) :
    SmoothAt R R (fun t => (smoothStep (f t)).val) x :=
  hf.post _ Real.smoothTransition.contDiff _

lemma interpolated_subset {a b : LittleDisk Diagram.Plane} (c : b.c = a.c) (r : b.r ≤ a.r)
    (t : UnitSeg) :
    (AffineInterpolation.interpolatedDisk b a t).closedBall ⊆ a.closedBall := by
  intro x h
  rw [Homothety.mem_closedBall] at h ⊢
  change ‖x - AffineInterpolation.val b.c a.c t‖ ≤ AffineInterpolation.val b.r a.r t at h
  rw [c, AffineInterpolation.fixed] at h
  exact h.trans ((AffineInterpolation.mono r le_rfl _).trans_eq (AffineInterpolation.fixed ..))

lemma interpolated_disjoint (a b : Diagram.LittleDisks ι) (c : center b = center a)
    (r : ∀ i, (b.get i).r ≤ (a.get i).r) (t : UnitSeg)
    {i j} (ne : i ≠ j) :
    Separation.away (AffineInterpolation.interpolatedDisk (b.get i) (a.get i) t)
      (AffineInterpolation.interpolatedDisk (b.get j) (a.get j) t) :=
  Disjoint.mono (interpolated_subset (congrFun c i) (r i) t)
    (interpolated_subset (congrFun c j) (r j) t) (a.separated ne)

lemma smooth [Finite ι] (a b : Diagram.LittleDisks ι) :
    ∃ f : ℝ → Diagram.LittleDisks ι, f 0 = a ∧ f 1 = b ∧
    ∀ i (t : ℝ), Homothety.SmoothFamilyAt R (fun x => ((f x).get i).toHomothety) univ t := by
  obtain ⟨r, h, r1⟩ := unitDisk_move (center a) (center b) (inj a) (inj b)
    (fun i => center_mem_openUnitDisk (a.get i)) (fun i => center_mem_openUnitDisk (b.get i))
    (fun _ => .id ℝ Diagram.Plane) (fun _ => by
      change 0 < LinearMap.det (LinearMap.id (R := ℝ) (M := Diagram.Plane))
      simp)
  let y (t : ℝ) (i : ι) : Plane := r.f t (center a i)
  have ys i (t : ℝ) : SmoothAt R smoothPlane (fun x => y x i) t :=
    (r.smoothAt _).comp (smoothAt_id.pair (smoothAt_const _))
  have u := exists_commonRadius y
    (fun i => continuous_iff_continuousAt.mpr fun x => (ys i x).continuous)
    (fun t i => h.maps t (center_mem_openUnitDisk (a.get i)))
    (fun t => (r.f t).injective.comp (inj a))
  have v : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, ε < (a.get i).r ∧ ε < (b.get i).r :=
    eventually_all.mpr fun i => (eventually_lt_nhds (a.get i).pos).and
      (eventually_lt_nhds (b.get i).pos)
  obtain ⟨ε, ⟨⟨ce, de⟩, radii⟩, pos⟩ :=
    ((u.and v).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)) |>.and
      (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  let k (t : UnitSeg) := ofCommonRadius (y t) pos (fun i => ce i t) (fun i j n => de i j n t)
  have ka : center (k 0) = center a := funext fun _ => congrFun r.start _
  have kb : center (k 1) = center b := funext fun i => (r1 i).1
  let disk (t : ℝ) (i : ι) : LittleDisk Plane := AffineInterpolation.interpolatedDisk
    (AffineInterpolation.interpolatedDisk ((k (smoothStep (3*t-1))).get i) (a.get i) (smoothStep (1-3*t)))
    (b.get i) (smoothStep (3*t-2))
  have sep (t : ℝ) : Pairwise (fun i j => Separation.away (disk t i) (disk t j)) := by
    intro i j ne
    unfold disk
    rcases le_total (3*t) 1 with l|l
    · rw [left (show 3*t-2 ≤ 0 by linarith), AffineInterpolation.interpolatedDisk_zero,
          AffineInterpolation.interpolatedDisk_zero,
          left (show 3*t-1 ≤ 0 by linarith)]
      exact interpolated_disjoint a (k 0) ka (fun i => (radii i).1.le) _ ne
    rw [left (show 1-3*t ≤ 0 by linarith), AffineInterpolation.interpolatedDisk_zero,
        AffineInterpolation.interpolatedDisk_zero]
    rcases le_total (3*t) 2 with m|m
    · rw [left (show 3*t-2 ≤ 0 by linarith), AffineInterpolation.interpolatedDisk_zero,
          AffineInterpolation.interpolatedDisk_zero]
      exact (k _).separated ne
    · rw [right (show 1 ≤ 3*t-1 by linarith)]
      exact interpolated_disjoint b (k 1) kb (fun i => (radii i).2.le) _ ne
  refine ⟨fun t => ⟨disk t, sep t⟩, DisjointTuple.ext (fun i => ?_), DisjointTuple.ext
      (fun i => ?_), ?_⟩
  · change disk 0 i = _
    unfold disk
    rw [left (show 3*(0 : ℝ)-2 ≤ 0 by norm_num), AffineInterpolation.interpolatedDisk_zero,
        right (show 1 ≤ 1-3*(0 : ℝ) by norm_num),AffineInterpolation.interpolatedDisk_one]
  · change disk 1 i = _
    unfold disk
    rw [right (show 1 ≤ 3*(1 : ℝ)-2 by norm_num), AffineInterpolation.interpolatedDisk_one]
  · intro i t
    have sb : SmoothAt R R (fun x : ℝ => 3*x) t := (smoothAt_const _).mul smoothAt_id
    have sk : Homothety.SmoothFamilyAt R
        (fun x : ℝ => ((k (smoothStep (3*x-1))).get i).toHomothety) univ t :=
      ⟨((ys i _).comp (smooth_comp (sb.sub (smoothAt_const _)))).smoothGermWithin, (smoothAt_const (A := R) (B := R) ε).smoothGermWithin⟩
    exact AffineInterpolation.isSmoothFamily (P := R) (s := univ) (p := t)
      (a := fun x : ℝ => AffineInterpolation.interpolatedDisk ((k (smoothStep (3*x-1))).get i) (a.get i) (smoothStep (1-3*x)))
      (b := fun _ => b.get i) (t := fun x : ℝ => smoothStep (3*x-2))
      (AffineInterpolation.isSmoothFamily (P := R) (s := univ) (p := t) (a := fun x : ℝ => (k (smoothStep (3*x-1))).get i)
        (b := fun _ => a.get i) (t := fun x : ℝ => smoothStep (1-3*x)) sk (Homothety.smoothFamilyAt_const _)
        (smooth_comp ((smoothAt_const _).sub sb)).smoothGermWithin)
      (Homothety.smoothFamilyAt_const _) (smooth_comp (sb.sub (smoothAt_const _))).smoothGermWithin

end LittleDiskPath

theorem littleDisks_path [Finite ι] (a b : Diagram.LittleDisks ι) :
    ∃ x : DiskTuple Topology.Prism.interval ι, x.eval 0 = a ∧ x.eval 1 = b := by
  obtain ⟨f, l, r, h⟩ := LittleDiskPath.smooth a b
  have m (i) (t : ℝ) (ht : t ∈ Topology.Prism.interval.s) :
      Homothety.SmoothFamilyAt (vec ℝ) (fun x => ((f x).get i).toHomothety) Topology.Prism.interval.s t :=
    let k :=
      (h i t).comp (i := id) (A := R) smoothAt_id.smoothGermWithin ht (.of_forall fun _ => trivial)
    ⟨k.c, k.r⟩
  exact ⟨⟨fun i => ⟨fun t => (f t.val).get i,
      Topology.AffinePlot.Admissible.isPlot (hs := Topology.Prism.interval.cell) (g := fun x => (f x).get i) (m i)⟩,
      fun {_ _} ne t => (f t.val).separated ne⟩, l, r⟩

end

end OAI.Geometry.Skein.CouponArray.Diagram
