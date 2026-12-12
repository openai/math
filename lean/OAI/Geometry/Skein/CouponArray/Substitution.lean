import OAI.Geometry.Skein.CouponArray.AffineIsotopies
import OAI.Geometry.Skein.CouponArray.ArrayMaps

/-!
Inserting labeled tangles into slots defines an action of grid substitutions.
-/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Cylinder Skein

variable {P Q : Topology.Prism} {ι κ : Type}

def BoxPlacement.plot : Topology.AffinePlot BoxPlacement :=
  ((LittleDisk.plot Diagram.Plane).prod (LittleDisk.plot ℝ)).induced fun x => (x.disk, x.strip)

namespace BoxPlacement

lemma valid {f : P → Diagram.BoxPlacement} :
    plot.IsPlot f ↔
    (LittleDisk.plot Diagram.Plane).IsPlot (BoxPlacement.disk ∘ f) ∧ (LittleDisk.plot ℝ).IsPlot
      (strip ∘ f) := by
  constructor
  · intro h
    exact ⟨h.map (Topology.AffinePlot.Map.piece (by intro _ _ _ _ _ _ _ h; exact h.1)),
      h.map (Topology.AffinePlot.Map.piece (by intro _ _ _ _ _ _ _ h; exact h.2))⟩
  · rintro ⟨h, k⟩
    exact Topology.AffinePlot.IsPlot.induce P.cell (h.prod k)

lemma valid_cover_iff {f : P → Diagram.BoxPlacement} :
    plot.IsPlot f ↔ ∀ᶠ p in plotFilter P.s,
      ∀ x ∈ p.s, ProductScale.IsSmoothFamily p.P (productScale ∘ f ∘ p.r) p.s x :=
  valid_cover P.cell _ (fun P s g => ∀ x ∈ s, ProductScale.IsSmoothFamily P (productScale ∘ g) s x)
    (fun _ _ => by constructor <;> rintro h; exact fun x hx => ⟨h.1 x hx, h.2 x hx⟩; exact ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩)

    (fun h k x hx => (h _ (k.maps hx)).comp (k.smooth _ hx) hx (k.near _))

lemma rectangular {f : P → Diagram.BoxPlacement} (h : plot.IsPlot f) :
    Rectangular (place ∘ f) :=
  ⟨⟨_, (valid.mp h).1⟩, ⟨_, (valid.mp h).2⟩, fun _ => lines _⟩

lemma of_lines {e : CouponArray.BoxPlacement} {d r} (h : HasFactors e d r) :
    place ⟨d, r⟩ = e :=
  Manifold.Collars.OrientedEmbedding.ext_fun (funext fun z => openCylinder_inj
    ((openCylinder_f ..).trans (Prod.ext (h z).1.symm (h z).2.symm)))

lemma of_rectangular {e : P → CouponArray.BoxPlacement} (h : Rectangular e) :
    ∃ f : P → Diagram.BoxPlacement, plot.IsPlot f ∧ ∀ p, place (f p) = e p :=
  let ⟨d, r, k⟩ := h
  ⟨fun p => ⟨d.get p, r.get p⟩, valid.mpr ⟨d.pp, r.pp⟩, fun p => of_lines (k p)⟩

lemma place_one : place 1 = .refl _ := Manifold.Collars.OrientedEmbedding.ext_fun one_f

lemma place_mul (a b : Diagram.BoxPlacement) : place (a*b) = b.place.comp a.place :=
  Manifold.Collars.OrientedEmbedding.ext_fun (a.mul_f b)

private lemma ext_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {a b : Homothety E} (h : ∀ x : E, ‖x‖ < 1 → a.f x = b.f x) : a = b := by
  have h0 := h 0 (by simp)
  rw [Homothety.zero_f, Homothety.zero_f] at h0
  obtain ⟨y, hy⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1/2 by norm_num)
  have e := h y (by rw [hy]; norm_num)
  rw [Homothety.f, Homothety.f, h0, add_right_inj] at e
  exact Homothety.ext h0 (smul_left_injective ℝ (norm_pos_iff.mp (by rw [hy]; norm_num)) e)

lemma place_inj : Injective place := by
  intro a b e
  have t (x : BoxCoordinates) (hx : x ∈ boxInterior) : a.productScale.f x = b.productScale.f x := by
    obtain ⟨z, rfl⟩ := openCylinder_range.symm.subset hx
    rw [← openCylinder_f, ← openCylinder_f]
    exact congrArg (fun v => openCylinderVal (v.f z)) e
  exact ext (ProductScale.ext
    (ext_scale fun y h => congrArg Prod.fst (t (y, 0) ⟨h, by change ‖(0 : ℝ)‖ < _; simp⟩))
    (ext_scale fun y h => congrArg Prod.snd (t (0,y) ⟨by change ‖(0:Diagram.Plane)‖ < _; simp,h⟩)))

end BoxPlacement

abbrev boundary (x : LabelPair P) (p : P) : Boundary := (x.1.conf p, x.2.conf p)

/-- Family of blanks at an edge label. -/
structure TangleFamily (x : LabelPair P) where
  get (p : P) : Diagram.Tangle (boundary x p)
  isPlot : WiredDiagram.plot.IsPlot (fun p => (get p).toWiredDiagram)

namespace TangleFamily

variable {x : LabelPair P}

lemma ext {a b : TangleFamily x} (e : ∀ p, a.get p = b.get p) : a = b := by
  cases a; cases b; cases funext e; rfl

lemma feasible (a : TangleFamily x) : x.Feasible :=
  fun p => ⟨(a.get p).act⟩

def pull (a : TangleFamily x) (r : Q ⟶ P) : TangleFamily (x.pull r) :=
  ⟨fun q => a.get (r q), a.isPlot.reindex (Topology.Prism.piecewiseLinear r)⟩

variable (hx : x.Feasible)

def name (a : TangleFamily x) : ObjectFamily (x.toColor (Rectangles .plain) hx) :=
  ⟨fun p => (a.get p).act, Tangle.actIsPlot P.cell a.isPlot⟩

def ofName (n : ObjectFamily (x.toColor (Rectangles .plain) hx)) : TangleFamily x :=
  ⟨fun p => Tangle.fromAct (n.get p), Tangle.fromIsPlot P.cell n.pp⟩

def nameEquiv : TangleFamily x ≃ ObjectFamily (x.toColor (Rectangles .plain) hx) where
  toFun := name hx
  invFun := ofName hx
  left_inv _ := ext fun _ => Tangle.fromAct_act _
  right_inv _ := ObjectFamily.ext fun _ => Tangle.act_fromAct _

end TangleFamily

structure BoundaryFamily (P : Topology.Prism) where
  boundaries : LabelPair P
  feasible : boundaries.Feasible

namespace BoundaryFamily

lemma ext {c d : Diagram.BoundaryFamily P} (e : c.boundaries = d.boundaries) : c = d := by
  cases c; cases d; cases e; rfl

def pull (c : Diagram.BoundaryFamily P) (r : Q ⟶ P) : Diagram.BoundaryFamily Q :=
  ⟨c.boundaries.pull r, c.feasible.pull r⟩

abbrev color (c : Diagram.BoundaryFamily P) : EdgeColor P := c.boundaries.toColor _ c.feasible

def ofColor (t : EdgeColor P) : Diagram.BoundaryFamily P := ⟨_, LabelPair.fromColor_feasible t⟩

def equiv (P : Topology.Prism) : Diagram.BoundaryFamily P ≃ EdgeColor P where
  toFun := color
  invFun := ofColor
  left_inv _ := ext (LabelPair.from_toColor ..)
  right_inv := LabelPair.to_fromColor

lemma sample (c : Diagram.BoundaryFamily P) (p : P) :
    Nonempty (Diagram.Tangle (boundary c.boundaries p)) :=
  (c.feasible p).map Tangle.fromAct

end BoundaryFamily

abbrev Substitution (b : ι → Diagram.BoundaryFamily P) (c : Diagram.BoundaryFamily P) :=
  Operation (fun i => (b i).color) c.color

namespace Substitution

variable {b : ι → Diagram.BoundaryFamily P} {c : Diagram.BoundaryFamily P}

def zone (z : Substitution b c) (p : P) {i} (h : i ∈ z.used) : BoxPlacement :=
  (BoxPlacement.of_rectangular (z.operationFamily.admissible ⟨i, h⟩).1).choose p

lemma zone_isPlot (z : Substitution b c) {i} (h : i ∈ z.used) :
    BoxPlacement.plot.IsPlot (fun p => zone z p h) :=
  (BoxPlacement.of_rectangular (z.operationFamily.admissible ⟨i, h⟩).1).choose_spec.1

lemma place_zone (z : Substitution b c) (p : P) {i} (h : i ∈ z.used) :
    (zone z p h).place = z.placement p h :=
  (BoxPlacement.of_rectangular (z.operationFamily.admissible ⟨i, h⟩).1).choose_spec.2 p

def applyTangles (z : Substitution b c) (p : P) (a : ∀ i, Diagram.Tangle
      (boundary (b i).boundaries p)) :
    Diagram.Tangle (boundary c.boundaries p) :=
  Tangle.fromAct ((z.op p).insert (fun i => (a i).act))

lemma act_applyTangles (z : Substitution b c) (p : P)
    (a : ∀ i, Diagram.Tangle (boundary (b i).boundaries p)) :
    (applyTangles z p a).act = (z.op p).insert (fun i => (a i).act) :=
  Tangle.act_fromAct _

def applyFamily [Finite ι] (z : Substitution b c) (a : ∀ i, TangleFamily (b i).boundaries) :
    TangleFamily c.boundaries :=
  TangleFamily.ofName c.feasible (z.evaluate fun i => (a i).name (b i).feasible)

lemma applyFamily_get [Finite ι] (z : Substitution b c) (a : ∀ i, TangleFamily (b i).boundaries)
    (p : P) :
    (applyFamily z a).get p = applyTangles z p (fun i => (a i).get p) := rfl

lemma ext {z w : Substitution b c} (u : z.used = w.used)
    (l : ∀ p i (h : i ∈ z.used) (k : i ∈ w.used), zone z p h = zone w p k)

    (m : ∀ p, ∃ a, applyTangles z p a = applyTangles w p a) :
    z = w := by
  have hp (p) (i) (h : i ∈ z.used) (k : i ∈ w.used) : z.placement p h = w.placement p k := by
    rw [← place_zone, ← place_zone, l p i h k]
  cases z; cases w; cases u
  congr 1
  refine OperationFamily.ext (fun p => ?_) (funext fun _ => funext fun _ =>
    Subsingleton.elim (α := Unit) _ _)
  obtain ⟨a, e⟩ := m p
  exact Insertion.insertionSample_ext (funext fun i => hp p i i.prop i.prop)
    (fun i => (a i).act)
    ((act_applyTangles _ p a).symm.trans ((congrArg Tangle.act e).trans (act_applyTangles _ p a)))

abbrev pull (z : Substitution b c) (r : Q ⟶ P) :
    Substitution (fun i => (b i).pull r) (c.pull r) :=
  Operation.pull z r

lemma zone_pull (z : Substitution b c) (r : Q ⟶ P) (q : Q) {i} (h : i ∈ z.used) :
    zone (pull z r) q h = zone z (r q) h :=
  BoxPlacement.place_inj ((place_zone ..).trans (place_zone z _ h).symm)

lemma applyTangles_pull (z : Substitution b c) (r : Q ⟶ P) (q : Q) (a) :
    applyTangles (pull z r) q a = applyTangles z (r q) a := rfl

abbrev select (b : ι → Diagram.BoundaryFamily P) (i : ι) (e : b i = c) : Substitution b c :=
  selectOperation _ i _ (congrArg BoundaryFamily.color e)

lemma used_select (b : ι → Diagram.BoundaryFamily P) (i : ι) (e : b i = c) :
    (select b i e).used = {i} := by cases e; rfl

lemma zone_select (b : ι → Diagram.BoundaryFamily P) (i : ι) (e : b i = c) (p : P) {j}
    (h : j ∈ (select b i e).used) :
    zone (select b i e) p h = 1 := by
  have t : j = i := by rw [used_select] at h; exact h
  subst j; subst c
  exact BoxPlacement.place_inj ((place_zone ..).trans BoxPlacement.place_one.symm)

lemma applyTangles_select (b : ι → Diagram.BoundaryFamily P) (i : ι) (e : b i = c) (p : P) (a) :
    (applyTangles (select b i e) p a).toWiredDiagram = (a i).toWiredDiagram := by
  cases e
  exact congrArg Tangle.toWiredDiagram (Tangle.fromAct_act (a i))

variable [Finite ι] {d : κ → Diagram.BoundaryFamily P}
variable (z : Substitution b c) (w : ∀ i, Substitution d (b i)) (hw : DisjointUses w)

abbrev join : Substitution d c := z.sub w hw

lemma zone_join (p : P) {i j} (h : i ∈ z.used) (k : j ∈ (w i).used) :
    zone (join z w hw) p (i := j) ⟨⟨i, h⟩, k⟩ = zone z p h * zone (w i) p k := by
  apply BoxPlacement.place_inj
  rw [BoxPlacement.place_mul, place_zone, place_zone, place_zone]
  exact congrArg Leg.embedding (z.leg_sub w hw p h k)

lemma applyTangles_join (p : P) (a) :
    applyTangles (join z w hw) p a = applyTangles z p (fun i => applyTangles (w i) p a) := by
  apply Tangle.act_inj
  rw [act_applyTangles, act_applyTangles]
  simp_rw [act_applyTangles]
  rfl

end Substitution

namespace BoxPlacement

lemma back_iff (a : Diagram.BoxPlacement) (v w : WireFrame) :
    pullFrame OpenCylinder (B := OpenCylinder) a.f (w ∘ openCylinderVal) = v ∘ openCylinderVal ↔
    ∀ x ∈ a.core, w x = a.productScale.push v x := by
  refine ⟨fun h x hx => ?_, a.back_place⟩
  obtain ⟨y, rfl⟩ := openCylinder_range.symm.subset (a.core_boxInterior hx)
  obtain ⟨z, rfl⟩ := (a.image y).mpr hx
  exact (a.isLocalDiffeomorph z).cancel.mp (congrFun (h.trans (a.back_place (fun _ _ => rfl)).symm)
      z)

end BoxPlacement

lemma Tangle.ext {c : Diagram.Boundary} {v w : Diagram.Tangle c}
    (e : v.toWiredDiagram = w.toWiredDiagram) :
    v = w := by cases v; cases w; cases e; rfl

namespace Substitution

variable {b : ι → Diagram.BoundaryFamily P} {c : Diagram.BoundaryFamily P} (z : Substitution b c)
  (p : P)

lemma apart {i j} (h : i ∈ z.used) (k : j ∈ z.used) (e : i ≠ j) :
    Disjoint (zone z p h).core (zone z p k).core := by
  have g : Disjoint (range (z.placement p h).f) (range (z.placement p k).f) :=
    (z.op p).disjoint_ranges (fun t => e (congrArg Subtype.val t))
  rw [← place_zone, ← place_zone] at g
  refine disjoint_left.mpr (fun {x} r s => ?_)
  obtain ⟨y, rfl⟩ := openCylinder_range.symm.subset (BoxPlacement.core_boxInterior _ r)
  exact disjoint_left.mp g (((zone z p h).image y).mpr r)
    (((zone z p k).image y).mpr s)

variable (a a' : ∀ i, Diagram.Tangle (boundary (b i).boundaries p))

lemma read {i} (h : i ∈ z.used) :
    ∀ x ∈ (zone z p h).core,
      (applyTangles z p a).wire x = (zone z p h).productScale.push (a i).wire x := by
  rw [← BoxPlacement.back_iff, ← Tangle.act_w, ← Tangle.act_w, act_applyTangles]
  rw [show (zone z p h).f = (z.placement p h).f from congrArg Manifold.Collars.OrientedEmbedding.f
      (place_zone ..)]
  exact congrArg Field.frame ((z.op p).pull_insert (fun i => (a i).act) ⟨i, h⟩)

lemma vanishesOutside {x : BoxCoordinates} (hx : ∀ i (h : i ∈ z.used), x ∉ (zone z p h).core) :
    (applyTangles z p a).wire x = (applyTangles z p a').wire x := by
  by_cases m : x ∈ boxInterior
  · obtain ⟨y, rfl⟩ := openCylinder_range.symm.subset m
    rw [← comp_apply (f := (applyTangles z p a).wire), ← comp_apply
        (f := (applyTangles z p a').wire),
      ← Tangle.act_w, ← Tangle.act_w, act_applyTangles, act_applyTangles]
    exact congrArg Fiber.frame ((z.op p).insert_eq_off (fun i => (a i).act) (fun i => (a' i).act)
      (show y ∉ _ from fun g =>
        let ⟨⟨i, h⟩, r⟩ := mem_iUnion.mp g
        hx i h ((BoxPlacement.image ..).mp (by
          rw [show (zone z p h).f = (z.placement p h).f from congrArg
              Manifold.Collars.OrientedEmbedding.f (place_zone ..)]
          exact r))))
  · exact WiredDiagram.out (applyTangles z p a).toWiredDiagram _
      (by rw [Tangle.bot_eq, Tangle.bot_eq])
      (by rw [Tangle.top_eq, Tangle.top_eq]) m

end Substitution

structure SubstitutionData (b : ι → Diagram.BoundaryFamily P) (c : Diagram.BoundaryFamily P) where
  used : Set ι
  boxPlacement (p : P) {i} : i ∈ used → Diagram.BoxPlacement
  isPlot {i} (h : i ∈ used) : BoxPlacement.plot.IsPlot (fun p => boxPlacement p h)
  apart (p : P) {i j} (h : i ∈ used) (k : j ∈ used) (e : i ≠ j) :
    Disjoint (boxPlacement p h).core (boxPlacement p k).core
  inputs : ∀ i, TangleFamily (b i).boundaries
  output : TangleFamily c.boundaries
  read (p : P) {i} (h : i ∈ used) :
    ∀ x ∈ (boxPlacement p h).core,
      (output.get p).wire x = (boxPlacement p h).productScale.push ((inputs i).get p).wire x

namespace SubstitutionData

variable {b : ι → Diagram.BoundaryFamily P} {c : Diagram.BoundaryFamily P}
  (z : SubstitutionData b c)

def seed (p : P) :
    InsertionSample (fun i : z.used => (b i).color.signature p) (c.color.signature p) where
  placements i := (z.boxPlacement p i.prop).place
  inputs i := ((z.inputs i).get p).act
  output := (z.output.get p).act
  disjoint_ranges := fun {i j} e => disjoint_left.mpr fun {y} r s =>
    disjoint_left.mp (z.apart p i.prop j.prop (fun v => e (Subtype.ext v)))
      (((z.boxPlacement p i.prop).image y).mp r) (((z.boxPlacement p j.prop).image y).mp s)
  frame i := by
    rw [Tangle.act_w, Tangle.act_w]
    exact BoxPlacement.back_place _ (z.read p i.prop)

variable [Finite ι]

lemma op_isPlot : InsertionPlot (fun p => (z.seed p).insertion) := by
  refine op_plotFilter.mpr ?_
  have A (i : z.used) := act_plotFilter.mp (Tangle.actIsPlot P.cell (z.inputs i).isPlot)

  have M (i : z.used) := BoxPlacement.valid_cover_iff.mp (z.isPlot i.prop)
  filter_upwards [eventually_all.mpr A, eventually_all.mpr M,
    act_plotFilter.mp (Tangle.actIsPlot P.cell z.output.isPlot)] with q a m o
  refine InsertionSmooth.familyOn ?_ (fun r => (z.seed (q.r r)).inputs) a ?_
  · exact fun i y hy => BoxPlacement.smoothAt_joint hy (m i y.1 hy) y.2
  · simp_rw [InsertionSample.insert_inputs]
    exact o

def substitution : Substitution b c where
  used := z.used
  operationFamily := {
    op := fun p => (z.seed p).insertion
    pp := z.op_isPlot
    tag := fun _ _ => ()
    admissible := fun i => ⟨BoxPlacement.rectangular (z.isPlot i.prop), trivial⟩
  }

lemma zone (p : P) {i} (h : i ∈ z.used) :
    z.substitution.zone p h = z.boxPlacement p h :=
  BoxPlacement.place_inj (z.substitution.place_zone p h)

lemma hit (p : P) :
    z.substitution.applyTangles p (fun i => (z.inputs i).get p) = z.output.get p := by
  apply Tangle.act_inj
  rw [Substitution.act_applyTangles]
  exact (z.seed p).insert_inputs

lemma unique (p : P) (u : ∀ i, Diagram.Tangle (boundary (b i).boundaries p))
    {v : Diagram.Tangle (boundary c.boundaries p)}
    (r : ∀ i (h : i ∈ z.used), ∀ x ∈ (z.boxPlacement p h).core,
      v.wire x = (z.boxPlacement p h).productScale.push (u i).wire x)
    (s : ∀ x, (∀ i (h : i ∈ z.used), x ∉ (z.boxPlacement p h).core) →
      v.wire x = (z.output.get p).wire x) :
    z.substitution.applyTangles p u = v := by
  suffices (z.substitution.applyTangles p u).wire = v.wire from Tangle.same (by rw [this])

  funext x
  by_cases m : ∃ (i : ι) (h : i ∈ z.used), x ∈ (z.boxPlacement p h).core
  · obtain ⟨i, h, hx⟩ := m
    rw [r i h x hx]
    have k := z.substitution.read p u h x
    rw [z.zone] at k
    exact k hx
  · push Not at m
    rw [s x m, ← z.hit]
    exact z.substitution.vanishesOutside p _ _ (fun i h => by rw [z.zone]; exact m i h)

end SubstitutionData

end

end OAI.Geometry.Skein.CouponArray.Diagram

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Cylinder Skein

variable {P Q : Topology.Prism} {a b c : ArrayIdx}

def vertexLabels (x : Labels P a) (p : P) : Fin a.1 → Vertex a.2 → DiskConfig :=
  fun i r => (x i r).diskConfigAt p

lemma vertexLabels_cast (f : BarFamily P a b) (x : Labels P a) (p : P) :
    vertexLabels (f.cast x) p = (f.eval p).starCast (vertexLabels x p) :=
  funext fun _ => funext fun _ => HorizontalBar.diskConfigAt_cast ..

lemma boxPlacement_valid (f : BarFamily P a b) (i : Cell a) :
    BoxPlacement.plot.IsPlot (fun p => (f.eval p).rectangles i) :=
  BoxPlacement.valid_cover_iff.mpr
    (((bar_cover P.cell).mp f.valid_eval).mono fun _ h => h.rectangles_moves i)

lemma isPlot_mapGrid (f : BarFamily P a b) {v : P → DiagramGrid a}
    (hv : (DiagramGrid.plot a).IsPlot v) :
    (DiagramGrid.plot b).IsPlot (fun p => (f.eval p).mapGrid (v p)) :=
  (f.valid_eval.prod hv).map (Topology.AffinePlot.Map.piece Bar.mapGrid_preservesPlots)

/-- Ghost point array. -/
abbrev CellTangles (x : Labels P a) (p : P) := ∀ i, Diagram.Tangle (boundary (x.edge i) p)

def tangleGrid (x : Labels P a) (p : P) (u : CellTangles x p) : DiagramGrid a where
  vertexLabel := vertexLabels x p
  diagram i := (u i).toWiredDiagram
  bot i := (u i).bot_eq
  top i := (u i).top_eq

namespace CellTangles

variable {x : Labels P a} {y : Labels P b} {z : Labels P c}
  {f : BarFamily P a b} {g : BarFamily P b c}

lemma tangleGrid_vertexLabel (e : f.cast x = y) (p : P) (u : CellTangles x p) :
    ((f.eval p).mapGrid (tangleGrid x p u)).vertexLabel = vertexLabels y p :=
  ((congrArg (fun w => vertexLabels w p) e.symm).trans (vertexLabels_cast ..)).symm

def push (e : f.cast x = y) (p : P) (u : CellTangles x p) : CellTangles y p :=
  fun j => {
    toWiredDiagram := ((f.eval p).mapGrid (tangleGrid x p u)).diagram j
    bot_eq := by rw [DiagramGrid.bot,tangleGrid_vertexLabel e]; rfl
    top_eq := by rw [DiagramGrid.top,tangleGrid_vertexLabel e]; rfl
    empty := by
      rw [Bar.mapGrid_slots]
      apply eq_empty_of_forall_notMem
      rintro _ ⟨i, _, t, h, _⟩
      change t ∈ (u i).slots at h
      rw [(u i).empty] at h
      exact h
  }

lemma tangleGrid_push (e : f.cast x = y) (p : P) (u : CellTangles x p) :
    tangleGrid y p (push e p u) = (f.eval p).mapGrid (tangleGrid x p u) :=
  DiagramGrid.ext (tangleGrid_vertexLabel e p u).symm rfl

lemma seq (e : f.cast x = y) (k : g.cast y = z) (t : (f.seq g).cast x = z)
    (p : P) (u : CellTangles x p) :
    push t p u = push k p (push e p u) := by
  funext j
  apply Tangle.ext
  change (((f.seq g).eval p).mapGrid _).diagram _ = ((g.eval p).mapGrid _).diagram _
  rw [Bar.eval_seq, Bar.seq_mapGrid, tangleGrid_push]

lemma inert (e : f.cast x = y) (h : f.Inert) {i j} (s : f.hit i j)
    (p : P) (u : CellTangles x p) :
    (push e p u j).toWiredDiagram = (u i).toWiredDiagram :=
  (f.eval p).mapGrid_diagram_of_inert (tangleGrid x p u) (h.placementHom ..) s

lemma read (e : f.cast x = y) (p : P) (u : CellTangles x p) {i j} (h : f.hit i j)
    (w : BoxCoordinates) (hw : w ∈ ((f.eval p).rectangles i).core) :
    (push e p u j).wire w = ((f.eval p).rectangles i).productScale.push (u i).wire w :=
  (f.eval p).mapGrid_wire_of_mem_body _ h (BoxPlacement.core_body _ hw)

lemma isPlot (e : f.cast x = y) (u : ∀ i, TangleFamily (x.edge i)) (j : Cell b) :
    WiredDiagram.plot.IsPlot (fun p => (push e p (fun i => (u i).get p) j).toWiredDiagram) := by
  have h : (DiagramGrid.plot a).IsPlot (fun p => tangleGrid x p (fun i => (u i).get p)) :=
    (DiagramGrid.valid_iff P.cell).mpr
      ⟨fun i r => (x i r).valid, fun i => (u i).isPlot⟩
  exact ((DiagramGrid.valid_iff P.cell).mp (isPlot_mapGrid f h)).2 j

end CellTangles

def boundaries (x : Layout P a) (i : Cell a) : Diagram.BoundaryFamily P :=
  ⟨x.frame.edge i, x.feasible i⟩

lemma cellTangles_exists (x : Layout P a) (p : P) :
    Nonempty (CellTangles x.frame p) :=
  ⟨fun i => ((boundaries x i).sample p).some⟩

def castLayout (f : BarFamily P a b) (x : Layout P a) : Layout P b where
  frame := f.cast x.frame

  feasible j p :=
    (cellTangles_exists x p).map (fun u => (CellTangles.push (f := f) rfl p u j).act)
  pp _ := LabelPair.pp _

def gridLayouts : LayoutAction where
  act := castLayout
  act_id _ := Layout.ext (Bar.cast_id _)
  act_act _ _ _ := Layout.ext (Bar.cast_seq ..).symm
  pull_act _ _ _ := rfl

variable {x : Layout P a} {y : Layout P b} {z : Layout P c}
  {f : BarFamily P a b} {g : BarFamily P b c}

lemma map_frame (e : gridLayouts.Acts f x y) :
    f.cast x.frame = y.frame :=
  congrArg Layout.frame e

def singleCellLabels (x : LabelPair P) : Labels P (1, 1) :=
  fun _ => Fin.cases x.1 (fun _ => x.2)

def singleCellLayout (c : Diagram.BoundaryFamily P) : Layout P (1, 1) where
  frame := singleCellLabels c.boundaries
  feasible i := by
    have : Subsingleton (Cell (1, 1)) := inferInstanceAs (Subsingleton (Fin 1 × Fin 1))
    rw [Subsingleton.elim i (0, 0)]
    exact c.feasible
  pp _ := LabelPair.pp _

def singleCellEquiv (P : Topology.Prism) : Diagram.BoundaryFamily P ≃ Layout P (1, 1) where
  toFun := singleCellLayout
  invFun x := boundaries x (0, 0)
  left_inv _ := rfl
  right_inv x := by
    apply Layout.ext
    funext i j
    have : Subsingleton (Fin 1) := inferInstance
    rw [Subsingleton.elim (α := Fin 1) i 0]
    cases j using Fin.cases with
    | zero => rfl
    | succ j => rw [Subsingleton.elim (α := Fin 1) j 0]; rfl

def HasTangleFamilies : Prop :=
  ∀ {P} (c : Diagram.BoundaryFamily P), Nonempty (TangleFamily c.boundaries)

namespace GridAction

variable (A : HasTangleFamilies)

def substitutionData (e : gridLayouts.Acts f x y) (j : Cell b) :
    SubstitutionData (boundaries x) (boundaries y j) :=
  let a i := (A (boundaries x i)).some
  {
    used := {i | f.hit i j}
    boxPlacement p {i} _ := (f.eval p).rectangles i
    isPlot _ := boxPlacement_valid ..
    apart p {_ _} h k ne := disjoint_left.mpr fun _ l r =>
      ne ((f.eval p).rectangles_core_sep h k l r)
    inputs := a
    output := ⟨_, CellTangles.isPlot (map_frame e) a j⟩
    read p {_} h := CellTangles.read (map_frame e) p _ h
  }

def substitution (e : gridLayouts.Acts f x y) (j : Cell b) :
    Substitution (boundaries x) (boundaries y j) :=
  (substitutionData A e j).substitution

lemma used (e : gridLayouts.Acts f x y) (j : Cell b) :
    (substitution A e j).used = {i | f.hit i j} := rfl

lemma zone (e : gridLayouts.Acts f x y) (j : Cell b) (p : P) {i} (h : f.hit i j) :
    (substitution A e j).zone p h = (f.eval p).rectangles i :=
  (substitutionData A e j).zone p h

lemma render (e : gridLayouts.Acts f x y) (j : Cell b) (p : P)
    (u : CellTangles x.frame p) :
    (substitution A e j).applyTangles p u = CellTangles.push (map_frame e) p u j :=
  (substitutionData A e j).unique p u
    (fun _ h => CellTangles.read (map_frame e) p u h)
    (fun _ hw => (f.eval p).mapGrid_wire_eq_off_cores (v := tangleGrid x.frame p u)
      (w := tangleGrid x.frame p (fun i => ((A (boundaries x i)).some).get p)) rfl j hw)

lemma pull (e : gridLayouts.Acts f x y) (r : Q ⟶ P) (j : Cell b) :
    substitution A (e.pull r) j = Substitution.pull (substitution A e j) r := by
  refine Substitution.ext rfl ?_ (fun q => ?_)

  · intros
    rw [zone, Substitution.zone_pull, zone]
    rfl
  · obtain ⟨u⟩ := cellTangles_exists (x.pull r) q
    refine ⟨u, ?_⟩
    rw [render, Substitution.applyTangles_pull, render]
    rfl

lemma inert (e : gridLayouts.Acts f x y) (i j) (h : f.Inert) (s : f.hit i j) :
    ∃ t : boundaries x i = boundaries y j,
      substitution A e j = Substitution.select (boundaries x) i t := by
  have k := f.cast_inert h x.frame s
  rw [map_frame e] at k
  refine ⟨BoundaryFamily.ext k.symm, Substitution.ext ?_ ?_ (fun p => ?_)⟩
  · rw [used, Substitution.used_select]
    exact Set.ext fun _ => ⟨fun t => (h.left j).unique t s,
      fun t => (mem_singleton_iff.mp t).symm ▸ s⟩
  · intro p i l r
    rw [zone, Substitution.zone_select]
    exact (f.eval p).rectangles_inert (h.placementHom ..) l
  · obtain ⟨u⟩ := cellTangles_exists x p
    refine ⟨u, ?_⟩
    apply Tangle.ext
    rw [Substitution.applyTangles_select, render, CellTangles.inert _ h s]

lemma seq (e : gridLayouts.Acts f x y) (t : gridLayouts.Acts g y z)
    (d : DisjointUses (substitution A e)) (k : Cell c) :
    substitution A (e.seq t) k = Substitution.join (substitution A t k) (substitution A e) d := by
  refine Substitution.ext ?_ ?_ (fun p => ?_)
  · ext i
    rw [used, mem_ofPred, Bar.seq_hit]
    exact ⟨fun ⟨j, u, v⟩ => ⟨⟨j, v⟩, u⟩, fun ⟨⟨j, v⟩, u⟩ => ⟨j, u, v⟩⟩

  · rintro p i _ ⟨⟨j, v⟩, u⟩
    rw [Substitution.zone_join _ _ _ p v u, zone, zone, zone, Bar.eval_seq]
    exact Bar.rectangles_seq u v
  · obtain ⟨u⟩ := cellTangles_exists x p
    refine ⟨u, ?_⟩
    rw [Substitution.applyTangles_join]
    simp_rw [render]
    exact congrFun (CellTangles.seq (map_frame e) (map_frame t) _ p u) k

end GridAction

lemma exists_representative (A : HasTangleFamilies) (c : EdgeColor P) :
    Nonempty (ObjectFamily c) := by
  obtain ⟨x, rfl⟩ := (BoundaryFamily.equiv P).surjective c
  exact (A x).map (TangleFamily.name x.feasible)

def gridAction (A : HasTangleFamilies) : ArrayAction where
  toLayoutAction := gridLayouts
  single P := ((singleCellEquiv P).symm.trans (BoundaryFamily.equiv P)).bijective
  available := exists_representative A
  induce := GridAction.substitution A
  used := GridAction.used A
  inert e i j h s :=
    let ⟨t, k⟩ := GridAction.inert A e i j h s
    ⟨congrArg BoundaryFamily.color t, k⟩
  pull := GridAction.pull A
  seq := GridAction.seq A

end

end OAI.Geometry.Skein.CouponArray.Diagram
