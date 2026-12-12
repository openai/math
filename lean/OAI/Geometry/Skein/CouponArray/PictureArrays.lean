import OAI.Geometry.Skein.CouponArray.Stacking
import OAI.Geometry.Skein.CouponArray.VertexAction

/-!
Disk and interval placements assemble arrays of pictures. Their action is local and preserves smooth
families.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
open scoped Classical
open TangleCategory
open CouponArray

variable {a b c : ArrayIdx} {k m n : ℕ}

namespace Diagram

structure DiagramGrid (a : ArrayIdx) where
  vertexLabel : Fin a.1 → Vertex a.2 → DiskConfig
  diagram : Cell a → WiredDiagram
  bot (i) : (diagram i).bot = vertexLabel i.1 i.2.castSucc
  top (i) : (diagram i).top = vertexLabel i.1 i.2.succ

namespace DiagramGrid

lemma ext {v w : DiagramGrid a} (s : v.vertexLabel = w.vertexLabel) (b : v.diagram = w.diagram) :
    v = w := by
  cases v; cases w; cases s; cases b; rfl

def column (v : DiagramGrid a) (i : Fin a.1) : Column a.2 :=
  ⟨v.vertexLabel i, fun j => v.diagram (i, j), fun _ => v.bot _, fun _ => v.top _⟩

lemma eq_of_diagrams {v w : DiagramGrid a} (s : v.vertexLabel = w.vertexLabel)
    (d : ∀ i, (v.diagram i).delta = (w.diagram i).delta)
    (g : ∀ i, (v.diagram i).slots = (w.diagram i).slots) :
    v = w :=
  ext s (funext fun i => WiredDiagram.ext (DiagramData.ext_delta (by rw [bot, bot, s])
    (by rw [top,top,s]) (d i) (g i)))

end DiagramGrid

lemma total_cross {I J A : Type} [Finite I] [Finite J] [AddCommMonoid A]
    (p : I → Prop) (q : J → Prop) (f : I × J → A) :
    total (fun z => p z.1 ∧ q z.2) f = total p (fun i => total q (fun j => f (i, j))) := by
  have e : collect (fun z : I × J => p z.1 ∧ q z.2) = (collect p) ×ˢ (collect q) := by
    ext; simp [mem_collect]
  unfold total; rw [e, Finset.sum_product]

lemma HorizontalPlacement.juxtaposeDiagrams_delta {I J : Type} [Finite I]
    (a : HorizontalPlacement I J) (w : I → WiredDiagram) (j : J) :
    (a.juxtaposeDiagrams w j).delta =
      total (fun i => a.uses i j) (fun i => (diskPlacement (a.zone i)).productScale.push
          (w i).delta) := by
  rw [DiagramData.delta, juxtaposeDiagrams_t, juxtaposeDiagrams_bot, mark_formula, total_map,
      ← total_sub]
  refine total_congr fun i _ => ?_
  rw [DiagramData.delta, map_sub, ProductScale.push_straight]
  rfl

end Diagram

open _root_.OAI.Geometry.Skein.CouponArray.Diagram

namespace VerticalBar

variable (f : Pointwise m n)

abbrev start (j : Fin n) := f.vertex j.castSucc

abbrev stop (j : Fin n) := f.vertex j.succ

lemma le (j : Fin n) : f.start j ≤ f.stop j := f.mono (Nat.le_succ _)

lemma uses (i j) : f.hit i j ↔ Diagram.span (f.start j) (f.stop j) i :=
  f.span i j

lemma ordered (j) : HeightIntervals.Ordered f.zone (f.start j) (f.stop j) := by
  intro i k u v lt
  rw [← uses] at u v
  rw [Incidence.mapAlgebra u, Incidence.mapAlgebra v]
  exact f.ordered_placements u v lt

variable (w : Column m)

def tower : PlacedColumn m := ⟨w, f.zone⟩

def intervalDiagram (j : Fin n) : WiredDiagram :=
  ⟨_, (f.tower w).good (f.le j) (f.ordered j)⟩

lemma intervalDiagram_delta (j) :
    (f.intervalDiagram w j).delta = total (fun i => f.hit i j)
      (fun i => (heightPlacement (f.zone i)).productScale.push (w.diagram i).delta) :=
  ((f.tower w).stack_delta).trans (total_congr' (fun i => (f.uses i j).symm)
    (fun _ _ => DiagramData.rescaleHeight_delta ..))

lemma intervalDiagram_slot (j) (g) :
    g ∈ (f.intervalDiagram w j).slots ↔
      ∃ i, f.hit i j ∧ (∃ t ∈ (w.diagram i).slots, Slot.put (heightPlacement (f.zone i)) t = g) :=
  ((f.tower w).stack_slots g).trans
    (exists_congr fun i => and_congr (f.uses i j).symm Iff.rfl)

lemma intervalDiagram_single (i j) (l : f.start j = i.castSucc) (r : f.stop j = i.succ)
    (z : f.zone i = 1) :
    f.intervalDiagram w j = w.diagram i := by
  apply WiredDiagram.ext
  change (f.tower w).stack (f.start j) (f.stop j) = _
  rw [l, r, PlacedColumn.stack_one]
  change DiagramData.rescaleHeight (f.zone i) (w.diagram i).toDiagramData = _
  rw [z]
  exact DiagramData.ext rfl rfl (ProductScale.push_one _)
    (show Slot.put 1 '' _ = _ by simp [show Slot.put 1 = _root_.id from funext Slot.put_one])

lemma intervalDiagram_id (i) : (id (LittleDisk ℝ) m).intervalDiagram w i = w.diagram i :=
  intervalDiagram_single _ _ _ _ rfl rfl
    (Incidence.mapAlgebra (show (id (LittleDisk ℝ) m).hit i i from rfl))

lemma intervalDiagram_slice (d : Offset m n) (j) :
    (slice (LittleDisk ℝ) d).intervalDiagram w j = w.diagram (d.index j) :=
  intervalDiagram_single _ _ _ _ rfl rfl
    (Incidence.mapAlgebra (show (slice (LittleDisk ℝ) d).hit (d.index j) j from rfl))

end VerticalBar

lemma Incidence.zone_seq {M : Type} [Monoid M] {f : Incidence M m n} {g : Incidence M n k}
    {i j l} (u : f.hit i j) (v : g.hit j l) :
    (f.seq g).zone i = g.zone j * f.zone i := by
  rw [Incidence.mapAlgebra (show (f.seq g).hit i l from ⟨j, u, v⟩), Incidence.mapAlgebra u,
      Incidence.mapAlgebra v, Incidence.put_comp u v]

namespace Bar

variable (f : PointwiseBar a b) (g : PointwiseBar b c) (v : DiagramGrid a)

def rectangles (i : Cell a) : Diagram.BoxPlacement :=
  ⟨f.horizontal.zone i.1, f.vertical.zone i.2⟩

lemma rectangles_seq {f : PointwiseBar a b} {g : PointwiseBar b c} {i j l}
    (u : f.hit i j) (v : g.hit j l) :
    (f.seq g).rectangles i = g.rectangles j * f.rectangles i :=
  congrArg₂ Diagram.BoxPlacement.mk (Incidence.zone_seq u.1 v.1) (Incidence.zone_seq u.2 v.2)

lemma rectangles_id (i : Cell a) : (id _ _ a).rectangles i = 1 :=
  let h := (id_hit (H := LittleDisk Diagram.Plane) (V := LittleDisk ℝ) i i).mpr rfl
  congrArg₂ Diagram.BoxPlacement.mk (Incidence.mapAlgebra h.1) (Incidence.mapAlgebra h.2)

lemma rectangles_inert (s : f.Inert) {i j} (u : f.hit i j) : f.rectangles i = 1 := by
  rcases f with ⟨x, y⟩
  obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ := s
  exact congrArg₂ Diagram.BoxPlacement.mk (Incidence.mapAlgebra u.1) (Incidence.mapAlgebra u.2)

lemma rectangles_sep {i k j} (u : f.hit i j) (w : f.hit k j)
    {x : BoxCoordinates}
    (d : x.1 ∈ (f.rectangles i).disk.closedBall)
    (e : x.1 ∈ (f.rectangles k).disk.closedBall)
    (l : x.2 ∈ Ioo (f.rectangles i).strip.lo (f.rectangles i).strip.hi)
    (r : x.2 ∈ Ioo (f.rectangles k).strip.lo (f.rectangles k).strip.hi) :
    i = k :=
  Prod.ext
    (f.horizontal.hor.sep u.1 w.1 d e)
    ((f.vertical.ordered j.2).sep ((f.vertical.uses ..).mp u.2) ((f.vertical.uses ..).mp w.2) l r)

lemma put_sep {i k j} (u : f.hit i j) (w : f.hit k j)
    {x : BoxCoordinates} {g h : Slot}
    (l : x ∈ (g.put (f.rectangles i)).block) (r : x ∈ (h.put (f.rectangles k)).block) :
    i = k :=
  f.rectangles_sep u w (x := x) (g.nest_put _ l).1 (h.nest_put _ r).1
    (g.height_put _ l) (h.height_put _ r)

lemma put_inj {i k j} (u : f.hit i j) (w : f.hit k j) {g h : Slot}
    (e : g.put (f.rectangles i) = h.put (f.rectangles k)) : i = k ∧ g = h := by

  obtain ⟨x, l⟩ : (g.put (f.rectangles i)).block.Nonempty :=
    ⟨_, Diagram.BoxPlacement.center _⟩
  obtain rfl := f.put_sep u w l (h := h) (e ▸ l)
  exact ⟨rfl, Slot.put_inj _ e⟩

def starCast (x : Fin a.1 → Vertex a.2 → DiskConfig) (j : Fin b.1) (r : Vertex b.2) : DiskConfig :=
  f.horizontal.hor.mark (fun i => x i (f.vertical.vertex r)) j

lemma starCast_seq (x : Fin a.1 → Vertex a.2 → DiskConfig) :
    (f.seq g).starCast x = g.starCast (f.starCast x) := by
  funext _ r
  unfold starCast
  rw [show (f.seq g).horizontal = f.horizontal.seq g.horizontal from rfl, HorizontalBar.hor_seq,
      HorizontalPlacement.mark_seq]
  rfl

def mapGrid : DiagramGrid b where
  vertexLabel := f.starCast v.vertexLabel
  diagram j := f.horizontal.hor.juxtaposeDiagrams (fun i => f.vertical.intervalDiagram (v.column i) j.2) j.1
  bot _ := rfl
  top _ := rfl

lemma mapGrid_diagram (j) :
    (f.mapGrid v).diagram j = f.horizontal.hor.juxtaposeDiagrams (fun i => f.vertical.intervalDiagram
        (v.column i) j.2) j.1 :=
  rfl

lemma mapGrid_delta (j) :
    ((f.mapGrid v).diagram j).delta =
      total (fun i => f.hit i j) (fun i => (f.rectangles i).productScale.push
          (v.diagram i).delta) := by
  rw [mapGrid_diagram, HorizontalPlacement.juxtaposeDiagrams_delta]
  unfold hit
  rw [total_cross (fun i => f.horizontal.hit i _) (fun i => f.vertical.hit i _)]
  refine total_congr fun i _ => ?_
  rw [VerticalBar.intervalDiagram_delta, total_map]
  refine total_congr fun k _ => ?_
  rw [← ProductScale.push_mul, ← Diagram.BoxPlacement.productScale_mul, heightPlacement.join]
  rfl

def mapSlots (w : Cell a → Set Slot) (j : Cell b) : Set Slot :=
  {g | ∃ i, f.hit i j ∧ ∃ t ∈ w i, Slot.put (f.rectangles i) t = g}

lemma mapSlots_set (w : Cell a → Set Slot) (j : Cell b) :
    f.mapSlots w j = ⋃ i, ⋃ (_ : f.hit i j), Slot.put (f.rectangles i) '' w i := by
  ext; simp [mapSlots]

lemma mapSlots_seq (w : Cell a → Set Slot) :
    (f.seq g).mapSlots w = g.mapSlots (f.mapSlots w) := by
  funext l; ext t
  constructor
  · rintro ⟨i, h, r, m, rfl⟩
    obtain ⟨j, u, s⟩ := (seq_hit ..).mp h
    rw [rectangles_seq u s, Slot.put_mul]
    exact ⟨_, s, _, ⟨_, u, _, m, rfl⟩, rfl⟩
  · rintro ⟨j, s, _, ⟨i, u, r, m, rfl⟩, rfl⟩
    exact ⟨_, (seq_hit ..).mpr ⟨_, u, s⟩, _, m, by rw [rectangles_seq u s, Slot.put_mul]⟩

lemma mapSlots_single (w : Cell a → Set Slot) {i j}
    (u : ∀ k, f.hit k j ↔ k = i) (z : f.rectangles i = 1) :
    f.mapSlots w j = w i := by
  ext t; simp [mapSlots, u, z, Slot.put_one]

lemma mapSlots_id (w : Cell a → Set Slot) :
    (id _ _ a).mapSlots w = w :=
  funext fun j => mapSlots_single _ _ (fun i => id_hit i j) (rectangles_id _)

lemma mapGrid_slots (j) :
    ((f.mapGrid v).diagram j).slots = f.mapSlots (fun i => (v.diagram i).slots) j := by
  rw [mapGrid_diagram]
  ext g
  rw [HorizontalPlacement.juxtaposeDiagrams_slot]
  have e (i : Cell a) :
      diskPlacement (f.horizontal.hor.zone i.1) * heightPlacement (f.vertical.zone i.2) = f.rectangles i :=
    heightPlacement.join ..
  constructor
  · rintro ⟨i, h, _, t, rfl⟩
    obtain ⟨k, l, g, m, rfl⟩ := (VerticalBar.intervalDiagram_slot ..).mp t
    refine ⟨(i, k), ⟨h, l⟩, g, m, ?_⟩
    rw [← e, Slot.put_mul]
  · rintro ⟨i, ⟨h, l⟩, g, m, rfl⟩
    rw [← e, Slot.put_mul]
    exact ⟨_, h, _, (VerticalBar.intervalDiagram_slot ..).mpr ⟨_, l, _, m, rfl⟩, rfl⟩

lemma seq_mapGrid :
    (f.seq g).mapGrid v = g.mapGrid (f.mapGrid v) := by
  refine DiagramGrid.eq_of_diagrams (starCast_seq ..) (fun l => ?_) (fun l => ?_)
  · simp only [mapGrid_delta, total_map]
    symm
    refine total_flat (fun _ => seq_hit ..) (fun _ _ _ u _ w _ => f.right u w) ?_
    intro j i s u
    rw [rectangles_seq u s, Diagram.BoxPlacement.productScale_mul, ProductScale.push_mul]
  · simp only [mapGrid_slots, mapSlots_seq]

lemma id_mapGrid : (id _ _ a).mapGrid v = v := by
  have e :
      (id (LittleDisk Diagram.Plane) (LittleDisk ℝ) a).horizontal.hor = HorizontalPlacement.one :=
    HorizontalBar.hor_id
  refine DiagramGrid.ext (funext fun j => funext fun r => ?_) (funext fun j => ?_)
  · change (id _ _ a).starCast _ j r = _
    rw [starCast, e, HorizontalPlacement.mark_one]
    rfl
  · rw [mapGrid_diagram, e, HorizontalPlacement.juxtaposeDiagrams_one]
    exact VerticalBar.intervalDiagram_id ..

lemma mapGrid_pick_diagram (e : Fin b.1 ↪ Fin a.1) (t : VerticalBar.Pointwise a.2 b.2)
    (j : Cell b) :
    ((⟨.pick _ e, t⟩ : PointwiseBar a b).mapGrid v).diagram j =
      t.intervalDiagram (v.column (e j.1)) j.2 := by
  rw [mapGrid_diagram]
  change (HorizontalBar.pick _ e).hor.juxtaposeDiagrams _ _ = _
  rw [HorizontalBar.hor_pick, HorizontalPlacement.juxtaposeDiagrams_pick]

lemma mapGrid_diagram_of_inert (s : f.Inert) {i j} (h : f.hit i j) :
    (f.mapGrid v).diagram j = v.diagram i := by
  rcases f with ⟨_, _⟩
  obtain ⟨⟨e, rfl⟩, ⟨d, rfl⟩⟩ := s
  have E : i = (e j.1, d.index j.2) := Prod.ext h.1 h.2
  rw [mapGrid_pick_diagram, VerticalBar.intervalDiagram_slice, E]; rfl

end Bar

end

end OAI.Geometry.Skein.CouponArray

/-! Locality and smoothness of the array action. -/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
open scoped Classical
open TangleCategory CouponArray

variable {k l : ℕ} {P : OpenManifold k} {s : Set P.X}
  {a b : ArrayIdx}

namespace Diagram

def boxInterior : Set BoxCoordinates := {x | ‖x.1‖ < 1 ∧ ‖x.2‖ < 1}

def BoxPlacement.core (r : BoxPlacement) : Set BoxCoordinates :=
  r.disk.openBall ×ˢ r.strip.openBall

lemma BoxPlacement.mem_core (r : BoxPlacement) (x : BoxCoordinates) :
    x ∈ r.core ↔ r.productScale⁻¹.f x ∈ boxInterior := Iff.rfl

lemma BoxPlacement.core_mul (r t : BoxPlacement) (x : BoxCoordinates) :
    x ∈ (r*t).core ↔ r.productScale⁻¹.f x ∈ t.core :=
  and_congr (r.disk.openBall_mul ..) (r.strip.openBall_mul ..)

lemma BoxPlacement.core_boxInterior (r : BoxPlacement) : r.core ⊆ boxInterior :=
  fun _ h => ⟨r.disk.fits_openBall h.1, r.strip.fits_openBall h.2⟩

lemma BoxPlacement.core_body (r : BoxPlacement) : r.core ⊆ r.body :=
  fun _ h => ⟨openBall_subset_closedBall h.1, openBall_subset_closedBall h.2⟩

namespace WiredDiagram

variable (v w : WiredDiagram) {x : BoxCoordinates}

lemma side (h : 1 ≤ ‖x.1‖) : v.wire x = 0 :=
  (v.isRegularFamily.side (P := R) (s := univ) (0 : ℝ) trivial _ h).self_of_nhdsWithin trivial

lemma low (h : x.2 ≤ -1) : v.wire x = straight v.bot.frame x :=
  (v.isRegularFamily.low (P := R) (s := univ) (0 : ℝ) trivial _ h).self_of_nhdsWithin trivial

lemma high (h : 1 ≤ x.2) : v.wire x = straight v.top.frame x :=
  (v.isRegularFamily.high (P := R) (s := univ) (0 : ℝ) trivial _ h).self_of_nhdsWithin trivial

lemma out (l : v.bot = w.bot) (r : v.top = w.top) (h : x ∉ boxInterior) :
    v.wire x = w.wire x := by
  rcases le_or_gt 1 ‖x.1‖ with e|e
  · rw [v.side e, w.side e]
  rcases le_or_gt x.2 (-1) with k|k
  · rw [v.low k, w.low k, l]
  rcases le_or_gt 1 x.2 with k'|k'
  · rw [v.high k', w.high k', r]
  exact (h ⟨e, by rw [Real.norm_eq_abs, abs_lt]; exact ⟨k, k'⟩⟩).elim

end WiredDiagram

lemma DiagramData.same_at {v w : DiagramData} (l : v.bot = w.bot) (x : BoxCoordinates) :
    v.wire x = w.wire x ↔ v.delta x = w.delta x := by
  rw [v.formula, w.formula, Pi.add_apply, Pi.add_apply, l, add_right_inj]

namespace DiagramGrid

structure IsFamily (P : OpenManifold k) (s : Set P.X) (v : P.X → DiagramGrid a) : Prop where
  vertexLabel (i r) : DiskConfig.IsFamily P s (fun q => (v q).vertexLabel i r)
  diagram (i) : DiagramData.IsRegularFamily P s (fun q => ((v q).diagram i).toDiagramData)

def plot (a : ArrayIdx) : Topology.AffinePlot (DiagramGrid a) :=
  (((DiskConfig.plot.batch _).batch _).induced vertexLabel).and
    ((WiredDiagram.plot.batch _).induced diagram)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {t : Set E} {ht : Topology.AffinePlot.Cell t}

lemma ok_iff {v : E → DiagramGrid a} :
    (plot a).Admissible ht v ↔ IsFamily (vec E) t v :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.vertexLabel, h.diagram⟩⟩

lemma valid_iff (ht : Topology.AffinePlot.Cell t) {v : t → DiagramGrid a} :
    (plot a).IsPlot v ↔
      (∀ i r, DiskConfig.plot.IsPlot (fun q => (v q).vertexLabel i r)) ∧
      (∀ i, WiredDiagram.plot.IsPlot (fun q => (v q).diagram i)) := by
  simp only [plot, Topology.AffinePlot.isPlot_and_plot, Topology.AffinePlot.isPlot_induced_plot ht,
      Topology.AffinePlot.isPlot_batch_plot ht]
  rfl

end DiagramGrid
end Diagram

open _root_.OAI.Geometry.Skein.CouponArray.Diagram

namespace Bar

variable (f : PointwiseBar a b)

lemma rectangles_core_sep {i k j} (u : f.hit i j) (w : f.hit k j)
    {x : BoxCoordinates} (l : x ∈ (f.rectangles i).core) (r : x ∈ (f.rectangles k).core) :
    i = k :=
  f.rectangles_sep u w (x := x) (openBall_subset_closedBall l.1) (openBall_subset_closedBall r.1)
    (by rw [← (f.rectangles i).strip.openBall_real]; exact l.2)
    (by rw [← (f.rectangles k).strip.openBall_real]; exact r.2)

lemma mapGrid_wire_of_mem_body (v : DiagramGrid a) {i j} (u : f.hit i j)
    {x : BoxCoordinates} (hx : x ∈ (f.rectangles i).body) :
    ((f.mapGrid v).diagram j).wire x = (f.rectangles i).productScale.push (v.diagram i).wire x := by
  rw [mapGrid_diagram, f.horizontal.hor.juxtaposeDiagrams_inside _ _ u.1 hx.1]

  have e : f.rectangles i =
      diskPlacement (f.horizontal.hor.zone i.1) * heightPlacement (f.vertical.zone i.2) :=
    (heightPlacement.join ..).symm
  rw [e, Diagram.BoxPlacement.productScale_mul, ProductScale.push_mul, ProductScale.cancel,
      diskPlacement.pull]
  exact ((f.vertical.tower (v.column i.1)).inside (f.vertical.ordered j.2)
    ((f.vertical.uses ..).mp u.2) (x := ((f.horizontal.hor.zone i.1).toHomothety⁻¹.f x.1, x.2))
    (show x.2 ∈ Icc (f.rectangles i).strip.lo (f.rectangles i).strip.hi by
      rw [← (f.rectangles i).strip.closedBall_real]; exact hx.2)).1

lemma mapGrid_wire_eq_off_cores {v w : DiagramGrid a} (s : v.vertexLabel = w.vertexLabel) (j)
    {x : BoxCoordinates} (hx : ∀ i, f.hit i j → x ∉ (f.rectangles i).core) :
    ((f.mapGrid v).diagram j).wire x = ((f.mapGrid w).diagram j).wire x := by
  have k : (f.mapGrid v).vertexLabel = (f.mapGrid w).vertexLabel := congrArg f.starCast s
  apply (DiagramData.same_at (by rw [DiagramGrid.bot, DiagramGrid.bot, k]) x).mpr
  rw [mapGrid_delta, mapGrid_delta, total_apply, total_apply]
  refine total_congr fun i h => ?_
  have e : (v.diagram i).bot = (w.diagram i).bot := by rw [DiagramGrid.bot,DiagramGrid.bot,s]
  have t : (v.diagram i).top = (w.diagram i).top := by rw [DiagramGrid.top,DiagramGrid.top,s]
  exact (ProductScale.cancel _).mpr ((DiagramData.same_at e _).mp ((v.diagram i).out _ e t
        (hx i h)))

end Bar
namespace Bar

structure IsSmoothFamily (P : OpenManifold k) (s : Set P.X) (f : P.X → PointwiseBar a b) :
    Prop where
  hz : HorizontalPlacement.IsFamily P s (fun q => (f q).horizontal.hor)
  hit : ∀ p ∈ s, ∀ q ∈ s, (f p).vertical.hit = (f q).vertical.hit
  vertex : ∀ p ∈ s, ∀ q ∈ s, (f p).vertical.vertex = (f q).vertical.vertex
  moves : ∀ i, ∀ p ∈ s,
    Homothety.SmoothFamilyAt P (fun q => ((f q).vertical.zone i).toHomothety) s p

lemma ok_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t : Set E} {ht : Topology.AffinePlot.Cell t}
      {f : E → PointwiseBar a b} :
    (plot a b).Admissible ht f ↔ IsSmoothFamily (vec E) t f := by
  obtain ⟨p, hp⟩ := ht.nonempty
  constructor
  · rintro ⟨h, ⟨⟨_, e⟩, m⟩, _, v⟩
    exact ⟨HorizontalPlacement.isFamily_ok h, fun _ hx _ hy => (e hx).trans (e hy).symm,
      fun _ hx _ hy => (v hx).trans (v hy).symm, m⟩
  · exact fun h => ⟨⟨⟨_, fun _ hx => h.hz.eq _ hx p hp⟩, h.hz.isSmoothFamily⟩,
      ⟨⟨_, fun _ hx => h.hit _ hx p hp⟩, h.moves⟩, _, fun _ hx => h.vertex _ hx p hp⟩

namespace IsSmoothFamily

variable {f : P.X → PointwiseBar a b} {v : P.X → DiagramGrid a}

lemma hits (hf : IsSmoothFamily P s f) {p q} (hp : p ∈ s) (hq : q ∈ s) :
    (f p).hit = (f q).hit := by
  unfold Bar.hit
  rw [show (f p).horizontal.hit = _ from hf.hz.eq _ hp _ hq, hf.hit _ hp _ hq]
  rfl

lemma rectangles_moves (hf : IsSmoothFamily P s f) (i) :
    ∀ p ∈ s, ProductScale.IsSmoothFamily P (fun q => ((f q).rectangles i).productScale) s p :=
  fun _ hp => ⟨hf.hz.isSmoothFamily i.1 _ hp, hf.moves i.2 _ hp⟩

lemma reparam (hf : IsSmoothFamily P s f) {Q : OpenManifold l} {t : Set Q.X} {r : Q.X → P.X}
    (hr : ∀ y ∈ t, SmoothGermWithin Q P r t y) (m : MapsTo r t s) :
    IsSmoothFamily Q t (f ∘ r) :=
  ⟨⟨fun _ hx _ hy => hf.hz.eq _ (m hx) _ (m hy),
    fun i _ hx => (hf.hz.isSmoothFamily i _ (m hx)).comp (hr _ hx) hx
      (mem_of_superset self_mem_nhdsWithin m)⟩,
    fun _ hx _ hy => hf.hit _ (m hx) _ (m hy),
    fun _ hx _ hy => hf.vertex _ (m hx) _ (m hy),
    fun i _ hx => (hf.moves i _ (m hx)).comp (hr _ hx) hx
      (mem_of_superset self_mem_nhdsWithin m)⟩

lemma diagram (hf : IsSmoothFamily P s f) (hv : DiagramGrid.IsFamily P s v) (i j) :
    DiagramData.IsRegularFamily P s (fun q => ((f q).vertical.intervalDiagram
          ((v q).column i) j).toDiagramData) := by
  by_cases E : s.Nonempty
  swap; · exact DiagramData.isRegularFamily_vacuous _ E
  obtain ⟨p, hp⟩ := E
  have e (q) (hq : q ∈ s) :
      (f p).vertical.start j = (f q).vertical.start j ∧ (f p).vertical.stop j = (f q).vertical.stop j :=
    ⟨congrFun (hf.vertex p hp q hq) _, congrFun (hf.vertex p hp q hq) _⟩

  have run : PlacedColumn.IsFamily P s (fun q => (f q).vertical.tower ((v q).column i)) :=
    ⟨hv.vertexLabel i, fun l => hv.diagram (i, l), hf.moves⟩
  refine (run.isRegularFamily ((f p).vertical.le j) ?_).congr ?_
  · intro q hq
    rw [(e q hq).1, (e q hq).2]
    exact (f q).vertical.ordered j
  · intro q hq
    rw [(e q hq).1, (e q hq).2]
    rfl

lemma mapGrid (hf : IsSmoothFamily P s f) (hv : DiagramGrid.IsFamily P s v) :
    DiagramGrid.IsFamily P s (fun q => (f q).mapGrid (v q)) := by
  refine ⟨fun j r => hf.hz.mark
    (c := fun i q => (v q).vertexLabel i ((f q).vertical.vertex r)) (fun i => ?_) j,
    fun j => hf.hz.juxtapose (fun i => hf.diagram hv i j.2) j.1⟩
  by_cases E : s.Nonempty
  swap; · exact fun _ h => (E ⟨_, h⟩).elim
  obtain ⟨p, hp⟩ := E
  exact (hv.vertexLabel i ((f p).vertical.vertex r)).congr
    (fun q hq => congrArg ((v q).vertexLabel i) (congrFun (hf.vertex _ hq _ hp) r))

lemma mapSlots (hf : IsSmoothFamily P s f) {w : P.X → Cell a → Set Slot}
    (h : ∀ i, SlotFamily P s (fun q => w q i)) (j) :
    SlotFamily P s (fun q => (f q).mapSlots (w q) j) := by
  by_cases E : s.Nonempty
  swap; · exact SlotFamily.empty.congr (fun _ hx => (E ⟨_, hx⟩).elim)
  obtain ⟨p, hp⟩ := E

  refine (SlotFamily.batch (fun i => (f p).hit i j)
    (fun i _ => (h i).put _ (hf.rectangles_moves i)) ?_).congr ?_
  · rintro q hq i k u v _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ x l r
    rw [hf.hits hp hq] at u v
    exact (f q).put_sep u v l r
  · intro q hq
    dsimp only
    rw [mapSlots_set, hf.hits hp hq]

end IsSmoothFamily

lemma mapGrid_preservesPlots :
    ((plot a b).prod (DiagramGrid.plot a)).Map (DiagramGrid.plot b)
      (fun z => z.1.mapGrid z.2) :=
  fun h => DiagramGrid.ok_iff.mpr ((ok_iff.mp h.1).mapGrid (DiagramGrid.ok_iff.mp h.2))

end Bar

end

end OAI.Geometry.Skein.CouponArray
