import OAI.Geometry.ExoticSphere.Sweep.TraceDiagram
import OAI.Geometry.Skein.CylinderSpacing

/-!
Arrange words of wires on disjoint subintervals of a band and compare their evaluations under
rescaling and concatenation.
-/

/-! Fix a band chamber, and terms for its vacuum site. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Sweep.Stack

open Manifold.Gluing Set Function Skein.FramedFamily Skein.PhasedTangle
open Skein.WeightedTangle hiding Interpretation TermPath
open Skein.CylinderReparam (Intervals OrderedPair)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {P : Topology.Prism}

abbrev interval (g : Skein.CylinderReparam.Interval) : Interval := g.toHomothety

lemma interval_le (g : Skein.CylinderReparam.Interval) : interval g ≤ 1 := by
  rw [Interval.le_iff, Interval.one_lo, Interval.one_hi]
  exact ⟨g.neg_one_le_lo, g.hi_le_one⟩

def slotWindow (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X]
    (g : Skein.CylinderReparam.Interval) :
    Window U.cylinder U.cylinder :=
  ⟨rescaleSlot U (interval g), cylinder_hasInterior U⟩

lemma slotWindow_one (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] :
    slotWindow U 1 = Window.id (cylinder_hasInterior U) :=
  Window.ext (rescaleSlot_one U)

lemma slotWindow_mul (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X]
    (g h : Skein.CylinderReparam.Interval) :
    slotWindow U (g*h) = (slotWindow U g).pre (slotWindow U h) :=
  Window.ext (rescaleSlot_mul U (interval_le g) (interval_le h))

lemma slotWindow_zone (g : Skein.CylinderReparam.Interval) {x}
    (hx : x ∈ range (slotWindow U g).e.f) :
    let y : U.X × Band := x
    y.2.val ∈ Ioo g.lo g.hi := by
  obtain ⟨y, rfl⟩ := hx
  change ((rescaleSlot U (interval g)).f y).2.val ∈ _
  rw [rescaleSlot_snd U (interval_le g)]
  change U.X × Band at y
  exact ⟨g.mono y.2.prop.1, g.mono y.2.prop.2⟩

lemma slotWindow_disjoint (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X]
    {g h : Skein.CylinderReparam.Interval} (e : g.hi ≤ h.lo) :
    Disjoint (range (slotWindow U g).e.f) (range (slotWindow U h).e.f) :=
  disjoint_left.mpr fun _ hx hy =>
    ((slotWindow_zone g hx).2.trans_le e).not_gt (slotWindow_zone h hy).1

def windows (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] (g : OrderedPair) :
    VacuumStripPair U :=
  ⟨slotWindow U g.l, slotWindow U g.r, Window.separate (slotWindow_disjoint U g.le)⟩

abbrev SmoothSlots (g : P → Skein.CylinderReparam.Interval) : Prop :=
  SmoothIntervals (fun p => interval (g p))

lemma SmoothSlots.slotWindow (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X]
    {g : P → Skein.CylinderReparam.Interval}
    (h : SmoothSlots g) : SmoothWindows (fun p => slotWindow U (g p)) :=
  h.rescaleSlot U fun _ => interval_le _

lemma interval_slide (g k : Skein.CylinderReparam.Interval) (t : unitInterval) :
    interval (g.slide k t) = (interval g).move (interval k) t :=
  Interval.fun_ext fun x => by
    rw [Interval.move_f]
    change (g.slide k t).f x = _
    rw [Skein.CylinderReparam.Interval.slide_f, Skein.CylinderReparam.cutoff_eq t.prop]

open _root_.CategoryTheory in
lemma SmoothSlots.slide {g k : P → Skein.CylinderReparam.Interval} (h : SmoothSlots g)
    (j : SmoothSlots k)
    (t : P ⟶ Topology.Prism.interval) :
    SmoothSlots (fun p => (g p).slide (k p) (t p).val) := by
  unfold SmoothSlots; rw [funext fun p => interval_slide _ _ (t p)]
  exact h.move j t

abbrev Term (X : Labels) (U : Manifold.Collars.OrientedManifold 2) :=
  ClosedTerm X True (vacuumStrip U)

/-- Difference-list presentation, for strict multiplication. -/
structure DifferenceList (α : Type*) where
  act : List α → List α
  law (xs : List α) : act xs = act [] ++ xs

namespace DifferenceList
variable {α : Type*}

abbrev nil : DifferenceList α := ⟨fun x => x, fun _ => rfl⟩

abbrev mul (a b : DifferenceList α) : DifferenceList α where
  act xs := a.act (b.act xs)
  law xs := by rw [a.law (b.act xs),a.law (b.act []),b.law xs,List.append_assoc]

def items (a : DifferenceList α) : List α := a.act []

lemma mul_items (a b : DifferenceList α) : (mul a b).items = a.items ++ b.items :=
  a.law (b.act [])

def single (x : α) : DifferenceList α := ⟨(x :: ·), fun _ => rfl⟩

end DifferenceList

abbrev Word (X : Labels) (U : Manifold.Collars.OrientedManifold 2) :=
  DifferenceList (Stack.Term X U)

abbrev singleton (x : Stack.Term X U) : Word X U := DifferenceList.single x

abbrev nil : Word X U := DifferenceList.nil

scoped infixr:70 " ◆ " => DifferenceList.mul

structure Layout {α : Type*} (a : DifferenceList α) where
  intervals : Intervals
  size : intervals.length = a.items.length
  space : intervals.Spaced

namespace Layout

section
variable {α : Type*} {a b c : DifferenceList α} {x : α}

lemma ext {s t : Layout a} (h : s.intervals = t.intervals) : s = t := by
  cases s; cases t; cases h; rfl

def nil : Layout (DifferenceList.nil (α := α)) :=
  ⟨[], rfl, Intervals.spaced_nil⟩

def here (g : Skein.CylinderReparam.Interval) : Layout (DifferenceList.single x) :=
  ⟨[g], rfl, Intervals.spaced_one _⟩

def rescale (s : Layout a) (g : Skein.CylinderReparam.Interval) : Layout a where
  intervals := Intervals.scale g s.intervals
  size := (Intervals.scale_length ..).trans s.size
  space := (Intervals.scale_spaced ..).mpr s.space

lemma rescale_here (g : Skein.CylinderReparam.Interval) :
    (here (x := x) 1).rescale g = here g :=
  ext (congrArg (fun k => [k]) (mul_one _))

def stack (s : Layout a) (t : Layout b) (g : OrderedPair) : Layout (a ◆ b) where
  intervals := Intervals.orderedPair s.intervals t.intervals g
  size := by rw [Intervals.orderedPair_length,s.size,t.size,DifferenceList.mul_items,List.length_append]
  space := Intervals.orderedPair_spaced s.space t.space _

lemma nil_stack (s : Layout a) (g : OrderedPair) : Layout.nil.stack s g = s.rescale g.r := rfl

lemma stack_nil (s : Layout a) (g : OrderedPair) : s.stack Layout.nil g = s.rescale g.l :=
  ext (Intervals.orderedPair_nil_right ..)

structure Align (b r d s : OrderedPair) : Prop where
  left : r.l * b.l = s.l
  middle : r.l * b.r = s.r * d.l
  right : r.r = s.r * d.r

lemma thirds_align : Align .half .late .half .early :=
  ⟨OrderedPair.alignL, OrderedPair.alignM, OrderedPair.alignR⟩

lemma Align.stack_stack {i r j u} (h : Align i r j u)
    (s : Layout a) (t : Layout b) (w : Layout c) :
    (s.stack t i).stack w r = s.stack (t.stack w j) u := by
  have sc (g : Skein.CylinderReparam.Interval) (v w : Intervals) :
      Intervals.scale g (v++w) = Intervals.scale g v ++ Intervals.scale g w := List.map_append
  apply ext
  simp only [stack, Intervals.orderedPair, sc, Intervals.scale_scale, List.append_assoc, h.left,
      h.middle, h.right]

private lemma exists_tape (n : ℕ) : ∃ t : Intervals, t.Spaced ∧ t.length = n := by
  induction n with
  | zero => exact ⟨[],Intervals.spaced_nil,rfl⟩
  | succ n ih =>
    obtain ⟨t, h, e⟩ := ih
    exact ⟨_, Intervals.orderedPair_spaced h (Intervals.spaced_one 1) .half, by rw [Intervals.orderedPair_length, e]; rfl⟩

def center (a : DifferenceList α) : Layout a :=
  Classical.choice (by
    obtain ⟨t, h, e⟩ := exists_tape a.items.length
    exact ⟨⟨t, e, h⟩⟩)

def slide (s t : Layout a) (r : unitInterval) : Layout a where
  intervals := Intervals.slide s.intervals t.intervals r
  size := (Intervals.slide_length (s.size.trans t.size.symm) _).trans s.size
  space := Intervals.slide_spaced s.space t.space _

lemma slide_zero (s t : Layout a) : s.slide t 0 = s :=
  ext (Intervals.slide_zero (s.size.trans t.size.symm))

lemma slide_one (s t : Layout a) : s.slide t 1 = t :=
  ext (Intervals.slide_one (s.size.trans t.size.symm))

lemma slide_self (s : Layout a) (r : unitInterval) : s.slide s r = s :=
  ext (Intervals.slide_self ..)

lemma stack_slide (s s' : Layout a) (t t' : Layout b) (g : OrderedPair) (r : unitInterval) :
    (s.slide s' r).stack (t.slide t' r) g = (s.stack t g).slide (s'.stack t' g) r :=
  ext (Intervals.orderedPair_slide (s.size.trans s'.size.symm) ..)

lemma slide_stack (s : Layout a) (t : Layout b) (g k : OrderedPair) (r : unitInterval) :
    s.stack t (g.slide k r) = (s.stack t g).slide (s.stack t k) r :=
  ext (Intervals.slide_orderedPair ..)

lemma slide_rescale (s : Layout a) (g k : Skein.CylinderReparam.Interval) (r : unitInterval) :
    s.rescale (g.slide k r) = (s.rescale g).slide (s.rescale k) r :=
  ext (Intervals.slide_scale ..)

lemma rescale_one (s : Layout a) : s.rescale 1 = s :=
  ext (Intervals.scale_one ..)

def intervalSlot (s : Layout a) (i : Fin a.items.length) : Skein.CylinderReparam.Interval :=
  s.intervals[i.val]'(by rw [s.size]; exact i.isLt)

lemma intervalSlot_order (s : Layout a) (i j : Fin a.items.length) (h : i < j) :
    (s.intervalSlot i).hi ≤ (s.intervalSlot j).lo :=
  List.pairwise_iff_getElem.mp s.space i.val j.val _ _ h

lemma intervalSlot_slide (s t : Layout a) (r : unitInterval) (i) :
    (s.slide t r).intervalSlot i = (s.intervalSlot i).slide (t.intervalSlot i) r := by
  simp [intervalSlot, slide, Intervals.slide]

def SmoothLayouts (s : P → Layout a) : Prop :=
  ∀ i, SmoothSlots (fun p => (s p).intervalSlot i)

lemma SmoothLayouts.const (s : Layout a) : SmoothLayouts (fun _ : P => s) :=
  fun _ => SmoothIntervals.const _

open _root_.CategoryTheory in
lemma SmoothLayouts.slide {s t : P → Layout a} (h : SmoothLayouts s) (k : SmoothLayouts t)
    (v : P ⟶ Topology.Prism.interval) :
    SmoothLayouts (fun p => (s p).slide (t p) (v p)) := by
  intro i
  rw [funext fun p => intervalSlot_slide (s p) (t p) (v p) i]
  exact (h i).slide (k i) v

open _root_.CategoryTheory in
lemma SmoothLayouts.edge (s t : Layout a) :
    SmoothLayouts (P := Topology.Prism.interval) (s.slide t) :=
  (SmoothLayouts.const s).slide (SmoothLayouts.const t) (𝟙 Topology.Prism.interval)

end

section

variable {α : Type*} {a : DifferenceList α}

/-- Sum specifying the output. -/
def supportSum (x : List (Stack.Term X U)) (t : Intervals) : MarkedWire X U.cylinder :=
  (List.zipWith (fun y g => (markedWire y).push (slotWindow U g).e) x t).sum

lemma supportSum_append {x : List (Stack.Term X U)} {s : Intervals} (e : x.length = s.length)
    (y : List (Stack.Term X U)) (t : Intervals) :
    supportSum (x++y) (s++t) = supportSum x s + supportSum y t := by
  rw [supportSum, List.zipWith_append e, List.sum_append]; rfl

lemma supportSum_scale (x : List (Stack.Term X U)) (s : Intervals)
    (g : Skein.CylinderReparam.Interval) :
    supportSum x (Intervals.scale g s) = (supportSum x s).push (slotWindow U g).e := by
  induction x generalizing s with
  | nil => exact (MarkedWire.push_zero ..).symm
  | cons y x ih =>
    cases s with
    | nil => exact (MarkedWire.push_zero ..).symm
    | cons h s =>
      change (markedWire y).push (slotWindow U (g*h)).e + supportSum x (Intervals.scale g s) =
        ((markedWire y).push (slotWindow U h).e + supportSum x s).push _
      rw [slotWindow_mul, ih, MarkedWire.push_add, MarkedWire.push_push]
      rfl

def disjointWindows (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] (s : Layout a) :
    DisjointWindows (fun _ : Fin a.items.length => U.cylinder) U.cylinder where
  box i := slotWindow U (s.intervalSlot i)
  apart := by
    intro i j n
    rcases lt_or_gt_of_ne n with h|h
    · exact slotWindow_disjoint U (s.intervalSlot_order i j h)
    · exact (slotWindow_disjoint U (s.intervalSlot_order j i h)).symm

def evaluateWith (s : Layout a) (f : α → Stack.Term X U) : Stack.Term X U :=
  ((s.disjointWindows U).term X True).plug fun i => f (a.items.get i)

lemma markedWire_evaluateWith (s : Layout a) (f : α → Stack.Term X U) :
    markedWire (s.evaluateWith f) = supportSum (a.items.map f) s.intervals := by
  rw [evaluateWith, markedWire_plug, DisjointWindows.markedWire_term, zero_add,
      finsum_eq_sum_of_fintype, supportSum]
  let slots :=
    fun i : Fin a.items.length => (markedWire (f (a.items.get i))).push
      (slotWindow U (s.intervalSlot i)).e
  change ∑ i, slots i = _
  rw [← List.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem (by simp [s.size])
  intro i hi hj
  simp [slots, intervalSlot]

end

variable {a b : Word X U}

def evaluate (s : Layout a) : Stack.Term X U :=
  s.evaluateWith id

lemma SmoothLayouts.evaluate {s : P → Layout a} (h : SmoothLayouts s) :
    TermPlot (fun p => (s p).evaluate) :=
  (DisjointWindows.term_smoothFamily (A := fun p => (s p).disjointWindows U)
      (fun i => (h i).slotWindow U) X True).plug
    (fun i => TermPlot.const (a.items.get i))

lemma markedWire_evaluate (s : Layout a) :
    markedWire s.evaluate = supportSum a.items s.intervals := by rw [evaluate,markedWire_evaluateWith,List.map_id]

lemma evaluate_nil :
    (Layout.nil : Layout (Stack.nil : Word X U)).evaluate = empty X True _ :=
  markedWire_ext (by rw [markedWire_evaluate, markedWire_empty]; rfl)

lemma evaluate_here (x : Stack.Term X U) (g : Skein.CylinderReparam.Interval) :
    (here (x := x) g).evaluate = (slotWindow U g).up x := by
  apply markedWire_ext; rw [markedWire_evaluate, Window.markedWire_up]
  exact add_zero _

lemma evaluate_full (x : Stack.Term X U) :
    (here (x:=x) 1).evaluate = x := by rw [evaluate_here,slotWindow_one,Window.up_id]

lemma evaluate_rescale (s : Layout a) (g : Skein.CylinderReparam.Interval) :
    (s.rescale g).evaluate = (slotWindow U g).up s.evaluate :=
  markedWire_ext (by rw [markedWire_evaluate, Window.markedWire_up, markedWire_evaluate]; exact supportSum_scale ..)

lemma evaluate_stack (s : Layout a) (t : Layout b) (g : OrderedPair) :
    (s.stack t g).evaluate = (windows U g).pair s.evaluate t.evaluate := by
  apply markedWire_ext
  rw [markedWire_evaluate, DifferenceList.mul_items, WindowPair.markedWire_pair,
      Window.markedWire_up, Window.markedWire_up,
    markedWire_evaluate, markedWire_evaluate]
  exact (supportSum_append (s.rescale g.l).size.symm b.items (t.rescale g.r).intervals).trans
    (congrArg₂ (· + ·) (supportSum_scale a.items s.intervals g.l) (supportSum_scale b.items t.intervals g.r))

end Layout
end Sweep.Stack

end

end OAI.Geometry.ExoticSphere
