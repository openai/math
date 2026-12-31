module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealSession
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticBlitRail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealBooth

/-!
# Wage profile spaces at the packet nodes

For F.D5, with D6 sessions. We use joint launch tensors (`Sw`) on edges
and open intercept profiles (`Due`) on legs, for the missing equations.
The joint parameter is the session with all tag values; we require slow
dependence when varying a tag. We take fields on the entire parameter
table, imposing support in a set of eligible sessions. Helpers are
provided for closed additive conditions here.

We'll work with the cloths of a pair separately to solve missing
equations. We refer also to a single cloth or a whole loom as a
`Strip`; the corresponding profile spaces can be formed using a
subtype of the parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- We often have function spaces with many curried arguments.

set_option synthInstance.maxSize 2048

@[expose] public section
noncomputable section

section
namespace Place.Atlas

open ZoomCalc
variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-- Retraction to intercept data. The passive stays fixed. -/
def scores (a : Atlas b) (c : a.Cell) (r : Ray b.page) (z : Booth) : Elastic.YT :=
  let l := a.line c r
  (![z.1 1 - l.vX * z.1 2, z.1 0 - (l.vZ - a.lamp.τ^3 * l.cost) * z.1 2], z.2)

end Place.Atlas
end

section
namespace Elastic

open ZoomCalc Ultra Place
open scoped ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

abbrev PS (a : Atlas b) := Session a × Tags b

def syrup (b : Book) : Code where
  D := b.cup.set
  ok := Delicious
  const := Trolley.const
  add := Trolley.add
  mul := Delicious.mul
  neg := Trolley.neg
  close := Delicious.«seal»

/-- Plot test varying just one tag, holding everything else fixed. -/
def foilTracks (b : Book) (A : Type) : Tracks (A × Tags b) where
  toTests := .discrete _
  code := syrup b
  plot p := ∃ s t g, p = fun w => (s, Function.update t g w)

variable (a : Atlas b) (n : Node b.page)

def tracks : Tracks (PS a) := foilTracks b _

def layout : Layout dims n.kind (PS a) where
  widths := b.loomWidths (n.date.val + 0.2)
  center p := a.middle p.1.cell n
  mark i p := ![a.bias p.1.cell (n.ray i), 0]
  tests := tracks a
  passive := b.passive (n.date.val + 0.2)

namespace WageMac

abbrev Sw := Joint.Span dims n.kind (PS a)

abbrev Due := Joint.Open dims n.kind (PS a)

abbrev Pairing := Sw a n × Due a n

variable {a} (U : Set (Session a))

def SpanOK (W : Sw a n) : Prop :=
  (layout a n).SpanOK W ∧ ∀ e w z, z.1 ∉ U → W e w z = 0

def OpenOK (R : Due a n) : Prop :=
  (layout a n).OpenOK R ∧ ∀ i α β z, z.1 ∉ U → R i α β z = 0

def BulkOK (f : Joint.Bulk (PS a)) : Prop :=
  (layout a n).BulkOK f ∧ ∀ i j z, z.1 ∉ U → f i j z = 0

def OK (x : Pairing a n) : Prop :=
  SpanOK n U x.1 ∧ OpenOK n U x.2

def White (W : Sw a n) : Prop :=
  ∀ e w, W e w ≠ 0 → dims.Feature e ∧ w = 0

def Filler (W : Sw a n) : Prop :=
  ∀ e, dims.Feature e → W e = 0

/-! ## Strips of a packet -/

/-- Indexing a smaller combinatorial shape in the packet shape.
We need profiles on a pair; to solve we get them on each square separately.
On a loom we use an identity strip. -/
structure Strip (k' k : Kind) where
  leg : Leg k → Leg k'
  edge : Edge k → Edge k'

namespace Strip
variable {k' k : Kind}

def ident (k) : Strip k k :=
  ⟨id, id⟩

def cloth (f : dims.Fiber k') : Strip k' .square :=
  ⟨dims.patch f, dims.stitch f⟩

inductive Proper : {k' k : Kind} → Strip k' k → Prop
  | loom : Proper (ident .loom)
  | pair (f : dims.Fiber .pair) : Proper (cloth f)

end Strip

abbrev Dept := U × Tags b

abbrev file {U : Set (Session a)} (p : Dept U) : PS a := (p.1, p.2)

def deptLayout (a : Atlas b) (n : Node b.page) (k : Kind) (m : Strip n.kind k)
    (U : Set (Session a)) : Layout dims k (Dept U) where
  widths := (layout a n).widths
  center p := (layout a n).center (file p)
  mark i p := (layout a n).mark (m.leg i) (file p)
  tests := foilTracks b _
  passive := (layout a n).passive

/-! ## Closedness -/

section
variable {X : Type} [AddCommGroup X] [Prices X]

omit [Request] [Design] [Forecast] [Zoom]

private theorem firmAnd {S T : X → Prop} (hs : Firm S) (ht : Firm T) :
    Firm (fun x => S x ∧ T x) where
  zero := ⟨hs.zero, ht.zero⟩
  add h k := ⟨hs.add h.1 k.1, ht.add h.2 k.2⟩
  neg h := ⟨hs.neg h.1, ht.neg h.2⟩
  close h := ⟨hs.close (fun r => let ⟨_, s, h⟩ := h r; ⟨_, s.1, h⟩),
    ht.close (fun r => let ⟨_, s, h⟩ := h r; ⟨_, s.2, h⟩)⟩

private theorem firmZero [PriceGroup X] (p : Prop) :
    Firm (fun x : X => p → x = 0) where
  zero _ := rfl
  add h k hp := by rw [h hp, k hp, add_zero]
  neg h hp := by rw [h hp, neg_zero]
  close h hp := zero_of_price fun r => by
    obtain ⟨_, s, h⟩ := h r
    rwa [s hp, sub_zero] at h

end

theorem firm_span : Firm (SpanOK n U) :=
  firmAnd (layout a n).firm_span (.pi fun _ => .pi fun _ => .pi fun _ => firmZero _)

theorem firm_open : Firm (OpenOK n U) :=
  firmAnd (layout a n).firm_open (.pi fun _ => .pi fun _ => .pi fun _ => .pi fun _ => firmZero _)

theorem firm_bulk : Firm (BulkOK n U) :=
  firmAnd (layout a n).firm_bulk (.pi fun _ => .pi fun _ => .pi fun _ => firmZero _)

theorem firm : Firm (OK n U) :=
  (firm_span n U).prod (firm_open n U)

theorem firm_white : Firm (White (a := a) n) := by
  have : White (a := a) n =
      fun W => ∀ e w, ¬(dims.Feature e ∧ w = 0) → W e w = 0 := by
    funext W
    exact propext (forall_congr' fun _ => forall_congr' fun _ => not_imp_comm)
  rw [this]
  exact .pi fun _ => .pi fun _ => firmZero _

theorem firm_filler : Firm (Filler (a := a) n) :=
  .pi fun _ => firmZero _

variable {n U}

namespace SpanOK
variable {x y : Sw a n}

theorem zero : SpanOK n U 0 := (firm_span n U).zero

theorem add (hx : SpanOK n U x) (hy : SpanOK n U y) : SpanOK n U (x + y) :=
  (firm_span n U).add hx hy

theorem sub (hx : SpanOK n U x) (hy : SpanOK n U y) : SpanOK n U (x - y) :=
  (firm_span n U).sub hx hy

theorem mono {V : Set (Session a)} (hx : SpanOK n U x) (h : U ⊆ V) : SpanOK n V x :=
  ⟨hx.1, fun _ _ _ u => hx.2 _ _ _ (mt (fun hu => h hu) u)⟩

end SpanOK

namespace OpenOK
variable {x y : Due a n}

theorem zero : OpenOK n U 0 := (firm_open n U).zero

theorem add (hx : OpenOK n U x) (hy : OpenOK n U y) : OpenOK n U (x + y) :=
  (firm_open n U).add hx hy

theorem sub (hx : OpenOK n U x) (hy : OpenOK n U y) : OpenOK n U (x - y) :=
  (firm_open n U).sub hx hy

theorem mono {V : Set (Session a)} (hx : OpenOK n U x) (h : U ⊆ V) : OpenOK n V x :=
  ⟨hx.1, fun _ _ _ _ u => hx.2 _ _ _ _ (mt (fun hu => h hu) u)⟩

end OpenOK

namespace BulkOK
variable {x y : Joint.Bulk (PS a)}

theorem zero : BulkOK n U 0 := (firm_bulk n U).zero

theorem add (hx : BulkOK n U x) (hy : BulkOK n U y) : BulkOK n U (x + y) :=
  (firm_bulk n U).add hx hy

theorem sub (hx : BulkOK n U x) (hy : BulkOK n U y) : BulkOK n U (x - y) :=
  (firm_bulk n U).sub hx hy

theorem mono {V : Set (Session a)} (hx : BulkOK n U x) (h : U ⊆ V) : BulkOK n V x :=
  ⟨hx.1, fun _ _ _ u => hx.2 _ _ _ (mt (fun hu => h hu) u)⟩

end BulkOK

namespace OK
variable {x y : Pairing a n}

theorem zero : OK n U 0 := (firm n U).zero

theorem add (hx : OK n U x) (hy : OK n U y) : OK n U (x + y) :=
  (firm n U).add hx hy

theorem sub (hx : OK n U x) (hy : OK n U y) : OK n U (x - y) :=
  (firm n U).sub hx hy

theorem mono {V : Set (Session a)} (hx : OK n U x) (h : U ⊆ V) : OK n V x :=
  ⟨hx.1.mono h, hx.2.mono h⟩

end OK

end WageMac
end Elastic
end

/-!
## Pasting in the compact missing-equation solver

We work on packets with many edges, allowing both feature and filler inputs.
But to get surjectivity onto the missing equations we'll only use filler.
This separates into smaller, uniform problems (F.D5, D8). Here we give
the reduction; the only requirement on the additive operator is the
locality coming from the packet incidences.

A smaller problem uses a strip. There's a second technical aspect of
the reduction: the subproblem can use restricted parameters (so that
nondegeneracy conditions hold everywhere). We explain here why
extension by zero to the full parameter table is harmless.
-/

namespace Elastic.WageMac

open ZoomCalc Ultra Place
open scoped ZoomCalc.Tablet Classical

variable [Request] [Design]

namespace Strip.Proper
variable {k' k : Kind} {m : Strip k' k}

lemma leg_inj (hm : m.Proper) : Function.Injective m.leg := by
  cases hm with
  | loom => exact Function.injective_id
  | pair => exact fun _ _ h => congrArg Prod.snd h

lemma edge_inj (hm : m.Proper) : Function.Injective m.edge := by
  cases hm with
  | loom => exact Function.injective_id
  | pair => exact fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)

lemma hit (hm : m.Proper) (e : Edge k) (p : Part) :
    dims.hit (m.edge e) p = m.leg (dims.hit e p) := by
  cases hm <;> rfl

lemma part (hm : m.Proper) (i : Leg k) :
    dims.part (m.leg i) = dims.part i := by
  cases hm <;> rfl

lemma not_feature (hm : m.Proper) (e : Edge k) :
    ¬ dims.Feature (m.edge e) := by
  cases hm <;> intro h <;> cases h

lemma on (hm : m.Proper) (e : Edge k) (i : Leg k) :
    dims.On (m.edge e) (m.leg i) ↔ dims.On e i := by
  rw [Dim.On, Dim.On, hm.part, hm.hit, hm.leg_inj.eq_iff]

lemma sum {X : Type} [AddCommMonoid X] (hm : m.Proper) (F : Edge k' → X)
    (h : ∀ e, e ∉ Set.range m.edge → F e = 0) :
    ∑ e, F e = ∑ e, F (m.edge e) :=
  (Fintype.sum_of_injective _ hm.edge_inj (fun e => F (m.edge e)) F h (fun _ => rfl)).symm

end Strip.Proper

variable [Forecast] [Zoom] {b : Book} {a : Atlas b} {n : Node b.page}
  {U : Set (Session a)} {q : ℝ}

/-! ## Extension and restriction -/

section
variable {X : Type}

def shrink (U : Set (Session a)) (f : PS a → X) (p : Dept U) : X := f (file p)

def spread [Zero X] (f : Dept U → X) (p : PS a) : X :=
  if h : p.1 ∈ U then f (⟨p.1, h⟩, p.2) else 0

lemma spread_file [Zero X] (f : Dept U → X) (p : Dept U) :
    spread f (file p) = f p := dite_eq_left p.1.prop

lemma spread_off [Zero X] (f : Dept U → X) {p : PS a} (hp : p.1 ∉ U) :
    spread f p = 0 := dite_eq_right hp

lemma spread_add [AddCommGroup X] (f g : Dept U → X) :
    spread (f + g) = spread f + spread g := by
  funext p
  simp only [Pi.add_apply, spread]
  split <;> simp

lemma spread_price [AddCommGroup X] [Prices X] [PriceGroup X] {f : Dept U → X}
    (h : Price q f) : Price q (spread f) := by
  intro p
  unfold spread
  split
  · apply h
  · exact .zero

variable {R : Type} [Reps X R] {s : Box (PS a) X}

def shrunk (U : Set (Session a)) (s : Box (PS a) X) : Box (Dept U) X :=
  ⟨s.tests, fun p => s.fits (file p)⟩

lemma comfy_shrink (U : Set (Session a)) {f : PS a → X → KC} (hf : Comfy (tracks a) s f) :
    Comfy (foilTracks b _) (shrunk U s) (shrink U f) where
  lift := hf.lift.comp (LiftsOn.id.fst.fst.val.pair LiftsOn.id.fst.snd |>.pair LiftsOn.id.snd)
    (Set.mapsTo_univ ..)
  arc hp hx := hf.arc (by rw [show _ = _ from hp]; rfl) hx
  tie hp := hf.tie (congrArg file hp)
  supp h := hf.supp h
  slow x := by
    rintro ⟨s, t, g, rfl⟩
    exact hf.slow x ⟨s.val, t, g, rfl⟩

lemma comfy_spread (hU : Lifts (· ∈ U)) {f : Dept U → X → KC}
    (hf : Comfy (foilTracks b _) (shrunk U s) f) :
    Comfy (tracks a) s (spread f) where
  lift := by
    refine (hU.comp LiftsOn.id.fst.fst (Set.mapsTo_univ ..)).split ?_ ?_
    · rw [liftsOn_iff_restrict]
      let R := {p : PS a × X | p ∈ Set.univ ∧ p.1.1 ∈ U}
      let g : R → Dept U × X := fun p => ((⟨p.val.1.1, p.prop.2⟩, p.val.1.2), p.val.2)
      have hl : Lifts g :=
        ((LiftsOn.id.val.fst.fst.subtype_mk _).pair LiftsOn.id.val.fst.snd).pair LiftsOn.id.val.snd
      refine (hf.lift.comp hl (Set.mapsTo_univ ..)).congr (fun p _ => ?_)
      exact congrFun (spread_file f (g p).1) _ |>.symm
    · exact (LiftsOn.const 0).congr fun p h => (congrFun (spread_off f h.2) _).symm
  arc {p x} hp hx := by
    rw [show _ = _ from hp]
    by_cases h : (p 0).1 ∈ U
    · simp only [spread, dite_eq_left h]
      exact hf.arc rfl hx
    · simp only [spread_off f h]
      exact .const 0
  tie {p p' x x'} hp hx := by
    rw [← show p = p' from hp]
    unfold spread
    split
    · exact hf.tie rfl hx
    · rfl
  supp := by
    intro p x
    unfold spread
    split
    · intro h
      exact hf.supp h
    · exact fun h => (h rfl).elim
  slow x := by
    rintro ⟨p, t, g, rfl⟩
    by_cases h : p ∈ U
    · simp only [spread, dite_eq_left h]
      exact hf.slow x ⟨⟨p, h⟩, t, g, rfl⟩
    · simp only [spread, dite_eq_right h]
      exact (tracks a).code.const 0

end

/-! ## Strip operations -/

variable {k : Kind}

abbrev Batten (U : Set (Session a)) (k : Kind) :=
  Joint.Span dims k (Dept U) × Joint.Open dims k (Dept U)

namespace Strip

variable (n : Node b.page) (m : Strip n.kind k)

abbrev border (U : Set (Session a)) := deptLayout a n k m U

def Neat (x : Batten U k) : Prop :=
  (border n m U).SpanOK x.1 ∧ (border n m U).OpenOK x.2

def pushW (f : Joint.Span dims k (Dept U)) : Sw a n := fun e =>
  if h : e ∈ Set.range m.edge then fun w => spread (f h.choose w)
  else 0

def pushM (f : Joint.Open dims k (Dept U)) : Due a n := fun i =>
  if h : i ∈ Set.range m.leg then fun α β => spread (f h.choose α β)
  else 0

def pullM (U : Set (Session a)) (f : Due a n) : Joint.Open dims k (Dept U) :=
  fun i α β => shrink U (f (m.leg i) α β)

def push (x : Batten U k) : Pairing a n :=
  (m.pushW n x.1, m.pushM n x.2)

variable (f : Joint.Span dims k (Dept U)) (g : Joint.Open dims k (Dept U))

lemma pushW_off {e} (h : e ∉ Set.range m.edge) : m.pushW n f e = 0 := dite_eq_right h

lemma pushM_off {i} (h : i ∉ Set.range m.leg) : m.pushM n g i = 0 := dite_eq_right h

lemma push_add (x y : Batten U k) : m.push n (x + y) = m.push n x + m.push n y := by
  simp only [push, Prod.fst_add, Prod.snd_add]
  rw [Prod.mk_add_mk]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · funext e
    rw [Pi.add_apply]
    unfold pushW
    split
    · exact funext fun _ => spread_add _ _
    · rw [add_zero]
  · funext i
    rw [Pi.add_apply]
    unfold pushM
    split
    · exact funext fun _ => funext fun _ => spread_add _ _
    · rw [add_zero]

lemma push_price {x : Batten U k} (h : Price q x) : Price q (m.push n x) := by
  constructor
  · change Price q (m.pushW n x.1)
    intro e
    unfold pushW
    split
    · exact fun w => spread_price (h.1 _ w)
    · exact .zero
  · change Price q (m.pushM n x.2)
    intro i
    unfold pushM
    split
    · exact fun α β => spread_price (h.2 _ α β)
    · exact .zero

lemma pullM_ok {F : Due a n} (h : OpenOK n U F) :
    (m.border n U).OpenOK (m.pullM n U F) :=
  fun i α β => comfy_shrink U (h.1 (m.leg i) α β)

namespace Proper

variable {m}
variable (hm : m.Proper)
include hm

lemma pushW_edge (e) (w) : m.pushW n f (m.edge e) w = spread (f e w) := by
  have h := Set.mem_range_self (f := m.edge) e
  simp only [pushW, dite_eq_left h, hm.edge_inj h.choose_spec]

lemma pushM_leg (i) (α β) : m.pushM n g (m.leg i) α β = spread (g i α β) := by
  have h := Set.mem_range_self (f := m.leg) i
  simp only [pushM, dite_eq_left h, hm.leg_inj h.choose_spec]

lemma shrunk_W (e : Edge k) :
    shrunk U ((layout a n).W (m.edge e)) = (m.border n U).W e := by
  unfold Layout.W
  simp_rw [hm.hit]
  rfl

lemma push_filler (x : Batten U k) : Filler n (m.push n x).1 := by
  intro e he
  exact m.pushW_off n x.1 (by rintro ⟨e, rfl⟩; exact hm.not_feature e he)

lemma push_ok (hU : Lifts (· ∈ U)) {x : Batten U k} (h : m.Neat n x) :
    OK n U (m.push n x) := by
  change SpanOK _ _ (m.pushW n x.1) ∧ OpenOK _ _ (m.pushM n x.2)
  refine ⟨⟨fun e w => ?_, fun e w z hz => ?_⟩, ⟨fun i α β => ?_, fun i α β z hz => ?_⟩⟩
  · by_cases he : e ∈ Set.range m.edge
    · obtain ⟨e, rfl⟩ := he
      rw [hm.pushW_edge]
      apply comfy_spread hU
      rw [hm.shrunk_W]
      exact h.1 e w
    rw [m.pushW_off _ _ he]
    exact .zero
  · unfold pushW
    split
    · exact spread_off _ hz
    · rfl
  · by_cases hi : i ∈ Set.range m.leg
    · obtain ⟨i, rfl⟩ := hi
      rw [hm.pushM_leg]
      exact comfy_spread (s := (layout a n).M _) hU (h.2 i α β)
    rw [m.pushM_off _ _ hi]
    exact .zero
  · unfold pushM
    split
    · exact spread_off _ hz
    · rfl

end Proper
end Strip

def pushS (f : Joint.Bulk (Dept U)) : Joint.Bulk (PS a) :=
  fun i j => spread (f i j)

def pullS (U : Set (Session a)) (f : Joint.Bulk (PS a)) : Joint.Bulk (Dept U) :=
  fun i j => shrink U (f i j)

lemma pushS_ok (hU : Lifts (· ∈ U)) {m : Strip n.kind k} {f : Joint.Bulk (Dept U)}
    (h : (m.border n U).BulkOK f) : BulkOK n U (pushS f) :=
  ⟨fun i j => comfy_spread (s := (layout a n).X) hU (h i j),
    fun _ _ _ hz => spread_off _ hz⟩

lemma pullS_ok (m : Strip n.kind k) {f : Joint.Bulk (PS a)} (h : BulkOK n U f) :
    (m.border n U).BulkOK (pullS U f) :=
  fun i j => comfy_shrink U (h.1 i j)

lemma pushS_price {f : Joint.Bulk (Dept U)} (h : Price q f) : Price q (pushS f) :=
  fun i j => spread_price (h i j)

lemma pushS_add (f g : Joint.Bulk (Dept U)) : pushS (f + g) = pushS f + pushS g :=
  funext fun _ => funext fun _ => spread_add _ _

lemma pushS_swap {f : Joint.Bulk (Dept U)} (h : ∀ i j, f i j = f j i) (i j) :
    pushS f i j = pushS f j i := congrArg spread (h i j)

/-! ## Pasting -/

structure Clings (U : Set (Session a)) (miss : Pairing a n → Due a n) : Prop where
  ok {x} : OK n U x → OpenOK n U (miss x)
  add {x y} : OK n U x → OK n U y → miss (x + y) = miss x + miss y
  cling {x} : OK n U x → ∀ i, x.2 i = 0 → (∀ e, dims.On e i → x.1 e = 0) → miss x i = 0

namespace Clings

variable {miss : Pairing a n → Due a n}

lemma zero (h : Clings U miss) : miss 0 = 0 :=
  funext fun i => h.cling .zero i rfl (fun _ _ => rfl)

lemma off (h : Clings U miss) {m : Strip n.kind k} (hm : m.Proper)
    {x : Batten U k} (hx : OK n U (m.push n x))
    {i} (hi : i ∉ Set.range m.leg) :
    miss (m.push n x) i = 0 := by
  apply h.cling hx i (m.pushM_off _ _ hi)
  intro e he
  apply m.pushW_off
  rintro ⟨e, rfl⟩
  exact hi ⟨_, (hm.hit ..).symm.trans he⟩

omit [Forecast] [Zoom] in
lemma cover {k' : Kind} (h : k' = .loom ∨ k' = .pair) (i : Leg k') :
    ∃ k, ∃ m : Strip k' k, m.Proper ∧ i ∈ Set.range m.leg := by
  rcases h with rfl | rfl
  · exact ⟨_, _, .loom, i, rfl⟩
  · exact ⟨_, _, .pair i.1, i.2, rfl⟩

lemma pull_eq {m : Strip n.kind k} {f g : Due a n} (hf : OpenOK n U f) (hg : OpenOK n U g)
    (he : m.pullM n U f = m.pullM n U g) {i} (hi : i ∈ Set.range m.leg) :
    f i = g i := by
  obtain ⟨i, rfl⟩ := hi
  funext α β p
  by_cases hp : p.1 ∈ U
  · exact congrArg (fun w : Joint.Open dims k (Dept U) =>
      w i α β (⟨p.1, hp⟩, p.2)) he
  · rw [hf.2 _ _ _ _ hp, hg.2 _ _ _ _ hp]

/-- To solve, successively clear the residual on strips, even though we do not
use any disjointness of strips. The residual need not be updated numerically:
it's either zero or the original target on each leg. -/
lemma solve (h : Clings U miss) (hU : Lifts (· ∈ U)) (hk : n.kind = .loom ∨ n.kind = .pair)
    {r : ℝ}
    (patch : ∀ (k : Kind) (m : Strip n.kind k), m.Proper →
      ∀ f, (m.border n U).OpenOK f → Price q f →
        ∃ x, m.Neat n (U := U) x ∧ Price r x ∧ m.pullM n U (miss (m.push n x)) = f)
    {f} (hf : OpenOK n U f) (pf : Price q f) :
    ∃ x, OK n U x ∧ Filler n x.1 ∧ Price r x ∧ miss x = f := by
  suffices build : ∀ t : Finset (Leg n.kind), ∃ x,
      OK n U x ∧ Filler n x.1 ∧ Price r x ∧
      ∀ i, miss x i = f i ∨ (i ∉ t ∧ miss x i = 0) by
    obtain ⟨x, hx, fx, px, ex⟩ := build Finset.univ
    exact ⟨x, hx, fx, px, funext fun i => (ex i).resolve_right fun he => he.1 (Finset.mem_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨0, .zero, (firm_filler n).zero, .zero, fun _ => Or.inr
      ⟨Finset.notMem_empty _, by rw [h.zero]; rfl⟩⟩
  | @insert i t _ ih =>
    obtain ⟨x, hx, fx, px, ex⟩ := ih
    obtain ⟨k, m, hm, hi⟩ := cover hk i
    have hg := hf.sub (h.ok hx)
    have pm : Price q (miss x) := by
      intro j
      rcases ex j with e | ⟨_, e⟩
      · rw [e]; exact pf j
      · rw [e]; exact .zero
    obtain ⟨y, hy, py, ey⟩ := patch k m hm _ (m.pullM_ok n hg)
      (fun j α β p => pf.sub pm (m.leg j) α β (file p))
    have ok := hm.push_ok n hU hy
    refine ⟨_, hx.add ok, (firm_filler n).add fx (hm.push_filler n y),
      px.add (m.push_price n py), fun j => ?_⟩
    rw [h.add hx ok, Pi.add_apply]
    by_cases hj : j ∈ Set.range m.leg
    · left
      rw [pull_eq (h.ok ok) hg ey hj, Pi.sub_apply, add_sub_cancel]
    · rw [h.off hm ok hj, add_zero]
      exact (ex j).imp_right fun ⟨ht, e⟩ =>
        ⟨fun h => by rcases Finset.mem_insert.mp h with rfl | h <;> contradiction, e⟩

end Clings
end Elastic.WageMac

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
