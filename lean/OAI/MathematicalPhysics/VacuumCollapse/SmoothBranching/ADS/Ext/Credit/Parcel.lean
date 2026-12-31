module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Terrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkKit

/-!
# Standing campaign data

We keep an order sheet through one pass (one rank). Beside a fixed
bed it accumulates soft bed contributions and ink on freshly
opened batches of the active wings. A bid is a proposed update at
an internal step of the pass; there are two types ("brush", "paint").
Here we set out

* the setting (`Parcel` and `Venue`),
* sheets and bids,
* the basic wages and freshness conditions.

This does not do any solving.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

open Rotate (RM)
abbrev Film := K → K4 → RM

/-- Geometry data common to a series of passes.
The `guest` and its palette are for a separate voice between ahead
and now pens. -/
structure Parcel where
  y : Year
  z : Year
  Λ : K
  group : Lattice
  map : K4 → K4
  now : Finset Year.Cell
  ahead : Finset Year.Cell
  scene : Crown.Stand → Crown.Scene Unit Unit
  guest : Crown.Cameo
  ruling : Fin guest.colors → K → DSL.Ruling
  area : K → Set K4
  cold : K → Set K4
  move : K → K4 → K4 → Prop

/-- A single pass adds a tone and fixes its scales and badge. -/
structure Venue extends Parcel where
  j : Year.Rank
  scale : Tuning.Scale
  badge : Tuning.Badge (Keys y)

namespace Parcel
variable (p : Parcel)

abbrev toll := Toll.base p.y

abbrev lobby (s : Crown.Stand) (v : K) := (p.scene s).lobby ((), fun _ => v)

abbrev nom : Film := fun v => (p.lobby .now v).base
abbrev leaf := (p.scene .now).leaflet
abbrev stave (c : Year.Cell) (v : K) := (p.lobby .now v).stave c
abbrev glass (c : Year.Cell) (v : K) := (p.lobby .now v).glass c
abbrev mast (c : Year.Cell) (v : K) := ((p.scene .now).aux c).mast ((), fun _ => v)
abbrev gear (c : Year.Cell) := ((p.scene .now).soil c).gear p.toll p.y p.leaf c
abbrev mill [Pen.Press] (c : Year.Cell) := p.leaf.mill p.y.menu c
abbrev drum (c : Year.Cell) := p.leaf.drum p.y.menu c
abbrev snap [Pen.Press] (c : Year.Cell) (v : K) :=
  (p.lobby .now v).snap p.leaf p.y.menu c

abbrev nomAhead : Film := fun v => (p.lobby .ahead v).base
abbrev leafAhead := (p.scene .ahead).leaflet
abbrev staveAhead (c : Year.Cell) (v : K) := (p.lobby .ahead v).stave c
abbrev glassAhead (c : Year.Cell) (v : K) := (p.lobby .ahead v).glass c
abbrev mastAhead (c : Year.Cell) (v : K) := ((p.scene .ahead).aux c).mast ((), fun _ => v)
abbrev gearAhead (c : Year.Cell) := ((p.scene .ahead).soil c).gear p.toll p.z p.leafAhead c
abbrev millAhead [Pen.Press] (c : Year.Cell) := p.leafAhead.mill p.z.menu c
abbrev drumAhead (c : Year.Cell) := p.leafAhead.drum p.z.menu c
abbrev snapAhead [Pen.Press] (c : Year.Cell) (v : K) :=
  (p.lobby .ahead v).snap p.leafAhead p.z.menu c

def through (j : Year.Rank) : Finset Year.Cell :=
  p.now.filter fun c => c.rank ≤ j

def below (j : Year.Rank) : Finset Year.Cell :=
  p.now.filter fun c => c.rank < j

def active (j : Year.Rank) : Finset Year.Cell :=
  p.now.filter fun c => c.rank = j

abbrev Wing (j : Year.Rank) := (p.active j) × Bool

variable {p} {j : Year.Rank} {c : Year.Cell}

theorem mem_through : c ∈ p.through j ↔ c ∈ p.now ∧ c.rank ≤ j :=
  Finset.mem_filter

theorem mem_below : c ∈ p.below j ↔ c ∈ p.now ∧ c.rank < j :=
  Finset.mem_filter

theorem mem_active : c ∈ p.active j ↔ c ∈ p.now ∧ c.rank = j :=
  Finset.mem_filter

theorem below_through : p.below j ⊆ p.through j :=
  fun _ h => mem_through.mpr ⟨(mem_below.mp h).1, (mem_below.mp h).2.le⟩

theorem active_through : p.active j ⊆ p.through j :=
  fun _ h => mem_through.mpr ⟨(mem_active.mp h).1, (mem_active.mp h).2.le⟩

end Parcel

namespace Venue
variable (e : Venue)

abbrev tone (v : K) : Tuning.Scene := ⟨e.scale, e.nom v, e.map⟩
abbrev desk : Desklet e.y := ⟨e.j, e.group, e.tone, e.badge⟩

abbrev Wings := e.Wing e.j
abbrev wing (w : e.Wings) (v : K) := (e.stave w.1 v).wing w.2

end Venue

/-! ### Sheets -/

structure OrderSheet (y : Year) where
  root : Film
  soft : Fin y.steps → Film
  ink : Year.Cell → Panel

variable {y : Year}

/-- Bed including softs (sum of all coefficients). -/
def OrderSheet.bed (s : OrderSheet y) : Film := s.root + ∑ i, s.soft i

abbrev Stock := K → Year.Cell → Pen.Ink K KC

def baseSheet (y : Year) (root : Film) (coat : Stock) :
    OrderSheet y :=
  ⟨root, 0, fun c v _ => coat v c⟩

def Film.Turns (g : Lattice) (f : Film) : Prop :=
  ∀ ⦃v v' t z⦄, g.Jump v v' t z → ∀ x,
  let i := Rotate.Iso.az t z
  f v' (i.pos x) = i.m * f v x * i.m.transpose

/-- License to contribute a particular soft. -/
structure Soft (g : Lattice) (S w : ℝ) (f : Film) : Prop where
  symm (v x) : (f v x).IsSymm
  price (v x) : Price w (f v x)
  uniform : UniformZ S (Function.uncurry f)
  turns : Film.Turns g f

namespace Soft

omit [Request] [Design] [Forecast]
variable {g : Lattice} {S w : ℝ} {f f' : Film}

theorem zero : Soft g S w 0 where
  symm _ _ := Matrix.isSymm_zero
  price _ _ := Price.zero
  uniform := ⟨LiftsOn.const 0, fun _ => Hol.const 0⟩
  turns _ _ _ _ _ _ := by simp

theorem add (h : Soft g S w f) (h' : Soft g S w f') :
    Soft g S w (f + f') where
  symm v x := (h.symm v x).add (h'.symm v x)
  price v x := (h.price v x).add (h'.price v x)
  uniform := ⟨h.uniform.lifts.add h'.uniform.lifts,
    fun x => (h.uniform.hol x).add (h'.uniform.hol x)⟩
  turns _ _ _ _ j x := by simp only [Pi.add_apply, h.turns j, h'.turns j, mul_add, add_mul]

theorem sum {ι : Type} {s : Finset ι} {f : ι → Film} (h : ∀ i ∈ s, Soft g S w (f i)) :
    Soft g S w (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem mono (h : Soft g S w f) {S' w' : ℝ} (hs : S ≤ S') (hw : w' ≤ w) :
    Soft g S' w' f :=
  { h with
    price := fun v x => (h.price v x).mono hw
    uniform := ⟨h.uniform.lifts, fun x => (h.uniform.hol x).mono fun _ hy => High.mono hy hs⟩ }

end Soft

/-- Minimum contents pay common to all stages. -/
abbrev minimum (y : Year) : ℝ := y.f * y.menu.v 222

namespace Venue
variable (e : Venue)

structure Paying (l : Lease) (s : OrderSheet e.y) : Prop where
  soft (i) : Soft e.group l.S (minimum e.y) (s.soft i)
  ink (c) : c ∈ e.through e.j →
    Panel.Eligible e.desk l (e.gear c).tiled c (minimum e.y) (s.ink c)
  mirror (c) : c ∈ e.through e.j → Panel.Mirror e.y e.group (s.ink c)

theorem Paying.widen {e : Venue} {l l'} {s : OrderSheet e.y}
    (h : e.Paying l s) (hl : l.Widens l') : e.Paying l' s :=
  ⟨fun i => (h.soft i).mono hl.S le_rfl, fun c hc => (h.ink c hc).widen hl, h.mirror⟩

/-- Blank on future stamps. At step `n`, brush stamps must still be
blank if `k = true`; paint stamps must still be blank either way.
The ink reservation is whole-batch (both wings, not just the one
associated with the stamp). -/
structure Fresh (s : OrderSheet e.y) (n : ℕ) (k : Bool) : Prop where
  soft (i) : n ≤ i.val → s.soft i = 0
  ink (c) : c ∈ e.active e.j →
    ∀ (a : Addr e.y), (n < a.step.val ∨ n = a.step.val ∧ a.task.brush ≤ k) →
    ∀ lane, laneBatch e.y lane = a.batch →
      channel (s.ink c) lane = 0

def Stays (coat : Stock) (s : OrderSheet e.y) : Prop :=
  ∀ c, c ∉ e.active e.j → s.ink c = fun v _ => coat v c

theorem stays_base (root coat) : e.Stays coat (baseSheet e.y root coat) :=
  fun _ _ => rfl

theorem fresh_base (root coat) (h : ∀ c ∈ e.active e.j, ∀ v, Reserve e.y (coat v c)) :
    e.Fresh (baseSheet e.y root coat) 0 true where
  soft _ _ := rfl
  ink c hc a _ lane hl := by
    have hb : reserved e.y (laneBatch e.y lane) := hl.symm ▸ a.reserved
    funext wing neg v X
    exact h c hc v lane hb wing neg

end Venue

/-! ### Bids -/

abbrev TaskOf (brush : Bool) := {t : Task // t.brush = brush}

namespace TaskOf

abbrev heat : TaskOf true := ⟨.heat, rfl⟩
abbrev aim : TaskOf true := ⟨.aim, rfl⟩
abbrev vac : TaskOf false := ⟨.vac, rfl⟩
abbrev iso : TaskOf false := ⟨.iso, rfl⟩
abbrev cool : TaskOf false := ⟨.cool, rfl⟩

omit [Request] [Design] [Forecast] [Zoom]

theorem brush (t : TaskOf true) : t = heat ∨ t = aim := by
  rcases t with ⟨_ | _ | _ | _ | _, h⟩ <;> first | exact .inl rfl | exact .inr rfl | cases h

theorem paint (t : TaskOf false) : t = vac ∨ t = iso ∨ t = cool := by
  rcases t with ⟨_ | _ | _ | _ | _, h⟩ <;> first
  | exact .inl rfl
  | exact .inr (.inl rfl)
  | exact .inr (.inr rfl)
  | cases h

variable {R : Type} [AddCommMonoid R]

theorem sum_brush (f : TaskOf true → R) : ∑ t, f t = f heat + f aim := by
  rw [show Finset.univ = {heat, aim} from Finset.ext fun t => by simpa using brush t]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]

theorem sum_paint (f : TaskOf false → R) : ∑ t, f t = f vac + f iso + f cool := by
  rw [show Finset.univ = {vac, iso, cool} from Finset.ext fun t => by simpa using paint t]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

end TaskOf

abbrev WingKit (y : Year) (k : Bool) := TaskOf k → Item y

structure Bid (e : Venue) (k : Bool) where
  kit : e.Wings → WingKit e.y k
  soft : Film

namespace Venue

def Issued (e : Venue) (l : Lease) (i : Fin e.y.steps) (d : ℝ) (k : Bool) (w : e.Wings)
    (f : WingKit e.y k) : Prop :=
  ∀ t : TaskOf k,
    Item.Eligible e.desk l (e.gear w.1).tiled w.1 ⟨i, w.2, t⟩ (wage e.y e.j d t) (f t) ∧
    Item.Mirror e.group (f t)

theorem Issued.widen {e : Venue} {l l' i d k w f} (h : e.Issued l i d k w f)
    (hl : l.Widens l') : e.Issued l' i d k w f :=
  fun t => ⟨(h t).1.widen hl, (h t).2⟩

end Venue

namespace Bid

variable {e : Venue} {k : Bool}

structure Funded (b : Bid e k) (l : Lease) (i : Fin e.y.steps) (d : ℝ) : Prop where
  kit (w) : e.Issued l i d k w (b.kit w)
  soft : Soft e.group l.S (softWage e.y d) b.soft
  brush : k = true → b.soft = 0

theorem Funded.widen {b : Bid e k} {l l' i d} (h : b.Funded l i d)
    (hl : l.Widens l') : b.Funded l' i d :=
  ⟨fun w => (h.kit w).widen hl, h.soft.mono hl.S le_rfl, h.brush⟩

end Bid

/-- One new ink batch in one bid. -/
abbrev Part (e : Venue) (k : Bool) := e.Wings × TaskOf k

variable {e : Venue} {k : Bool}

namespace Part

abbrev cell (x : Part e k) : Year.Cell := x.1.1
theorem active (x : Part e k) : x.cell ∈ e.active e.j := x.1.1.2
theorem rank (x : Part e k) : x.cell.rank = e.j := (Parcel.mem_active.mp x.active).2

variable (x : Part e k) (i : Fin e.y.steps)

abbrev addr : Addr e.y := ⟨i, x.1.2, x.2⟩
abbrev batch := (x.addr i).batch

def Covers (c : Year.Cell) (u : Batch e.y) : Prop :=
  c = x.cell ∧ u = x.batch i

variable {x i}

theorem Covers.unique {x' : Part e k} {c u} (h : x.Covers i c u) (h' : x'.Covers i c u) :
    x = x' := by
  have ha := Addr.batch_injective (h.2.symm.trans h'.2)
  exact Prod.ext
    (Prod.ext (Subtype.ext (h.1.symm.trans h'.1)) (congrArg Addr.wing ha))
    (Subtype.ext (congrArg Addr.task ha))

end Part

namespace Bid

open Pen.Print
variable (b : Bid e k) (i : Fin e.y.steps) (s : OrderSheet e.y)

abbrev item (x : Part e k) := b.kit x.1 x.2
abbrev panel (x : Part e k) : Panel := Item.ink (x.addr i) (b.item x)

open Classical in
/-- Add a bid by filling in fresh slots. Outside fresh slots no
change (also at out-of-range lane indices). -/
def add : OrderSheet e.y where
  root := s.root
  soft j := if j = i then b.soft else s.soft j
  ink c v X lane :=
    if h : lane < (staff e.y.menu).lanes then
      if h' : ∃ x : Part e k, x.Covers i c (laneBatch e.y ⟨lane, h⟩) then
        b.panel i h'.choose v X lane
      else s.ink c v X lane
    else s.ink c v X lane

theorem add_root : (b.add i s).root = s.root := rfl

theorem add_soft (j) : (b.add i s).soft j = if j = i then b.soft else s.soft j := rfl

variable {i}

theorem same {c lane}
    (h : ¬∃ x : Part e k, x.Covers i c (laneBatch e.y lane)) :
    channel ((b.add i s).ink c) lane = channel (s.ink c) lane := by
  funext w neg v X
  simp only [channel, add, dite_eq_left lane.isLt]
  rw [dite_eq_right h]

theorem post {x : Part e k} {c lane}
    (h : x.Covers i c (laneBatch e.y lane)) :
    channel ((b.add i s).ink c) lane = channel (b.panel i x) lane := by
  funext w neg v X
  simp only [channel, add, dite_eq_left lane.isLt]
  have h' : ∃ x : Part e k, x.Covers i c (laneBatch e.y lane) := ⟨x,h⟩
  rw [dite_eq_left h', h'.choose_spec.unique h]

variable {s}

theorem stays {coat} (h : e.Stays coat s) : e.Stays coat (b.add i s) := by
  intro c hc
  rw [← h c hc]
  funext v X lane
  simp only [add]
  split
  · split
    · rename_i hn
      rcases hn with ⟨x,rfl,_⟩
      exact (hc x.active).elim
    · rfl
  · rfl

theorem fresh (hf : e.Fresh s i.val k) (hb : k = true → b.soft = 0) :
    e.Fresh (b.add i s) (if k then i.val else i.val+1) (!k) where
  soft j hj := by
    rw [add_soft]
    split
    · apply hb
      subst j
      by_contra hk
      rw [ite_eq_right hk] at hj
      omega
    · apply hf.soft
      split at hj <;> omega
  ink c hc a ha lane hl := by
    have hem : ¬∃ x : Part e k, x.Covers i c (laneBatch e.y lane) := by
      rintro ⟨x,_,hx⟩
      have h := Addr.batch_injective (hl.symm.trans hx)
      have h1 : a.step = i := congrArg Addr.step h
      have h2 : a.task.brush = k := h.symm ▸ x.2.2
      rw [h1, h2] at ha
      cases k <;> simp at ha
      exact (by decide : ¬true ≤ false) ha
    rw [same _ _ hem]
    refine hf.ink c hc a ?_ lane hl
    cases k
    · left
      simp at ha
      omega
    · simpa using (show i.val < a.step.val ∨ i.val = a.step.val by simp at ha; tauto)

variable {b} {l : Lease} {d : ℝ}

theorem Funded.item (h : b.Funded l i d) (x : Part e k) :
    Item.Eligible e.desk l (e.gear x.cell).tiled x.cell (x.addr i)
      (wage e.y e.j d x.2) (b.item x) :=
  (h.kit x.1 x.2).1

theorem Funded.mirror (h : b.Funded l i d) (x : Part e k) :
    Item.Mirror e.group (b.item x) :=
  (h.kit x.1 x.2).2

theorem Funded.paying (h : b.Funded l i d)
    (hs : minimum e.y ≤ softWage e.y d) (hw : ∀ t, minimum e.y ≤ wage e.y e.j d t)
    (hp : e.Paying l s) : e.Paying l (b.add i s) where
  soft j := by
    rw [add_soft]
    split
    · exact h.soft.mono le_rfl hs
    · exact hp.soft j
  ink c hc lane w neg := by
    by_cases h' : ∃ x : Part e k, x.Covers i c (laneBatch e.y lane)
    · obtain ⟨x,hx⟩ := h'
      rw [post _ _ hx, hx.1]
      exact (h.item x).ink.budget (hw _) lane w neg
    · rw [same _ _ h']
      exact hp.ink c hc lane w neg
  mirror c hc lane w := by
    by_cases h' : ∃ x : Part e k, x.Covers i c (laneBatch e.y lane)
    · obtain ⟨x,hx⟩ := h'
      rw [post _ _ hx]
      exact (h.mirror x).ink _ lane w
    · rw [same _ _ h']
      exact hp.mirror c hc lane w

end Bid

/-! ### Heads

We collect a complex effective density and an optical response in a
pair. Here, elementary forms of estimates for these pairs. Always
spectator left as an argument. Only ask prices with order-zero momentum.
-/

abbrev Head := (K → MF) × (K → OH)

namespace Head

structure Worth (w : ℝ) (r : Head) : Prop where
  fst (v x) : Price w (r.1 v x)
  snd (v z) : ExactPrice 0 z.2 → Price w (r.2 v z)

variable {w : ℝ} {r s : Head}

omit [Request] [Design] [Forecast]

theorem Worth.mono (h : Worth w r) {q} (hle : q ≤ w) : Worth q r :=
  ⟨fun v x => (h.fst v x).mono hle, fun v x hz => (h.snd v x hz).mono hle⟩

theorem Worth.zero : Worth w 0 :=
  ⟨fun _ _ => Price.zero, fun _ _ _ => Price.zero⟩

theorem Worth.add (h : Worth w r) (k : Worth w s) : Worth w (r+s) :=
  ⟨fun v x => (h.fst v x).add (k.fst v x),
    fun v x hz => (h.snd v x hz).add (k.snd v x hz)⟩

theorem Worth.sub (h : Worth w r) (k : Worth w s) : Worth w (r-s) :=
  ⟨fun v x => (h.fst v x).sub (k.fst v x),
    fun v x hz => (h.snd v x hz).sub (k.snd v x hz)⟩

theorem Worth.sum {ι : Type} {t : Finset ι} {f : ι → Head} (h : ∀ i ∈ t, Worth w (f i)) :
    Worth w (∑ i ∈ t, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Head

/-! ### Guard and leakage -/

namespace Venue

variable (e : Venue)

/-- `U` is an exterior: it should be stable under the reads, including
ahead reads if selected (ahead leakage then entirely absent as well). -/
structure Guard [Pen.Press] (v : K) (U : Set K4) (ahead : Bool) : Prop where
  wide (x) : x ∈ U → disc (e.y.aim e.j 10) x ⊆ U
  now (c) : c ∈ e.through e.j → (e.snap c v).Stable U
  guest ⦃x x'⦄ : x ∈ U → e.move v x x' → x' ∈ U
  future : ahead = true → ∀ c ∈ e.ahead, (e.snapAhead c v).Stable U

/-- If the sticker lights, the whole (marked part of the) ruling is
outside `U`. This uses the *central* coordinates. Quantifies over all
dials and offsets and needs the condition even for dim positive
samples (as soon as `Bright`). -/
def Dark (w : e.Wings) (v : K) (U : Set K4) (s : Signal) : Prop :=
  let f := e.wing w v
  ∀ X z a, Stave.Bright (f.chart.light a) →
    s v X (z, f.chart.pos a) ≠ 0 →
    ∀ t, 0.12 ≤ f.canvas (a.1,t) → f.chart.pos (a.1,t) ∉ U

/-- Idle-drive condition: zero central-affine derivative at the
illuminated poses, offset and dials frozen. -/
def Drive (w : e.Wings) (v : K) (x : K4) (s : Signal) : Prop :=
  let f := e.wing w v
  ∀ X z a, (e.stave w.1 v).Face w.2 z a → f.hit z a = x →
    0.85 ≤ f.canvas a →
    difZ (fun t => s v X (z, f.chart.pos (a.1,t))) a.2 1 = 0

/-- Dark for the kit. For convenience we require it on all forms
(put zero on unused ones). -/
def Screened (w : e.Wings) (v : K) (U : Set K4) (f : WingKit e.y k) : Prop :=
  ∀ t q neg, e.Dark w v U (f t q neg)

/-- Idle drive for the kit: only solo items needed. -/
def Idles (w : e.Wings) (v : K) (x : K4) (f : WingKit e.y k) : Prop :=
  ∀ t : TaskOf k, t.val.solo = true → ∀ q neg, e.Drive w v x (f t q neg)

theorem idles_brush (w : e.Wings) (v : K) (x : K4) (f : WingKit e.y true) :
    e.Idles w v x f := by
  intro t h
  rcases TaskOf.brush t with rfl | rfl <;> cases h

variable {e}

theorem Screened.mono {w v U} {f : WingKit e.y k} (h : e.Screened w v U f)
    {U' : Set K4} (hu : U' ⊆ U) : e.Screened w v U' f :=
  fun t q neg X z a ha hv y hy hx => h t q neg X z a ha hv y hy (hu hx)

end Venue

namespace Bid

structure Screened (b : Bid e k) (v : K) (U : Set K4) : Prop where
  kit (w) : e.Screened w v U (b.kit w)
  soft (x) : x ∈ U → b.soft v x = 0

def Idles (b : Bid e k) (v : K) (x : K4) : Prop :=
  ∀ w, e.Idles w v x (b.kit w)

theorem Screened.mono {b : Bid e k} {v U} (h : b.Screened v U) {U' : Set K4}
    (hu : U' ⊆ U) : b.Screened v U' :=
  ⟨fun w => (h.kit w).mono hu, fun x hx => h.soft x (hu hx)⟩

end Bid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit
