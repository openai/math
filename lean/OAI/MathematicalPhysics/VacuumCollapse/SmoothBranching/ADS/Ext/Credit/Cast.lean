module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BCreditBoard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Pilot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Porter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.GuestSeedMatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KBrokerCore

/-!
# The correction planner: acting out a score

Give the actual play and the two outputs: the standing response `Venue.earn`
and the itemized responses `Venue.item`. Neither depends on a lease or on
eligibility proofs.

This file also defines the remaining activation qualifications
(`Visitor.Ready`, `Venue.Campaign`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pen

variable [Request] [Design] [Forecast] [Zoom]

structure Visitor (p : Parcel) where
  single : K → Crown.Single p.guest.keys p.guest.colors
  pilot : K → Score.Pilot (Fin p.guest.keys)

abbrev Venue.page (e : Venue) : Tuning.Page := ⟨e.y,e.j⟩

abbrev Venue.pilot (e : Venue) (v : K) : Score.Pilot Tuning.Key :=
  Tuning.pilot e.page (e.tone v)

/-- Complexification. -/
abbrev Film.cx (g : Film) (v : K) : MF :=
  fun x => (g v x).map fun t => (t : KC)

/-- Formal bed. -/
def Parcel.series (p : Parcel) (s : OrderSheet p.y) (v : K) : Series (Stamp p) MF :=
  Series.single 0 (s.root.cx v) +
    ∑ i, Series.single (MI.basis (.soft i)) ((s.soft i).cx v)

/-- Pen ink at a cell. -/
abbrev Board.panel {p : Parcel} (b : Board p) (s : OrderSheet p.y)
    (i : b.plan.Leaf) : Panel :=
  match i.stand with
  | .ahead => 0
  | .now => s.ink i.cell

def Board.play {p : Parcel} (b : Board p) (s : OrderSheet p.y) (v : K) :
    Crown.Play b.plan (Stamp p) where
  bed := p.series s v
  pen i θ := b.panel s i v (θ b.note)
  tone _ _ := 0

structure Cast (e : Venue) (b : Board e.toParcel) where
  guest : b.plan.visits → Visitor e.toParcel

def Venue.playCast (e : Venue) (g : Visitor e.toParcel) : Cast e e.standing :=
  ⟨fun _ => g⟩

def Venue.trialCast (e : Venue) (c : Year.Cell) : Cast e (e.trial c) :=
  ⟨fun h => by cases h⟩

namespace Cast

variable {e : Venue} {b : Board e.toParcel}

def single : Cast e b → K → Crown.Visitor b.plan :=
  match b with
  | .short _ => fun _ _ h => by cases h
  | .long .. => fun f v h => (f.guest h).single v

variable (f : Cast e b)

def tape (v : K) : Crown.Tape b.plan where
  Λ := e.Λ
  stage := b.terrain.stage (Parcel.point v)
  guest := f.single v
  tone _ _ _ := (e.pilot v).toPipe

variable [Press] [Chief]

def score (v : K) : Score b.plan.tune :=
  (f.tape v).score (b.plan.years b.mileage)

/-- Formal solver input, at any snapshot. -/
def ink (s : OrderSheet e.y) (v : K) : Score.Ink b.plan.tune (Stamp e.toParcel) :=
  (f.tape v).ink (b.plan.years b.mileage) b.stamps 0 (b.play s v)

/-- Through coefficient of the reply. -/
def coeff (s : OrderSheet e.y) (n : e.Index) : Head :=
  (fun v x => (f.score v).e (f.ink s v) Set.univ n (0, x),
   fun v z => (f.score v).ham (f.ink s v) Set.univ n (0, z))

/-- Evaluated reply. -/
def reply (s : OrderSheet e.y) : Head :=
  ∑ n ∈ MI.cap e.y.depth, f.coeff s n

theorem reply_fst (s : OrderSheet e.y) (v x) :
    (f.reply s).1 v x =
      ((f.score v).e (f.ink s v) Set.univ).eval e.y.depth (0, x) := by
  simp only [reply, Prod.fst_sum, Finset.sum_apply, coeff, Series.eval]

theorem reply_snd (s : OrderSheet e.y) (v z) :
    (f.reply s).2 v z =
      ((f.score v).ham (f.ink s v) Set.univ).eval e.y.depth (0, z) := by
  simp only [reply, Prod.snd_sum, Finset.sum_apply, coeff, Series.eval]

end Cast

namespace Parcel
variable (p : Parcel)

abbrev degree (c : Year.Cell) (a : Addr p.y) (neg : Bool) : p.Index :=
  billHead (Stamp.now c) a.batch neg

/-- Select the coefficients for an address. For a neutral item the ±
markers contribute separately; for a charged one they contribute together.
-/
def select {M : Type} [Add M] (c : Year.Cell) (a : Addr p.y)
    (f : p.Index → M) : M :=
  let u := p.degree c a false
  let v := p.degree c a true
  if a.task = .heat then f (u + v)
  else f u + f v

/-- Sheet for trying one item, to be used on a board with just one pen.
(The other cells are then ignored.) -/
def test (g : Film) (a : Addr p.y) (f : Item p.y) : OrderSheet p.y where
  root := g
  soft := 0
  ink _ := Item.ink a f

end Parcel

namespace Venue

variable (e : Venue)

/-- Sheet for the itemized reply. -/
abbrev sample (a : Addr e.y) (f : Item e.y) : OrderSheet e.y :=
  e.test e.nom a f

/-- Bed linear response on the nominal backdrop. -/
def linear (h : Film) : Head :=
  (fun v => Raw.L e.Λ (e.nom.cx v) (h.cx v),
   fun v => Score.DQ (e.nom.cx v) (h.cx v))

variable [Press] [Chief]

/-- Actual reply for the full standing era. -/
def earn (g : Visitor e.toParcel) (s : OrderSheet e.y) : Head :=
  (e.playCast g).reply s

/-- Isolated nominal response at an address. -/
def item (c : Year.Cell) (a : Addr e.y) (f : Item e.y) : Head :=
  e.select c a ((e.trialCast c).coeff (e.sample a f))

def wingHead (i : Fin e.y.steps) (k : Bool) (w : e.Wings)
    (f : WingKit e.y k) : Head :=
  ∑ t : TaskOf k, e.item w.1 ⟨i,w.2,t⟩ (f t)

end Venue

def Bid.reward [Press] [Chief] {e : Venue} {k : Bool}
    (b : Bid e k) (i : Fin e.y.steps) : Head :=
  (∑ w, e.wingHead i k w (b.kit w)) + e.linear b.soft

namespace Film
omit [Request] [Design] [Forecast]

abbrev lift : Rotate.RM →ₗ[K] KM :=
  (Algebra.linearMap K KC).mapMatrix

theorem lift_apply (g : Film) (v x) : lift (g v x) = g.cx v x := rfl

theorem cx_zero (v) : (0 : Film).cx v = 0 :=
  funext fun _ => lift.map_zero

theorem cx_add (g h : Film) (v) : cx (g + h) v = g.cx v + h.cx v :=
  funext fun _ => lift.map_add _ _

theorem uniform_cx [RawTheory] {w} {g : Film} (h : UniformZ w (Function.uncurry g)) (v) :
    UniformZ w (g.cx v) :=
  (h.linear lift).freeze v

end Film

namespace Venue

variable [RawTheory] (e : Venue)

theorem linear_zero : e.linear 0 = 0 := by
  apply Prod.ext
  · funext v
    simp only [linear, Film.cx_zero, Raw.L_zero]
    rfl
  · funext v z
    simp [linear, Film.cx_zero, Score.DQ, Score.form]

theorem linear_add {s t} {f g : Film}
    (hf : UniformZ s (Function.uncurry f)) (hg : UniformZ t (Function.uncurry g)) :
    e.linear (f+g) = e.linear f + e.linear g := by
  apply Prod.ext
  · funext v
    simp only [linear, Film.cx_add]
    exact (Film.uniform_cx hf v).L_add (Film.uniform_cx hg v) _ _
  · funext v z
    simp only [Prod.snd_add, linear, Film.cx_add, Pi.add_apply, Score.DQ, Score.form,
      mul_add, add_mul, Matrix.add_apply, Finset.sum_add_distrib]

theorem linear_sum {ι : Type} {s : Finset ι} {f : ι → Film} {r q}
    (h : ∀ i ∈ s, Soft e.group r q (f i)) :
    e.linear (∑ i ∈ s, f i) = ∑ i ∈ s, e.linear (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using e.linear_zero
  | @insert i s hi ih =>
    have hf := h i (Finset.mem_insert_self _ _)
    have hg (j) (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      e.linear_add hf.uniform (Soft.sum hg).uniform, ih hg]

end Venue

omit [Request] [Design] [Forecast] in
theorem Film.cx_sum {ι : Type} (t : Finset ι) (f : ι → Film) (v) :
    cx (∑ i ∈ t, f i) v = ∑ i ∈ t, cx (f i) v := by
  funext x
  simp only [← lift_apply, Finset.sum_apply, map_sum]

namespace Parcel

variable (p : Parcel) (s : OrderSheet p.y) (v : K)

theorem series_zero :
    p.series s v 0 = s.root.cx v := by
  simp only [series, Series.add_apply, Series.sum_apply, Series.single_apply,
    Ne.symm (MI.basis_ne_zero _), ↓reduceIte, Finset.sum_const_zero, add_zero]

theorem series_soft (i) :
    p.series s v (MI.basis (.soft i)) = (s.soft i).cx v := by
  simp [series, Series.sum_apply, Series.single_apply]

theorem series_off {n} (h : n ≠ 0) (hg : ∀ i, n ≠ MI.basis (.soft i)) :
    p.series s v n = 0 := by
  simp [series, Series.sum_apply, Series.single_apply, h, hg]

theorem eval_series : (p.series s v).eval p.y.depth = s.bed.cx v := by
  have hd : 1 ≤ p.y.depth := p.y.menu.pos (by decide +kernel)
  simp [series, Series.eval_sum, Series.eval_single, hd, OrderSheet.bed, Film.cx_add, Film.cx_sum]

theorem series_test (g a f) :
    p.series (p.test g a f) v = Series.single 0 (g.cx v) := by
  simp [series, test, Film.cx_zero]

end Parcel

/-! ## Visitor qualifications -/

variable {p : Parcel}

abbrev Board.agency (b : Board p) (j : Year.Rank) (l : Lease)
    (A : Lucid.Ether ℕ Unit) : Crown.Agency b.plan (Stamp p) ℕ Unit where
  meter := b.meter l
  stamps := b.stamps
  D := {n | n.size ≤ p.y.depth}
  Λ := p.Λ
  terrain := b.terrain
  air := p.air
  wA := p.y.aim j 130000
  Ω _ := zone
  ether := A
  relax := true
  frugal _ := ∅
  noPay _ := False

namespace Board

/-- Inputs for hiring a visitor (on long mileage only). The
vapor clause lets angular factors for the visitor come for free
as long as they have a good width and are fixed across the ℕ parameter.
The pages of the book already take inert wide fields at degree 0
since `Parcel.air` is used. -/
structure Admit (b : Board p) (j : Year.Rank) (l : Lease)
    (A : Lucid.Ether ℕ Unit) (book : Score.Gr b.plan.tune (Stamp p) ℕ Unit) :
    Prop where
  horizon : p.Horizon
  ok : b.OK
  lease : l.Good p.y j
  licensed : (b.agency j l A).Licensed
  vapor : ∀ f, UniformZ (1000 * p.toll.charge) f → A (fun _ => f)
  booked : (b.agency j l A).Booked book
  birth (k) : book (MI.basis (b.stamps.guest k)) 1

end Board

namespace Visitor
variable (r : Visitor p)

def CanWork : Prop :=
  ∀ now ahead j l A,
    let b : Board p := .long now ahead
    ∀ book, b.Admit j l A book →
    ∃ rider : (b.agency j l A).Guest (by rfl),
      rider.Ready book ∧
      p.y.x * c 160 ≤ rider.room.entry ∧
      (∀ z, rider.single z = r.single (z.2 ())) ∧
      (∀ z θ, rider.line.pilot z θ = r.pilot (z.2 ())) ∧
      (∀ g, p.Sound l.S g → rider.line.accepts (fun z => g.cx (z.2 ())))

open Rotate

def Pairs (φ : Map) (v v' : K) : Prop :=
  ∃ flip pg, GuestSeedMatch φ Set.univ flip pg (r.single v) (r.single v') ∧
    PilotMatch φ Set.univ zone 1 flip zone zone (r.pilot v) (r.pilot v')

/-- Momentums over a base region. -/
abbrev over (U : Set K4) : Set (K4 × K4) :=
  {z | z.1 ∈ U ∧ ExactPrice 0 z.2}

structure Ready : Prop where
  work : r.CanWork
  wage (v k) : Price (minimum p.y) ((r.single v).seed k)
  jump : ∀ ⦃v v' t z⦄, p.group.Jump v v' t z → r.Pairs ⟨.az t z, false⟩ v v'
  star (v) : r.Pairs ⟨.ident,true⟩ v v
  restrict (v U) :
    (∀ x ∈ U, disc (p.y.x * c 160) x ⊆ U) →
    (∀ x y, x ∈ U → p.move v x y → y ∈ U) →
    PilotMatch .ident U (over U) 1 false zone zone (r.pilot v) (r.pilot v)

end Visitor

/-! ## The standing campaign -/

namespace Venue

structure Campaign (e : Venue) (r : Visitor e.toParcel) (l : Lease)
    (s : OrderSheet e.y) : Prop where
  ok : e.OK
  ready : r.Ready
  lease : l.Good e.y e.j
  sound : e.Sound l.S s.root
  paying : e.Paying l s

variable {e : Venue} {r : Visitor e.toParcel} {l l' : Lease} {s : OrderSheet e.y}

theorem Campaign.base {g coat} (h : e.OK) (hr : r.Ready)
    (hl : l.Good e.y e.j) (hg : e.Sound l.S g) (hc : e.Stocked coat) :
    e.Campaign r l (baseSheet e.y g coat) :=
  ⟨h, hr, hl, hg, stocked_paying hc hl g⟩

theorem Campaign.widen (h : e.Campaign r l s) (hw : l.Widens l') (hl : l'.Good e.y e.j) :
    e.Campaign r l' s :=
  ⟨h.ok, h.ready, hl, h.sound.mono hw.S, h.paying.widen hw⟩

end Venue

omit [Zoom] in
theorem fare_le (y : Year) (j : Year.Rank) (last iso : Bool) :
    y.fare j last iso ≤ y.p j := by
  unfold Year.fare
  split
  · split <;> yearprice []
  · exact le_rfl

omit [Zoom] in
theorem minimum_wage {y : Year} {j d} (h : 52 * y.p j ≤ d) (t : Task) :
    minimum y ≤ wage y j d t := by
  have h₁ : minimum y ≤ y.p j := by yearprice []
  have h₂ : y.x * c 157 ≤ y.p j := by yearprice []
  have h₃ : y.x * c 166 ≤ y.p j := by yearprice []
  have h₄ : 0 ≤ y.p j := by yearprice []
  cases t <;> rw [wage] <;> price [h, h₁, h₂, h₃, h₄, fare_le y j false true]

omit [Zoom] in
theorem minimum_softWage {y : Year} {j d} (h : 52 * y.p j ≤ d) :
    minimum y ≤ softWage y d := by
  have := minimum_wage h .cool
  rw [wage] at this
  have hp : 0 ≤ y.p j := by yearprice []
  unfold softWage
  price [this, hp]

theorem Venue.Campaign.add {e : Venue} {r : Visitor e.toParcel} {l s k i d}
    {b : Bid e k} (h : e.Campaign r l s) (hd : 52 * e.y.p e.j ≤ d) (hb : b.Funded l i d) :
    e.Campaign r l (b.add i s) :=
  ⟨h.ok, h.ready, h.lease, h.sound,
    hb.paying (minimum_softWage hd) (minimum_wage hd) h.paying⟩

/-! ## Identifying the crew -/

/-- Tone assembly for an era. -/
abbrev Venue.film (e : Venue) (b : Board e.toParcel) (l : Lease) :
    Tuning.Film b.plan.tune (Stamp e.toParcel) ℕ Unit (Keys e.y) where
  seat := b.seat
  page := e.page
  scene v := e.tone (v ())
  badge := e.badge
  air z := l.air (z.2 ())
  keys := l.keys e.y
  charge := e.charge

abbrev Board.plays (b : Board p) (s : OrderSheet p.y) :
    Crown.Plays b.plan (Stamp p) ℕ Unit :=
  fun z => b.play s (z.2 ())

namespace Cast

variable {e : Venue} {b : Board e.toParcel}

def pilot (v : K) : Cast e b → b.plan.visits → Score.Pilot (Fin b.plan.cameo.keys) :=
  match b with
  | .short _ => fun _ h => by cases h
  | .long .. => fun f h => (f.guest h).pilot v

variable (f : Cast e b) {l : Lease} {A : Lucid.Ether ℕ Unit}

structure Assigned (u : Crown.User (b.agency e.j l A)) : Prop where
  part (h) : (u.tone h).part = (e.film b l).part
  single (h z) : (u.guest h).single z = f.single (z.2 ()) h
  pilot (h z θ) : (u.guest h).line.pilot z θ = f.pilot (z.2 ()) h

namespace Assigned

variable {f} {u : Crown.User (b.agency e.j l A)}

theorem tape (h : f.Assigned u) (z) : u.tape z = f.tape (z.2 ()) := by
  unfold Crown.User.tape Cast.tape
  have h₁ : (fun v => (u.guest v).single z) = f.single (z.2 ()) :=
    funext (fun v => h.single v z)
  have h₂ : (fun v j θ => ((u.tone v).part j |>.pilot z θ).toPipe)
      = (f.tape (z.2 ())).tone := by
    funext v j θ
    rw [h.part]
    rfl
  rw [h₁,h₂]
  rfl

variable [Press] [Chief]

theorem score (h : f.Assigned u) (z) : u.score z = f.score (z.2 ()) := by
  unfold Crown.User.score Cast.score
  rw [h.tape]

theorem ink (h : f.Assigned u) (s) (z) :
    u.ink 0 (b.plays s) z = f.ink s (z.2 ()) := by
  unfold Crown.User.ink Cast.ink
  rw [h.tape]
  rfl

end Assigned
end Cast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit
