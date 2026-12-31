module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Operands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Terrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Staged solves: the board for vertical validation

We're using the packet insertion system of `Score`, trying to
establish a full qualitative legality certificate using:

* a terminal grammar of our choice (calls using a sharper grammar can
  give us further information about exactly the same expansions);
* licensed terrain;
* parameters governing behavior at the hard packet's wave/batch
  grades;
* riders (insertion commitments for the guest and tone packets,
  if present).

At this level we set the board. Each color gets a ticket count and a
palette of moves **for all insertion arguments at once**. Wing colors
in a leaf both count that leaf's wave stamps. The guest colors count
the individual guest payments.

A board also handles many scenarios, possibly with spectator
variables. We'll want **one grammar stack** for arbitrary input
programs and beds, meeting the same qualitative conditions. We'll
do no quantitative billing of those programs until *after* validating
the stack, so we can freely reprice. This separation holds even if
we switch to a different qualitative certificate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open ZoomCalc DSL Pen Counter

variable [Request] [Design] [Forecast]
variable {p : Plan} {σ β ρ : Type}

/-! ### Counting from stamps -/

set_option exponentiation.threshold 4096 in
/-- Bound on the number of colors. -/
theorem Plan.Good.colors {meter : Counter.Meter} (h : p.Good meter) :
    Nat.card p.tune.Color ≤ c 51 := by
  have hc : 131 ≤ c 50 := le_trans
    (le_trans (by decide) (Slot.base_step _).le) (c_start (by decide))
  calc
    _ ≤ 131 * c 50 := by
      have hL := p.card_leaf
      unfold Plan.n at hL
      have hC := h.cameo
      rw [Nat.card_eq_fintype_card]
      exact p.card_color.trans (by omega)
    _ ≤ c 50 ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hc
    _ ≤ Slot.step (c 50) := le_trans (Nat.pow_le_pow_right (by omega) (le_trans (by omega : 2 ≤ c 50)
      (Nat.le_add_right ..))) (Slot.pow_step _).le
    _ ≤ c 51 := c_step (by decide) (by decide) (by decide)

theorem Plan.Good.mass {meter : Counter.Meter} (h : p.Good meter)
    {N : ℕ} (t : Ticket p.tune.Color N) :
    t.mass ≤ c 51 * (2 * N) :=
  t.mass_le.trans (Nat.mul_le_mul_right _ h.colors)

namespace Stamps

variable {menus : p.Leaf → Menu} (s : Stamps p menus σ)

/-- Movement count for both wings. -/
def waves (n : MI σ) (i : p.Leaf) : ℕ :=
  ∑ c, if c.Wave then n (s.pen i c) else 0

def count (n : MI σ) : p.tune.Color → ℕ :=
  p.colorCases (fun _ => ℕ)
    (fun i _ => s.waves n i) (fun j => n (s.guest j))

@[simp] theorem count_pen (n : MI σ) (i : p.Leaf) (b : Bool) :
    s.count n (i.seat.wing b) = s.waves n i := by
  rw [count, Plan.colorCases_pen]

@[simp] theorem count_guest (n : MI σ) (j : Fin p.cameo.colors) :
    s.count n (p.guestColor j) = n (s.guest j) := by
  rw [count, Plan.colorCases_guest]

theorem waves_add (m n : MI σ) (i : p.Leaf) :
    s.waves (m + n) i = s.waves m i + s.waves n i := by
  unfold waves
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split
  · rfl
  · rfl

theorem count_add (m n : MI σ) :
    s.count (m + n) = s.count m + s.count n := by
  funext c
  rw [Pi.add_apply]
  cases c using p.colorCases with
  | pen => rw [count_pen, count_pen, count_pen, waves_add]
  | guest => rw [count_guest, count_guest, count_guest]; rfl

theorem count_zero : s.count 0 = 0 :=
  add_left_cancel (by rw [← s.count_add, zero_add, add_zero] : s.count 0 + s.count 0 = _)

theorem le_waves {n : MI σ} {i : p.Leaf} (c) (h : c.Wave) :
    n (s.pen i c) ≤ s.waves n i := by
  have hz := Finset.single_le_sum (f := fun c => if c.Wave then n (s.pen i c) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  rwa [ite_eq_left h] at hz

theorem waves_zero {n : MI σ} {i : p.Leaf} (h : ∀ c, c.Wave → n (s.pen i c) = 0) :
    s.waves n i = 0 :=
  Finset.sum_eq_zero fun c _ => by split; exacts [h c ‹_›, rfl]

theorem waves_basis {a : σ} {i : p.Leaf} (h : ∀ c, c.Wave → s.pen i c ≠ a) :
    s.waves (MI.basis a) i = 0 :=
  s.waves_zero fun c hc => MI.basis_ne (h c hc)

variable {s}

theorem Good.waves_self (g : s.Good) (i : p.Leaf) (c) :
    s.waves (MI.basis (s.pen i c)) i = if c.Wave then 1 else 0 := by
  rw [waves, Finset.sum_eq_single_of_mem c (Finset.mem_univ _), MI.basis_self]
  exact fun d _ h => by rw [MI.basis_ne ((g.pen i).ne h), ite_self]

theorem Good.waves_pen (g : s.Good) {i j : p.Leaf} (h : i ≠ j) (c) :
    s.waves (MI.basis (s.pen j c)) i = 0 :=
  s.waves_basis fun _ _ e => h (g.sep e)

theorem Good.waves_guest (g : s.Good) (i : p.Leaf) (n) :
    s.waves (MI.basis (s.guest n)) i = 0 :=
  s.waves_basis fun _ _ => g.ne i _ n

variable [Finite σ]

theorem Good.waves_le (g : s.Good) (n : MI σ) (i : p.Leaf) :
    s.waves n i ≤ n.size := by
  classical
  calc
    _ ≤ ∑ c, n (s.pen i c) :=
      Finset.sum_le_sum fun _ _ => by split; exacts [le_rfl, Nat.zero_le _]
    _ = ∑ a ∈ Finset.univ.image (s.pen i), n a :=
      (Finset.sum_image (g.pen i).injOn).symm
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => MI.mem_letters _) fun _ _ _ => Nat.zero_le _

theorem Good.count_le (g : s.Good) (n : MI σ) (c : p.tune.Color) :
    s.count n c ≤ n.size := by
  cases c using p.colorCases with
  | pen => rw [count_pen]; exact g.waves_le ..
  | guest => rw [count_guest]; exact MI.le_size ..

end Stamps

/-! ### Agency -/

variable [Zoom]

structure Agency (p : Plan) (σ β ρ : Type) where
  meter : Counter.Meter
  stamps : Stamps p (p.menus meter.m) σ
  D : Set (MI σ)
  Λ : KC
  terrain : Terrain p β ρ
  /-- Ground coefficients for installing geometries. -/
  air : Ground β ρ → Prop
  /-- Background angular width. -/
  wA : ℝ
  Ω : Score.Cases β ρ → Avg.Port
  ether : Lucid.Ether β ρ
  /-- Free the movement guards on all leaves. -/
  relax : Bool
  /-- Can mark certain grades that cannot be paired, even costed twice. -/
  frugal : p.Leaf → Set (MI σ)
  /-- Request the special sparse, no-pay regime on certain leaves. -/
  noPay : p.Leaf → Prop

namespace Agency

variable (a : Agency p σ β ρ)

abbrev m := a.meter.m
abbrev cap := a.m.y.depth
abbrev t := a.meter.t
abbrev u := a.meter.u

abbrev palette := (a.terrain.relax a.relax).palette a.t

def hall : Score.Hall σ β ρ where
  D := a.D
  Λ _ := a.Λ
  w := a.meter.w
  ow := a.meter.ow
  gain := a.meter.gain
  Ω := a.Ω
  ether := a.ether

def board : Score.Board p.tune σ β ρ where
  toHall := a.hall
  cap := a.cap
  count := a.stamps.count
  edges c := (a.palette c).edges

/-- Basic checks; not yet for eligibility in inserting pens. -/
structure Basic [Finite σ] : Prop where
  meter : p.Good a.meter
  stamps : a.stamps.Good
  down : MI.Down a.D
  depth : ∀ n ∈ a.D, n.size ≤ a.cap
  lambda : Price 0 a.Λ
  one : a.air 1
  firm : a.terrain.Firm a.m a.t a.air

theorem Basic.counts [Finite σ] {a : Agency p σ β ρ} (h : a.Basic) :
    Counts a.D a.cap a.stamps.count where
  add _ := a.stamps.count_add ..
  bound hn _ := (h.stamps.count_le ..).trans (h.depth _ hn)

/-- Room promised to insert a pen. -/
def penRoom (i : p.Leaf) : Score.Room β ρ where
  entry := (i.key a.m).w 0
  fee := (i.key a.m).w 999000
  area b := let s := (a.terrain.soil i).stave b
            {x | (∃ e, Stave.Bright ((s.wing e).chart.pad x)) ∨ Stave.Bright (s.sail.flag x)}

/-! ### Terminal (ground) grammar -/

abbrev Root := Ticket p.tune.Color a.cap → GroundGrammar σ β ρ

/-- Put the ground grammar at the last page. -/
abbrev last (G : a.Root) : a.board.Page :=
  fun t => (G t).raise

abbrev Stays (G : a.Root) (r : Score.Room β ρ) : Prop :=
  Score.Reach a.D r.entry r.area (a.last G ⊤)

structure Terminal (G : a.Root) : Prop where
  ground : GroundTheory a.D a.palette G
  width {n f} : n ∈ a.D → G ⊤ n f → ∀ b, UniformZ a.hall.w (f b)
  pen (i) : a.Stays G (a.penRoom i)

/-- Requirements common to all pen insertions on the book of
commitments just before the tone packet (if any). -/
structure Booked (book : Score.Gr p.tune σ β ρ) : Prop where
  air : ∀ f, a.air f → book 0 f.inert
  wave (i c) : c.Wave → MI.basis (a.stamps.pen i c) ∈ a.D →
    book (MI.basis (a.stamps.pen i c)) 1

/-! ### Riders

The guest rider, if any, is for a single-note packet and fixes
the whole recipe including seeds. The tone rider is for a slow
suffix packet; its seeds are programs and thus needn't be fixed.

`bonus`: additional guarantees on inserting the packet (beyond
the chain certificate of `Score`).
-/

abbrev Bonus := a.board.Page → a.board.Page → Prop

structure Guest (h : p.visits) where
  single : Score.Cases β ρ → Single p.cameo.keys p.cameo.colors
  room : Score.Room β ρ
  part : Score.Part σ β ρ (p.guestSeat h).packet
  bonus : a.Bonus

structure Tone (h : p.rings) where
  room : Score.Room β ρ
  part : Score.Part σ β ρ (p.toneSeat h).packet
  bonus : a.Bonus

variable {a}

namespace Guest
variable {h : p.visits} (g : a.Guest h)

abbrev line : Score.Line σ β ρ (p.guestNote h) := g.part (0 : Fin 1)

abbrev thread (b) := (g.single b).thread p h a.stamps.guest

/-- Ready to ride. Post grammar (on the side towards the terminal)
is arbitrary subject to the book. Doesn't mention the tone rider. -/
structure Ready (book : Score.Gr p.tune σ β ρ) : Prop where
  engine : a.board.Engine g.part g.room book g.bonus
  pipe (b θ) : (g.line.pilot b θ).toPipe = (g.single b).pipe
  takes : g.line.takes g.thread
  bound : ∃ r, ∀ b j, Price r ((g.single b).seed j)
  fee : g.room.fee ≤ a.meter.w
  ahead (i : p.Leaf) : i.stand = .ahead →
    g.room.Clear (a.penRoom i).entry (a.penRoom i).area
  now (i : p.Leaf) : i.stand = .now →
    (a.penRoom i).Clear g.room.entry g.room.area

end Guest

namespace Tone
variable {h : p.rings} (t : a.Tone h)

/-- Ready to ride from a given terminal grammar. -/
structure Ready (G : a.Root) (book : Score.Gr p.tune σ β ρ) : Prop where
  inserts : a.board.Inserts t.part t.room (fun J => J = a.last G)
    (fun P J => a.board.Holds book P ∧ t.bonus P J)
  fee : t.room.fee ≤ a.meter.w
  pen (i : p.Leaf) : t.room.Clear (a.penRoom i).entry (a.penRoom i).area

end Tone

end Agency

/-! ### User -/

structure User (a : Agency p σ β ρ) where
  root : a.Root
  book : Score.Gr p.tune σ β ρ
  guest : (h : p.visits) → a.Guest h
  tone : (h : p.rings) → a.Tone h

/-- The immutable tape in a given scenario. -/
def User.tape {a : Agency p σ β ρ} (u : User a) (b : Score.Cases β ρ) : Tape p where
  Λ := a.Λ
  stage := a.terrain.stage b
  guest h := (u.guest h).single b
  tone h j θ := ((u.tone h).part j |>.pilot b θ).toPipe

/-- User-provided checks besides licensing the agency itself. -/
structure User.Booking {a : Agency p σ β ρ} (u : User a) : Prop where
  terminal : a.Terminal u.root
  booked : a.Booked u.book
  holds : ¬p.rings → a.board.Holds u.book (a.last u.root)
  guest (h) : (u.guest h).Ready u.book
  tone (h) : (u.tone h).Ready u.root u.book
  guest_stays (h) : a.Stays u.root (u.guest h).room
  tone_stays (h) : a.Stays u.root (u.tone h).room
  pair (v r) : (u.tone r).room.Clear (u.guest v).room.entry (u.guest v).room.area

/-! ### Ground reader and bed eligibility

The checks on the leading field here are exactly those of
`Score.Hall.Head` at the last page (with counting). The through
checks are the grammar and boundedness clauses of allowedness.
-/

namespace Agency

variable (a : Agency p σ β ρ)

abbrev ticket (n : MI σ) := Ticket.fresh a.cap (a.stamps.count n)

theorem ticket_zero : a.ticket 0 = 0 := by
  funext i
  apply Fin.ext
  rw [ticket, Ticket.val_fresh, Stamps.count_zero, Pi.zero_apply, Nat.min_zero, Nat.mul_zero]
  rfl

abbrev read (G : a.Root) : GroundGrammar σ β ρ :=
  fun n => G (a.ticket n) n

theorem read_last (G : a.Root) : a.board.read (a.last G) = (a.read G).raise :=
  rfl

structure Header (G : a.Root) (g : Score.Cases β ρ → MF) : Prop where
  ok (i j) : a.read G 0 (fun b z => g (b, z.1) z.2 i j)
  det : a.read G 0 (fun b z => (g (b, z.1) z.2).det⁻¹)
  vol : a.read G 0 (fun b z => Raw.vol (g (b, z.1)) z.2)
  vac (b x) : Logic.Background a.meter.w (g b x)
  opt (b x) : x ∈ a.hall.view b → Logic.Background (a.meter.ow / 100) (g b x)

structure Through (G : a.Root) (g : Score.Cases β ρ → Series σ MF) : Prop where
  header : a.Header G (fun b => g b 0)
  ok {n} : n ∈ a.D → ∀ i j, a.read G n (fun b z => g (b, z.1) n z.2 i j)
  bound {n} : n ∈ a.D → ∃ r, ∀ b, Price r (g b n)

variable {a} {G : a.Root}

theorem Header.head {g} (h : a.Header G g) :
    a.hall.Head (a.board.read (a.last G)) g where
  ok i j := ⟨_, h.ok i j, rfl⟩
  det := ⟨_, h.det, rfl⟩
  vol := ⟨_, h.vol, rfl⟩
  vac := h.vac
  opt := h.opt

theorem Through.bed {g} (h : a.Through G g) {n} (hn : n ∈ a.D) :
    Logic.OK (a.board.read (a.last G)).sliced n (fun b => inert (g b n)) :=
  fun i j => ⟨_, h.ok hn i j, rfl⟩

theorem Header.single {g} (h : a.Header G g)
    (hG : GroundTheory a.D a.palette G) :
    a.Through G (fun b => Series.single 0 (g b)) where
  header := by simpa only [Series.single_same] using h
  ok {n} hn i j := by
    by_cases hn' : n = 0
    · subst n
      simpa only [Series.single_same] using h.ok i j
    simp only [Series.single_ne hn']
    exact ((hG.alg _).stable hn).zero
  bound {n} _ := by
    by_cases hn : n = 0
    · subst n
      refine ⟨-a.meter.w, fun b => ?_⟩
      simp only [Series.single_same]
      exact fun x => (h.vac b x).price
    exact ⟨0, fun _ => by rw [Series.single_ne hn]; exact .zero⟩

end Agency

/-! ### Cup (broad ground grammar)

When in addition we have the aura condition for repeated
moves, an application of the DSL width test gives a ground
grammar with **wide input membership**, even at any ticket,
any grade. We can use it directly, take it as a starting point
for a custom terminal, or intersect with a grammar with good
edge properties but not tracking widths.

`Porch` gives just the output width upper bound through the
funded grades. This is stable under intersection.
-/

namespace Agency
variable (a : Agency p σ β ρ)

abbrev inter (G H : a.Root) : a.Root := fun t n f => G t n f ∧ H t n f

structure Porch (G : a.Root) (w : ℝ) : Prop where
  ground : GroundTheory a.D a.palette G
  width {n f} : n ∈ a.D → G ⊤ n f → ∀ b, UniformZ w (f b)

structure Cup (G : a.Root) (r w : ℝ) : Prop extends a.Porch G w where
  mem (t n) {f} : (∀ b, UniformZ r (f b)) → G t n f

variable {a} {G H : a.Root} {r w : ℝ}

namespace Porch

theorem inter (g : a.Porch G w) (h : GroundTheory a.D a.palette H) :
    a.Porch (a.inter G H) w where
  ground := g.ground.inter h
  width hn hf := g.width hn hf.1

theorem read (g : a.Porch G w) {n f} (hn : n ∈ a.D) (hf : a.read G n f) :
    ∀ b, UniformZ w (f b) :=
  g.width hn (g.ground.mono le_top hn hf)

theorem last (g : a.Porch G w) {n f} (hn : n ∈ a.D) (hf : a.last G ⊤ n f) (b) :
    UniformZ w (f b) := by
  rcases hf with ⟨_, hx, rfl⟩
  exact (g.width hn hx b).pre_snd

theorem reach {w' : ℝ} (g : a.Porch G w) (h : w ≤ w') (U : Score.Area β ρ) :
    Score.Reach a.D w' U (a.last G ⊤) :=
  fun _ hn _ hf _ _ _ _ => ((g.last hn hf _).mono' h).hol _

theorem stays (g : a.Porch G w) {r : Score.Room β ρ} (h : w ≤ r.entry) :
    a.Stays G r :=
  g.reach h _

theorem terminal (g : a.Porch G w) (h : w ≤ a.meter.w)
    (hp : ∀ i, w ≤ (a.penRoom i).entry) :
    a.Terminal G where
  ground := g.ground
  width hn hf b := (g.width hn hf b).mono' h
  pen i := g.stays (hp i)

end Porch

theorem Terminal.porch (g : a.Terminal G) : a.Porch G a.meter.w :=
  ⟨g.ground, g.width⟩

theorem Terminal.inter (g : a.Terminal G) (h : GroundTheory a.D a.palette H) :
    a.Terminal (a.inter G H) where
  ground := g.ground.inter h
  width hn hf := g.width hn hf.1
  pen i _ hn _ hf := by
    rcases hf with ⟨_, hx, rfl⟩
    exact g.pen i hn ⟨_, hx.1, rfl⟩

namespace Cup

theorem last_mem (g : a.Cup G r w) (t n) {f : Ground β ρ} (h : ∀ b, UniformZ r (f b)) :
    a.last G t n f.inert :=
  ⟨_, g.mem _ _ h, rfl⟩

theorem booked (g : a.Cup G r w) (h : ∀ f, a.air f → ∀ b, UniformZ r (f b)) :
    a.Booked (a.last G 0) where
  air f hf := g.last_mem _ _ (h f hf)
  wave _ _ _ _ := g.last_mem (f := 1) _ _ (fun _ => .const 1)

end Cup
end Agency

/-- Allowance for motion losses at the top ticket. -/
abbrev sip (y : Year) : ℝ := y.x / y.menu.v 244.81

class CupTheory : Prop where
  cup [Request] [Design] [Forecast] [Zoom] {p : Plan} {σ β ρ : Type}
    [Finite σ] [Finite ρ] {a : Agency p σ β ρ} (assembles : a.Basic)
    (aura : a.terrain.Aura a.t) {r w : ℝ} (lo : 16 * a.t.charge ≤ r)
    (hi : r + sip a.m.y ≤ w) :
    ∃ G, a.Cup G r w

namespace Agency.Basic
export CupTheory (cup)
end Agency.Basic

/-! ### Width check for headers

At conditioning price zero, width of the leading field suffices for
all the width checks entering the header.
-/

end

open ZoomCalc

variable [Zoom]

theorem background_mono {v w : ℝ} {m : KM} (h : Logic.Background v m) (hle : v ≤ w) :
    Logic.Background w m where
  symmetric := h.symmetric
  price := h.price.mono (neg_le_neg hle)
  negative := h.negative
  lower := h.lower.mono hle

theorem background_det {m : KM} (h : Logic.Background 0 m) : ExactPrice 0 m.det := by
  refine ⟨?_, fun a => h.lower a.re⟩
  rw [Matrix.det_apply']
  refine Price.sum fun π _ => ?_
  have e := Price.prod (s := Finset.univ) (fun i _ => h.price.entry (π i) i)
  simpa only [neg_zero, Finset.sum_const_zero, zero_add] using (Price.intCast _).mul e

structure ClearBed {β ρ : Type} (g : Score.Cases β ρ → MF) (r : ℝ) : Prop where
  wide (b) : UniformZ r (fun z : (ρ → K) × K4 => g (b, z.1) z.2)
  good (b x) : Logic.Background 0 (g b x)

namespace ClearBed

variable {β ρ : Type} {g : Score.Cases β ρ → MF} {r : ℝ}

theorem det [ArcTheory] (h : ClearBed g r) (b) :
    UniformZ r (fun z : (ρ → K) × K4 => (g (b, z.1) z.2).det⁻¹) :=
  (h.wide b).det.inv fun _ => background_det (h.good ..)

variable [Finite ρ] [ArcTheory] [ElemTheory]

theorem vol (h : ClearBed g r) (b) :
    UniformZ r (fun z : (ρ → K) × K4 => Raw.vol (g (b, z.1)) z.2) := by
  have hz (x : (ρ → K) × K4) : 0 < (-(g (b, x.1) x.2).det).re :=
    by rw [KC.neg_re, neg_pos]; exact (h.good ..).negative
  have wd := (h.wide b).det.neg'
  refine ⟨wd.lifts.csqrt (fun _ _ => hz _), fun x =>
    (hol_csqrt (background_det (h.good (b, x.1) x.2)).neg.low).comp (wd.hol x) fun z he =>
      ⟨?_, hz z⟩⟩
  exact wd.mapsTo_disc (fun _ => (background_det (h.good ..)).neg.price) x he

variable [Request] [Design] [Forecast] {p : Plan} {σ : Type} {a : Agency p σ β ρ}

theorem header {w : ℝ} {G : a.Root} (h : ClearBed g r) (cup : a.Cup G r w)
    (hw : 0 ≤ a.meter.w) (how : 0 ≤ a.meter.ow) : a.Header G g where
  ok i j := cup.mem _ _ fun b => (h.wide b).entry i j
  det := cup.mem _ _ h.det
  vol := cup.mem _ _ h.vol
  vac b x := background_mono (h.good b x) hw
  opt b x _ := background_mono (h.good b x) (by positivity)

end ClearBed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
