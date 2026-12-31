module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.HeadRoll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bands
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Staging the annular waves

For ADS `dann`, F.D. We work on the nonarchimedean stage; in particular
the shapes, including edges of ray strips and pulse slots, need not
correspond to internally decidable tests.

The launched waves live with a *pulse clock* θ (period one) in addition
to their hard keys. The pocket variable is p=(T,Z,x,y). Write ξ=θ+χ(p);
looking at coefficients with ξ held in place gives a slot perspective.
Geometry in the Penrose patches uses the lift of ξ near the center of
the slot; the absolute value of this lift matters in the formulas. For
a wave on a single ray,

* we use the leg phase `Atlas.note` there;
* we launch TT data, specified by a profile (`Spark`) on rail labels.

Although using just one slot here, we arrange for the **same solver**
to work in many staged subspaces: necessary for the price ladder, wake
of the transition waves, damping and control maneuvers. We specify

* `Program`: scheduling and digit budgets;
* `Widths`: analytic widths required at the slots;
* `Spark.Fit`: local tests for launches.

In particular—even if later programming needs high frequencies—one
can launch unmarked waves for future filler duties with quite mild
width costs in an appropriate *delayed gauge*. See `echo` and
`Spark.slow`. Schedules based on those milder costs need not persist
forever.

Only pocket and Penrose variables here (plus one passively translated
angle v), not the full WKB geometry. Likewise the tests for launches here
are not the whole license: further tests will e.g. look at the charges
that transport through the hard-key wiring to check the compatibility
with slower activation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc T.Glide
open scoped Classical

namespace Place.Book

variable [Request] [Design] [Forecast] [Zoom] (b : Book)

abbrev blank := b.f * Rung.blank b.page
abbrev band := b.f * Rung.band b.page
abbrev tz := b.f * Rung.tz b.page

abbrev dayX (j : ℝ) := b.f * Rung.dayX b.page j
abbrev dayT (j : ℝ) := b.f * Rung.dayT b.page j

/-- Pocket frequency per integer axial charge. -/
def cashUnit : K := b.mz * (b.ann.pocketUnit / 3)

def DeckZ (z : K) : Prop := Turn (b.cashUnit * z)

def DeckT (v t : K) : Prop := Round b.yr.time.inherited b.yr.time.slow v
  (t * b.ann.pocketUnit * b.ann.red)

/-- Through the aperture and down to a floor (with halo). -/
structure Shutter (p : KV 4) : Prop where
  ap : b.dial.Ap b.ann 600 (p 3)
  depth : Price (2*b.d) (p 2)
  floor : max (1e-20*b.dial.Ldiam - p 2) 0 ≺ₖ₀ b.dial.Ldiam

end Place.Book

namespace Place.Atlas

variable [Request] [Design] [Forecast] [Zoom] {b : Book} (a : Atlas b)

/-- Pull angle near the center for use in a cell. Away from the cell,
not required even to be liftable. -/
def pull (c : a.Cell) (p : KV 4) : KV 4 :=
  let dz := b.ann.a * (2 * K.pi)
  p + Pi.single 3 (K.floor ((a.y c - p 3)/dz + 1/2) * dz)

def Close (c : a.Cell) (p : KV 4) : Prop := a.pull c p ∈ Glass.window b.d (a.y c)

end Place.Atlas

namespace Engine.Aurora
open Place

/-! ## Schedule -/

set_option genInjectivity true in
/-- Idle schedules exclude the cutting packets. Late schedules can
include Loom packets and children. -/
inductive Stage
  | idle
  | cut
  | late
  deriving DecidableEq

section
variable [Request] [Design] [Forecast] [Zoom] {b : Book}

structure Program (a : Atlas b) where
  stage : Stage
  /-- How many dates allowed for Loom/Pair. -/
  count : ℕ
  book : a.Cell → Job b.page → Prop
  /-- Digit budget level for the E packets. -/
  level : ℝ
  /-- Digit budget level for the raw G labels. -/
  raw : ℝ
  /-- Pad width price. -/
  pad : ℝ
  /-- Slot width price. -/
  pulse : ℝ
  /-- Use a delay phase for hard resonant aliases. -/
  delay : Job b.page → Bool

namespace Program

variable {a : Atlas b} (s : Program a)

structure Sound : Prop where
  count : s.stage ≠ .late → s.count = 0
  level : s.level ∈ Set.Icc 0 1
  raw : s.raw ∈ Set.Icc 0 1
  pad : s.pad ∈ Set.Icc (b.pad/2) (2*b.pad)
  pulse : s.pulse ∈ Set.Icc (b.pulse/2) (2*b.pulse)
  delay {j} : s.delay j → (j.kind = .cut ∨ j.kind = .star) ∧ s.count ≤ j.date.val + 1

/-- Rights to use a node. Allow stars everywhere (a job restriction,
if desired, can use `book`). -/
def Allows (n : Node b.page) : Prop :=
  n.kind = .star ∨
    (s.stage ≠ .idle ∧ n.kind = .cut) ∨
    n.date.val < s.count

/-- A late program uses a tighter rule after this prefix of the annulus,
prescribing that the raw G labels come entirely from debt on local
witnesses. -/
def Open (p : KV 4) : Prop :=
  s.stage ≠ .late ∨ max (a.day p - 0.45) 0 ≺ₖ 1

variable {s}

theorem allows_prev {n} (h : s.Allows n) {r arm} (e : n.prev? = some (r, arm)) :
    s.Allows r.node := by
  have lt : r.node.date < n.date := Node.prior_lt e
  have : n.kind = .pair := by
    cases n using Node.cases
    · cases e
    · rfl
  rcases h with h|⟨_,h⟩|h
  · rw [this] at h; contradiction
  · rw [this] at h; contradiction
  · exact .inr (.inr ((show r.node.date.val < n.date.val from lt).trans h))

theorem allows_root {n} (h : s.Allows n) :
    s.Allows (.root n.job) := by
  induction n using Node.inductionOn with
  | root => exact h
  | kid _ _ _ _ ih => exact ih (allows_prev h (Node.prev_kid ..))

theorem Sound.root_of_delay (hs : s.Sound) {n} (h : s.Allows n) (d : s.delay n.job) :
    n = .root n.job := by
  cases n using Node.cases with
  | root => rfl
  | kid r _ d' later =>
    rcases h with h|⟨_,h⟩|h
    · cases h
    · cases h
    · have : d'.val < r.node.job.date.val + 1 := h.trans_le (hs.delay d).2
      have hlt : r.node.job.date.val < d'.val := Fin.lt_def.mp (r.node.birth.trans_lt later)
      omega

theorem Sound.star_of_idle (hs : s.Sound) (e : s.stage = .idle) {n}
    (h : s.Allows n) : n.kind = .star := by
  rw [Allows, hs.count (e ▸ by decide), e] at h
  simpa using h

end Program
end

/-! ## Digit budgets

Two-budget device. Raw G knot, tick, mask bounds need not hold
term-by-term in E. A paid G label has to meet them; in particular
in cutting transactions this allows players with no raw hard-digit
charge to participate with a bigger E budget and wait for a charged
marker.

Subprice caps (`limit`, `hush`) allow control beyond the price resolution.
Use different powers of the cap at different stages to have slack.
-/

section Knob

variable [Zoom]

/-- Subprice cap at level σ. -/
def knob (x : K) (σ : ℝ) : K := K.exp (x.log * K.real (0.1 + 0.3*σ))

variable {x : K} {σ τ : ℝ}

private def val (x : K) (r : ℝ) := (x.log * K.real r).exp

variable (hx : KHuge x)
include hx

private theorem ok {r : ℝ} (le : r ≤ 1) : ExpOK (x.log * K.real r) :=
  (ExpOK.log x).of_le (mul_le_of_le_one_right
    (by simpa using K.log_le_log zero_lt_one hx.one_lt.le) (by simpa using K.real_strictMono.monotone le))

private theorem huge {r : ℝ} (pos : 0 < r) (le : r ≤ 1) : KHuge (val x r) := by
  intro C
  calc
    K.real C < x.log * K.real r := by
      rw [← div_lt_iff₀ (by simpa using K.real_strictMono pos : (0 : K) < K.real r),
          ← map_div₀, ← K.exp_lt_iff (.real _) hx.pos, K.exp_real]
      exact hx _
    _ < val x r := (lt_add_one _).trans_le (K.add_one_le_exp (ok hx le))

theorem knob_huge (h : σ ∈ Set.Icc 0 1) : KHuge (knob x σ) :=
  huge hx (r := _) (by linarith [h.1]) (by linarith [h.2])

private theorem strict {r t : ℝ} (pos : 0 < r) (lt : r < t) (le : t ≤ 1) :
    val x r ≺ₖ val x t := by
  have hr := huge hx pos (lt.le.trans le)
  have hd : t-r ≤ 1 := by linarith
  have h := huge hx (sub_pos.mpr lt) hd
  have e : val x (t-r) * val x r = val x t := by
    unfold val
    rw [← K.exp_add (ok hx hd) (ok hx (lt.le.trans le)),
      ← mul_add, ← map_add, sub_add_cancel]
  simpa only [e, one_mul] using
    (mul_kstrict_mul_iff_right hr.pos.ne').mpr ((khuge_iff h.pos.le).mp h)

theorem knob_strict (s : 0 ≤ σ) (lt : σ < τ) (t : τ ≤ 1) : knob x σ ≺ₖ knob x τ :=
  strict hx (r := _) (t := _) (by linarith) (by linarith) (by linarith)

theorem knob_square (s : σ ∈ Set.Icc 0 1) : knob x σ ^ 2 ≺ₖ x := by
  let r := 0.1 + 0.3 * σ
  have lo : 0 < r := by unfold r; linarith [s.1]
  have hi : r+r < 1 := by unfold r; linarith [s.2]
  have ok := ok hx (r := r) (by linarith)
  have h := strict hx (add_pos lo lo) hi le_rfl
  rw [val, val, map_one, mul_one, K.exp_log hx.pos, map_add, mul_add, K.exp_add ok ok] at h
  exact sq (knob x σ) ▸ h

theorem knob_lt (s : σ ∈ Set.Icc 0 1) : knob x σ ≺ₖ x := by
  have h := knob_huge hx s
  exact (KBound.of_le h.pos.le (le_self_pow₀ h.one_lt.le (by decide))).trans_strict (knob_square hx s)

end Knob

section
open G.Head

variable [Request] [Design] [Forecast] {m : Menu}

/-- Raw mask price cost. -/
abbrev cap (f σ : ℝ) (h : G.Hue m) := f * h.band.gap * (400 + 100*σ)

variable [Zoom]

abbrev tickKnob (g : Roll m K) (σ : ℝ) (h : G.Hue m) :=
  g.tau * g.mesh h * knob g.limit σ

/-- Bounds on raw G digits, one hue. -/
structure Raw (f : ℝ) (g : Roll m K) (σ : ℝ) (h : G.Hue m) (row : Row m K) : Prop where
  knot_int (p i) : IntK (row.hard.knot p i)
  tick_int (p i) : IntK (row.hard.tick p i)
  mask_int : IntK row.mask
  teeth : row.hard.teeth
  knot (p i) : row.hard.knot p i ≺ₖ₀ knob g.limit σ
  tick (p i) : row.hard.tick p i ≺ₖ₀ tickKnob g σ h
  mask : Price (-cap f σ h) row.mask

def RawBudget (f : ℝ) (g : Roll m K) (σ : ℝ) (s : Score m K) : Prop :=
  ∀ h, Raw f g σ h (s h)

namespace Raw

variable {f σ : ℝ} {g : Roll m K} {h : G.Hue m} {x y : Row m K}

theorem zero : Raw f g σ h 0 :=
  ⟨fun _ _ => .zero, fun _ _ => .zero, .zero, fun _ _ _ _ => ⟨rfl,rfl⟩,
   fun _ _ => .zero, fun _ _ => .zero, .zero⟩

theorem add (a : Raw f g σ h x) (b : Raw f g σ h y) : Raw f g σ h (x+y) :=
  ⟨fun p i => (a.knot_int p i).add (b.knot_int p i),
   fun p i => (a.tick_int p i).add (b.tick_int p i),
   a.mask_int.add b.mask_int,
   fun p solo i hi => ⟨by
     change x.hard.knot _ _ + y.hard.knot _ _ = 0
     rw [(a.teeth p solo i hi).1, (b.teeth p solo i hi).1, add_zero], by
     change x.hard.tick _ _ + y.hard.tick _ _ = 0
     rw [(a.teeth p solo i hi).2, (b.teeth p solo i hi).2, add_zero]⟩,
   fun p i => (a.knot p i).add (b.knot p i),
   fun p i => (a.tick p i).add (b.tick p i), a.mask.add b.mask⟩

theorem neg (a : Raw f g σ h x) : Raw f g σ h (-x) :=
  ⟨fun p i => (a.knot_int p i).neg, fun p i => (a.tick_int p i).neg, a.mask_int.neg,
   fun p solo i hi =>
     ⟨neg_eq_zero.mpr (a.teeth p solo i hi).1, neg_eq_zero.mpr (a.teeth p solo i hi).2⟩,
   fun p i => (a.knot p i).neg, fun p i => (a.tick p i).neg, a.mask.neg⟩

end Raw
end

section
open G.Head
variable [Request] [Design] [Forecast] [Zoom] {b : Book}

abbrev cost (b : Book) (σ : ℝ) := (3 + σ)*b.i 2

abbrev vintage (d : ℕ) (σ : ℝ) := d + 0.8 + 0.1*σ

/-- E digit budget on a job, applied also to inherited digits seen on
descendants. Cash cost measured after conversion to pocket units. -/
structure Funds (a : Atlas b) (g : Roll b.page K) (σ : ℝ)
    (j : Job b.page) (i : Index b.page) (x : K) : Prop where
  int : IntK x
  price : Price (-cost b σ) x
  cash : i.2 = .cash → Price (-b.dayT (vintage i.1.val σ)) (x * b.cashUnit)
  echo : i.2 = .echo → Price (-b.dayX (vintage i.1.val σ)) x
  head : j.kind = .star → i = (j.date, .head) → x ≺ₖ₀ knob a.hush σ
  foil {tag} : j.kind = .star → i = (j.date, .foil tag) → x ≺ₖ₀ knob a.hush σ
  knot {t} : j = .cut t → i = (0, .knot) → x ≺ₖ₀ knob g.limit σ
  tick {t} : j = .cut t → i = (0, .tick) → x ≺ₖ₀ tickKnob g σ t.1
  mask {t tag} : j = .cut t → i = (0, .foil tag) → Price (-cap b.f σ t.1) x

def Budget (a : Atlas b) (g : Roll b.page K) (σ : ℝ)
    (j : Job b.page) (x : Chit b.page K) : Prop :=
  ∀ i, Funds a g σ j i (x i)

namespace Funds

variable {a : Atlas b} {g : Roll b.page K} {σ : ℝ}
    {j : Job b.page} {i : Index b.page} {x y : K}

theorem zero : Funds a g σ j i 0 :=
  ⟨.zero, .zero, fun _ => by rw [zero_mul]; exact .zero, fun _ => .zero,
   fun _ _ => .zero, fun _ _ => .zero, fun _ _ => .zero,
   fun _ _ => .zero, fun _ _ => .zero⟩

theorem add (u : Funds a g σ j i x) (v : Funds a g σ j i y) :
    Funds a g σ j i (x+y) :=
  ⟨u.int.add v.int, u.price.add v.price,
   fun h => by rw [add_mul]; exact (u.cash h).add (v.cash h),
   fun h => (u.echo h).add (v.echo h),
   fun h e => (u.head h e).add (v.head h e),
   fun h e => (u.foil h e).add (v.foil h e),
   fun h e => (u.knot h e).add (v.knot h e),
   fun h e => (u.tick h e).add (v.tick h e),
   fun h e => (u.mask h e).add (v.mask h e)⟩

theorem neg (u : Funds a g σ j i x) : Funds a g σ j i (-x) :=
  ⟨u.int.neg, u.price.neg, fun h => by rw [neg_mul]; exact (u.cash h).neg,
   fun h => (u.echo h).neg,
   fun h e => (u.head h e).neg,
   fun h e => (u.foil h e).neg,
   fun h e => (u.knot h e).neg,
   fun h e => (u.tick h e).neg,
   fun h e => (u.mask h e).neg⟩

end Funds

def pot (a : Atlas b) (g : Roll b.page K) (σ : ℝ) (j : Job b.page)
    (i : Index b.page) : AddSubgroup K where
  carrier := {x | Funds a g σ j i x}
  zero_mem' := Funds.zero
  add_mem' := Funds.add
  neg_mem' := Funds.neg

namespace Budget

variable {a : Atlas b} {g : Roll b.page K} {σ : ℝ}
    {j : Job b.page} {x y : Chit b.page K}

theorem zero : Budget a g σ j 0 := fun _ => .zero
theorem neg (u : Budget a g σ j x) : Budget a g σ j (-x) := fun i => (u i).neg

theorem add (u : Budget a g σ j x) (v : Budget a g σ j y) :
    Budget a g σ j (x+y) := fun i => (u i).add (v i)

theorem sub (u : Budget a g σ j x) (v : Budget a g σ j y) :
    Budget a g σ j (x-y) := by rw [sub_eq_add_neg]; exact u.add v.neg

theorem cap (u : Budget a g σ j x) (r : Ray b.page) :
    Budget a g σ j (r.cap x) := by
  intro i
  rw [Ray.cap_at]; split
  · exact u i
  · exact .zero

theorem int (u : Budget a g σ j x) (i) : IntK (x i) := (u i).int

theorem price (u : Budget a g σ j x) : Price (-cost b σ) x := fun i => (u i).price

end Budget
end

/-! ## Slots

Only ξ near a pulse is used as such, not a clock representative with
an arbitrary number of turns added. In the following formulas p is
already pulled to near the eye (best use: `a.pull c p`).
-/

section
open G.Head
variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}

def dial (ξ : K) : K := ξ - ξ.floor

namespace Program

variable (s : Program a)

/-- Active slot. -/
structure Slot (c : a.Cell) (j : Job b.page) (ξ : K) (p : KV 4) : Prop where
  works : a.works c j
  booked : s.book c j
  shutter : b.Shutter p
  window : p ∈ Glass.window b.d (a.y c)
  pulse : Price s.pulse (ξ - a.pulse c j)

def OnRay (c : a.Cell) (r : Ray b.page) (p : KV 4) : Prop :=
  Price s.pad (a.intercept c r ((a.lensAt c).back p))

structure Hit (c : a.Cell) (j : Job b.page) (p : KV 4) (r : Ray b.page) : Prop where
  job : r.node.job = j
  allows : s.Allows r.node
  onRay : s.OnRay c r p

/-- Allowed slate under the assumption of an active slot. -/
structure Witness (g : Roll b.page K) (c : a.Cell) (j : Job b.page) (p : KV 4)
    (y : Slate b.page K) : Prop where
  visible : Slate.Visible y
  budget (r) : Budget a g s.level j (y r)
  hit {r} : y r ≠ 0 → s.Hit c j p r

namespace Witness

variable {s} {g : Roll b.page K} {c : a.Cell} {j : Job b.page} {p : KV 4}
    {y z : Slate b.page K}

theorem zero : s.Witness g c j p 0 := ⟨fun _ _ _ => rfl, fun _ => .zero, fun h => (h rfl).elim⟩

theorem sub (u : s.Witness g c j p y) (v : s.Witness g c j p z) :
    s.Witness g c j p (y-z) := by
  refine ⟨u.visible.sub v.visible, fun r => (u.budget r).sub (v.budget r), fun {r} h => ?_⟩
  by_cases e : y r = 0
  · exact v.hit (fun e' => h (sub_eq_zero.mpr (e.trans e'.symm)))
  exact u.hit e

theorem neg (u : s.Witness g c j p y) : s.Witness g c j p (-y) := by simpa using zero.sub u

theorem add (u : s.Witness g c j p y) (v : s.Witness g c j p z) :
    s.Witness g c j p (y+z) := by simpa using u.sub v.neg

theorem put {x : Chit b.page K} {r} (h : s.Hit c j p r) (u : Budget a g s.level j x) :
    s.Witness g c j p (r.put x) := by
  refine ⟨r.visible_put x, ?_, ?_⟩
  · intro v
    rw [Ray.put_apply]
    split
    · exact u.cap _
    · exact .zero
  · intro v ne
    rw [Ray.put_apply] at ne
    split at ne
    · subst v; exact h
    · exact (ne rfl).elim

end Witness

/-- On a delayed slot use an extra echo phase, in turns.
Linear on the slate; reads Mate and Marker on each edge for cut/star.
Delay slots have no children relevant yet. -/
def echo (c : a.Cell) (j : Job b.page) (y : Slate b.page K) (q : KV 4) : K :=
  if s.delay j then
    ∑ e : Edge j.kind,
      let ask := (Node.root j).ask e
      let mate := ask.hit dims.mate
      let mark := ask.hit dims.mark
      (y mate (j.date, .echo) - y mark (j.date, .echo)) * a.intercept c mate q
  else 0

/-- E share of the slot wage (radians). -/
def wage (c : a.Cell) (j : Job b.page) (e : Code b.page K) (ξ : K) (p : KV 4) : K :=
  a.theme c e.1 ξ p + 2 * K.pi * s.echo c j e.1 (a.unroll c j ξ p)

end Program
end

/-! ## Launch chart -/

section
variable [Request] [Design] [Forecast] [Zoom] {b : Book}

variable (a : Atlas b)

def vert (q : KV 4) : K := q 1 - a.lamp.τ^3 * q 0

def slope (c : a.Cell) (r : Ray b.page) : K :=
  (a.line c r).vZ - a.lamp.τ^3 * (a.line c r).cost

def row (c : a.Cell) (r : Ray b.page) (q : KV 4) : K :=
  vert a q - slope a c r * q 3

/-- Launch variables: two rail labels (spatial intercept and row),
time, passive angle. -/
def tuple (c : a.Cell) (r : Ray b.page) (q : KV 4) (t v : K) : KV 4 :=
  ![a.intercept c r q, row a c r q, t, v]

def mark (c : a.Cell) (r : Ray b.page) (ξ : K) (p : KV 4) (v : K) : KV 4 :=
  tuple a c r (a.unroll c r.node.job ξ p) (a.time c r.node.job ξ p) v

def move (c : a.Cell) (r : Ray b.page) (q : KV 4) (d : K) :=
  q + d • (a.line c r).ruling

theorem tuple_move (c : a.Cell) (r : Ray b.page) (q : KV 4) (d t v : K) :
    tuple a c r (move a c r q d) t v = tuple a c r q t v := by
  have e : a.intercept c r (move a c r q d) = a.intercept c r q := by
    simp [Atlas.intercept, move, Line.ruling]; ring
  have f : row a c r (move a c r q d) = row a c r q := by
    simp [row, slope, vert, move, Line.ruling]; ring
  unfold tuple; rw [e, f]

end

/-! ## Widths -/

/-- Price widths at the E slots. At the aperture:

* (δ) is our unit of angular length, (δ²) of depth; we use `x` in
  those local spatial units as well as on the pulse clock;
* `time` for pocket fibers;
* `pass` for a passive angle;
* `axial` allows extra motion along the axis for slot probes.

In launch variables the widths are similar, except for the extra clock
cost on the second rail label (`spark`).
-/
structure Widths where
  x : ℝ
  time : ℝ
  pass : ℝ
  axial : Prop

namespace Widths

/-- Widening of price allowances; thus testing on *smaller* perturbations. -/
structure Widens (old new : Widths) : Prop where
  x : old.x ≤ new.x
  time : old.time ≤ new.time
  pass : old.pass ≤ new.pass
  axial : new.axial → old.axial

variable [Request] [Design] [Forecast] [Zoom]

def day (b : Book) (j : ℝ) : Widths where
  x := b.dayX j
  time := b.dayT j
  pass := b.dayT j
  axial := False

variable (w : Widths)

def pocket (b : Book) : Fin 4 → ℝ :=
  ![w.time, w.time, 2*b.d + w.x, b.d + w.x]

def spark (b : Book) : Fin 4 → ℝ :=
  ![w.x, w.x + b.clock, w.time, w.pass]

end Widths

/-! ## Sparks

For a delayed star or cut wave, the unmarked mate may already carry an
oscillation on its spatial intercept. Use milder width costs *after*
paying that oscillation. On an actual marked leg during delay, keep
the echo digit bounded at the current width. This enables switching
to higher frequencies later without having to add unmarked leg data
anew.
-/

abbrev Spark [Zoom] := KV 4 → Fin 2 → KC

namespace Spark

section
variable [Zoom]

/-- Slow gauge after peeling off an allowed echo frequency. -/
def slow (F : Spark) (freq : K) : Spark :=
  fun z => KC.wave (-(freq * z 0)) • F z

theorem slow_zero (freq : K) : slow 0 freq = 0 := by funext z; simp [slow]

theorem slow_add (F G : Spark) (freq : K) :
    slow (F+G) freq = slow F freq + slow G freq := by funext z; simp [slow]

theorem slow_smul (F : Spark) (m : KC) (freq : K) :
    slow (m • F) freq = m • slow F freq :=
  funext fun x => smul_comm (KC.wave (-(freq * x 0))) m (F x)

theorem slow_off (F : Spark) : slow F 0 = F := by funext z; simp [slow]

variable [Request] [Design] [Forecast]

def Periodic (b : Book) (F : Spark) :=
  ∀ u v t, b.DeckT v t → F (u + ![0,0,t,v]) = F u

/-- The local analytic condition, support and periodicity. -/
structure Shape (b : Book) (pad pulse : ℝ) (w : Widths) (freq : K) (F : Spark) : Prop where
  hol (u) : Hol (slow F freq) (box (w.spark b) u)
  support (u) : F u ≠ 0 → Price pad (u 0) ∧ Price (pulse + b.clock) (u 1)
  period : Periodic b F

variable {b : Book} {a : Atlas b}

def toll (s : Program a) (r : Ray b.page) (x : Chit b.page K) : K :=
  if s.delay r.node.job ∧ r.part = dims.mate then x (r.node.job.date, .echo) else 0

open G.Head

/-- Local tests on a paid launch. -/
structure Fit (s : Program a) (g : Roll b.page K) (w : Widths)
    (c : a.Cell) (r : Ray b.page) (x : Chit b.page K) : Prop where
  works : a.works c r.node.job
  booked : s.book c r.node.job
  allows : s.Allows r.node
  ne : x ≠ 0
  visible : r.Visible x
  budget : Budget a g s.level r.node.job x
  timely : s.delay r.node.job → r.part = dims.mark → Price (-w.x) (x (r.node.job.date, .echo))

end

end Spark

section
variable [Request] [Design] [Forecast] [Zoom] {b : Book}

abbrev Stem (a : Atlas b) := a.Cell × Ray b.page × Chit b.page K
abbrev Kick (a : Atlas b) := Stem a → Spark

end

namespace Kick

open G.Head
open scoped ComplexConjugate
variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}

def Pair (F G : Kick a) : Prop :=
  ∀ c r x u j, conj (F (c, r, x) u j) = G (c, r, -x) u j

/-- Local tests and joint lift on lattice inputs. Off the lattice use zero. -/
structure SetUp (s : Program a) (g : Roll b.page K) (w : Widths) (F : Kick a) : Prop where
  fit {c r x} : F (c, r, x) ≠ 0 → Spark.Fit s g w c r x
  shape (c r x) : Spark.Shape b s.pad s.pulse w (Spark.toll s r x) (F (c, r, x))
  lift : LiftsOn
    (fun z : Stem a × KV 4 => F z.1 z.2) {z | ∀ i, IntK (z.1.2.2 i)}

end Kick

/-! ## Widening budgets -/

section
variable [Zoom]

theorem knob_mono {x : K} (hx : KHuge x) {σ τ : ℝ}
    (s : 0 ≤ σ) (t : τ ≤ 1) (le : σ ≤ τ) :
    knob x σ ≲ₖ knob x τ := by
  rcases le.eq_or_lt with rfl|lt
  · exact .refl _
  · exact (knob_strict hx s lt t).bound

omit [Zoom] in
theorem vintage_strict (d : ℕ) : StrictMono (vintage d) := by
  intro s t lt
  dsimp only [vintage]
  gcongr

open G.Head
variable [Request] [Design] [Forecast]

omit [Zoom] in
theorem cap_strict {m : Menu} {f : ℝ} (hf : 0 < f) (h : G.Hue m) :
    StrictMono (fun σ => cap f σ h) := by
  have := h.band.gap_pos
  intro s t lt
  dsimp only [cap]
  gcongr

theorem Raw.mono {m : Menu} {g : Roll m K} {f σ τ : ℝ} {h x}
    (h₀ : Raw f g σ h x) (hf : 0 < f) (hl : KHuge g.limit)
    (s : 0 ≤ σ) (t : τ ≤ 1) (le : σ ≤ τ) : Raw f g τ h x :=
  { h₀ with
    knot := fun p i => (h₀.knot p i).trans_bound (knob_mono hl s t le)
    tick := fun p i => (h₀.tick p i).trans_bound ((KBound.refl _).mul (knob_mono hl s t le))
    mask := h₀.mask.mono (neg_le_neg ((cap_strict hf h).monotone le)) }

variable {b : Book}

theorem cost_strict (hf : 0 < b.f) : StrictMono (cost b) :=
  have hi : 0 < b.i 2 := mul_pos hf (by eprice [])
  fun _ _ h => mul_lt_mul_of_pos_right (by gcongr) hi

theorem dayX_strict (hf : 0 < b.f) : StrictMono b.dayX := by
  have : 0 < Rung.buffer b.page := by eprice []
  intro s t lt
  dsimp only [Book.dayX, Rung.dayX]
  gcongr

theorem dayT_strict (hf : 0 < b.f) : StrictMono b.dayT := by
  have : 0 < Rung.buffer b.page := by eprice []
  intro s t lt
  dsimp only [Book.dayT, Rung.dayT]
  gcongr

variable {a : Atlas b} {g : Roll b.page K} {σ τ : ℝ} {j : Job b.page}

theorem Funds.mono {i x} (u : Funds a g σ j i x) (hf : 0 < b.f)
    (hh : KHuge a.hush) (hl : KHuge g.limit)
    (s : 0 ≤ σ) (t : τ ≤ 1) (le : σ ≤ τ) :
    Funds a g τ j i x where
  int := u.int
  price := u.price.mono (neg_le_neg ((cost_strict hf).monotone le))
  cash h := (u.cash h).mono (neg_le_neg
    ((dayT_strict hf).monotone ((vintage_strict _).monotone le)))
  echo h := (u.echo h).mono (neg_le_neg
    ((dayX_strict hf).monotone ((vintage_strict _).monotone le)))
  head h e := (u.head h e).trans_bound (knob_mono hh s t le)
  foil h e := (u.foil h e).trans_bound (knob_mono hh s t le)
  knot h e := (u.knot h e).trans_bound (knob_mono hl s t le)
  tick h e := (u.tick h e).trans_bound ((KBound.refl _).mul (knob_mono hl s t le))
  mask h e := (u.mask h e).mono (neg_le_neg ((cap_strict hf _).monotone le))

theorem Budget.mono {x} (u : Budget a g σ j x) (hf : 0 < b.f)
    (hh : KHuge a.hush) (hl : KHuge g.limit)
    (s : 0 ≤ σ) (t : τ ≤ 1) (le : σ ≤ τ) : Budget a g τ j x :=
  fun i => (u i).mono hf hh hl s t le

end

/-! ## Working with launches -/

namespace Spark

variable [Zoom]

theorem slow_switch (F : Spark) (freq freq' : K) :
    slow F freq' = fun z => KC.wave ((freq-freq') * z 0) • slow F freq z := by
  funext z
  unfold slow
  rw [smul_smul, ← KC.wave_add]
  congr 2
  ring

namespace Shape

variable [Request] [Design] [Forecast] {b : Book}
    {Y B : ℝ} {w : Widths} {f : K} {F G : Spark}

theorem zero : Shape b Y B w f 0 where
  hol u := by rw [slow_zero]; exact Hol.const _
  support _ h := (h rfl).elim
  period _ _ _ _ := rfl

theorem add (u : Shape b Y B w f F) (v : Shape b Y B w f G) :
    Shape b Y B w f (F+G) where
  hol x := by rw [slow_add]; exact (u.hol x).add (v.hol x)
  support x h := by
    by_cases e : F x = 0
    · exact v.support x (fun e' => h (by rw [Pi.add_apply,e,e',add_zero]))
    exact u.support x e
  period x i j h := congrArg₂ (· + ·) (u.period x i j h) (v.period x i j h)

theorem smul (m : KC) (u : Shape b Y B w f F) : Shape b Y B w f (m • F) where
  hol x := by rw [slow_smul]; exact (Hol.const m).smul' (u.hol x)
  support x h := u.support x (fun e => h (by rw [Pi.smul_apply,e,smul_zero]))
  period x i j h := congrArg (m • ·) (u.period x i j h)

theorem mono (u : Shape b Y B w f F) {Y' B' w'} (hy : Y' ≤ Y) (hb : B' ≤ B)
    (hw : w.Widens w') : Shape b Y' B' w' f F where
  hol x := (u.hol x).mono (by
    intro z hz i
    refine (hz i).mono ?_
    fin_cases i
    · exact hw.x
    · exact add_le_add_left hw.x _
    · exact hw.time
    · exact hw.pass)
  support x h := ⟨(u.support x h).1.mono hy, (u.support x h).2.mono (add_le_add_left hb _)⟩
  period := u.period

theorem switch [ElemTheory] (u : Shape b Y B w f F) {f'}
    (dp : Price (-w.x) (f-f')) : Shape b Y B w f' F where
  hol x := by
    rw [slow_switch F f]
    refine Hol.smul' ((hol_wave ((f-f') * x 0)).comp
      ((Hol.const _).mul (fun _ h _ => h 0)) ?_) (u.hol x)
    intro z hz
    change High 0 (_ * z 0 - _)
    rw [← mul_sub]
    have h : High w.x (z 0 - x 0) := hz 0
    simpa using dp.mul_high h
  support := u.support
  period := u.period

end Shape
end Spark

namespace Kick.SetUp

open G.Head
variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}
    {g : Roll b.page K} {s : Program a} {w : Widths} {F G : Kick a}

theorem zero : SetUp s g w 0 where
  fit h := (h rfl).elim
  shape _ _ _ := .zero
  lift := .const _

theorem add (u : SetUp s g w F) (v : SetUp s g w G) : SetUp s g w (F+G) where
  fit {c r x} h := by
    by_cases e : F (c, r, x) = 0
    · exact v.fit (fun e' => h (by change F (c, r, x) + G (c, r, x) = 0; rw [e,e',add_zero]))
    exact u.fit e
  shape _ _ _ := (u.shape ..).add (v.shape ..)
  lift := u.lift.add v.lift

theorem smul (m : KC) (u : SetUp s g w F) : SetUp s g w (m • F) where
  fit {c r x} h := u.fit (fun e => h (by change m • F (c, r, x) = 0; rw [e,smul_zero]))
  shape _ _ _ := (u.shape ..).smul m
  lift := (LiftsOn.const m).smul u.lift

theorem neg (u : SetUp s g w F) : SetUp s g w (-F) := by simpa using u.smul (-1)

theorem sub (u : SetUp s g w F) (v : SetUp s g w G) :
    SetUp s g w (F-G) := by rw [sub_eq_add_neg]; exact u.add v.neg

end Kick.SetUp

namespace Program
open G.Head
variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}

/-- Increasing the allowances in a slot program. Only slot-local tests
here; in particular transition to Late also requires verifying the
stricter suffix rules, not part of this definition.

When changing delay on a job, check affordability of *all* old echo
digits there at the new width. -/
structure Widens (s t : Program a) (w w' : Widths) : Prop where
  book {c j} : s.book c j → t.book c j
  allows {n} : s.Allows n → t.Allows n
  pad : t.pad ≤ s.pad
  pulse : t.pulse ≤ s.pulse
  level : s.level ≤ t.level
  raw : s.raw ≤ t.raw
  widths : w.Widens w'
  delay {j} : s.delay j ≠ t.delay j → b.dayX (vintage j.date.val s.level) ≤ w'.x

namespace Widens

variable {s t : Program a} {w w' : Widths} (d : s.Widens t w w')

include d

theorem slot {c j ξ p} (h : s.Slot c j ξ p) : t.Slot c j ξ p :=
  { h with booked := d.book h.booked, pulse := h.pulse.mono d.pulse }

theorem hit {c j p r} (h : s.Hit c j p r) : t.Hit c j p r :=
  ⟨h.job, d.allows h.allows, Price.mono h.onRay d.pad⟩

variable {g : Roll b.page K}

theorem expires {j x} (h : Budget a g s.level j x) (ne : s.delay j ≠ t.delay j) :
    Price (-w'.x) (x (j.date, .echo)) :=
  ((h _).echo rfl).mono (neg_le_neg (d.delay ne))

variable (hs : s.Sound) (ht : t.Sound) (hf : 0 < b.f)
    (hh : KHuge a.hush) (hl : KHuge g.limit)
include hs ht hf hh hl

theorem budget {j x} (h : Budget a g s.level j x) : Budget a g t.level j x :=
  h.mono hf hh hl hs.level.1 ht.level.2 d.level

theorem witness {c j p y} (h : s.Witness g c j p y) : t.Witness g c j p y :=
  ⟨h.visible, fun r => d.budget hs ht hf hh hl (h.budget r), fun ne => d.hit (h.hit ne)⟩

theorem fit {c r x} (h : Spark.Fit s g w c r x) : Spark.Fit t g w' c r x :=
  { h with
    booked := d.book h.booked
    allows := d.allows h.allows
    budget := d.budget hs ht hf hh hl h.budget
    timely := by
      intro ht' eq
      by_cases he : s.delay r.node.job = t.delay r.node.job
      · exact (h.timely (he.trans ht') eq).mono (neg_le_neg d.widths.x)
      · exact d.expires h.budget he }

theorem setUp [ElemTheory] {F} (u : Kick.SetUp s g w F) : Kick.SetUp t g w' F where
  fit h := d.fit hs ht hf hh hl (u.fit h)
  shape c r x := by
    by_cases off : F (c, r, x) = 0
    · rw [off]
      exact .zero
    apply ((u.shape c r x).mono d.pad d.pulse d.widths).switch
    by_cases he : s.delay r.node.job = t.delay r.node.job
    · simp [Spark.toll, he]
    have exp := d.expires (u.fit off).budget he
    unfold Spark.toll
    apply Price.sub
    · split; exact exp; exact .zero
    · split; exact exp; exact .zero
  lift := u.lift

end Widens
end Program

end Engine.Aurora

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
