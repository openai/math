module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.TestVoltage

/-!
# Placing the phases at a node

Phase placement interface for the annulus construction (ADS `dann`,
F.D3). Given the geometry so far, we can launch a node inside the
allowed velocity boxes and respecting all prescribed momentum
transfers. Along with these constraints and the eikonal recursion,
one can enforce

* longitudinal/square separation for words of digits, except for
  incidence-forced cancellations, single legs (for the square),
  and half-stripe loads in the optical case (for longitude);
* calibration of the half-stripe moments in those optical packets;
* structural tests (`Voltage`) by polynomial probes.

The node is a local problem; global charge bookkeeping is not needed
here. A second, logically preliminary statement concerns choosing a
common dilation per `Book`, avoiding accidental zeros of some tests.
Both statements are at table level, so that the placements can all be
made liftable at once.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Bazaar
open ZoomCalc Voltage
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable {m : Menu}

abbrev narrow (b : Book) := b.f * Rung.narrow b.page
def thin (b : Book) := mon (narrow b)

/-- Rays of a node with velocities, chirps and weights. Two fields of Line
(`extra`, `tick`) are ignored entirely throughout this interface. -/
abbrev Lines (n : Node m) := Leg n.kind → Line m

structure Readable {α β : Type} [Reps α β] {n : Node m} (L : α → Lines n) : Prop where
  vX (i) : Lifts fun c => (L c i).vX
  vZ (i) : Lifts fun c => (L c i).vZ
  pilot (i) : Lifts fun c => (L c i).pilot
  curve (i r v) : Lifts fun c => ((L c i).curve r).coeff v
  level (i j) : Lifts fun c => (L c i).level j
  shearA (i j) : Lifts fun c => (L c i).shearA j
  shearX (i j) : Lifts fun c => (L c i).shearX j

def write {n : Node m} (L : Lines n) (extra tick : Leg n.kind → Chit m K) : Lines n :=
  fun i => { L i with extra := extra i, tick := tick i }

/-! ## Speed tests -/

abbrev Word (n : Node m) := Leg n.kind → Chit m K

def Small (b : Book) (x : Chit b.page K) : Prop :=
  ∀ j, IntK (x j) ∧ Price (-b.i 4) (x j)

section
variable (n : Node m)

def Row (y : Word n) (j : Index m) (s : Set (Leg n.kind)) : Prop :=
  ∃ z : Edge n.kind → K, ∀ i ∈ s, (n.ray i).Sees j → y i j = dims.load z i

def Hem (y : Word n) (j : Index m) : Prop :=
  ∃ (z : Edge n.kind → K) (a : K), ∀ i, (n.ray i).Sees j →
    y i j = dims.load z i + if n.kind = .star ∧ dims.part i ∈ dims.half then a else 0

end

/-- Shear: feed the head digit, or in a cut packet the knot digit,
into the current foil digits. Here we state the relation only on
visible values (others have no effect). -/
def Move (b : Book) (n : Node b.page) (y y' : Word n) : Prop :=
  ∃ (h : Tag → K) (src : Dot), (∀ t, Price (-b.i 4) (h t)) ∧
    (src = .head ∨ (n.kind = .cut ∧ src = .knot)) ∧
    ∀ i j, (n.ray i).Sees j →
      y' i j = y i j + (tagAt n.date j).elim 0 (fun t => h t * y i (n.date, src))

def blade (n : Node m) (L : Lines n) (shift : KV 4) (y : Word n) :=
  (∑ i, (y i ⬝ᵥ (L i).level) • (L i).momentum) + shift

def square (p : KV 4) := -2 * p 0 * p 3 + p 1 ^ 2 + p 2 ^ 2

/-- Generic speed warranty, for an offset such as the contribution
of a single earlier ray. Here everything is normalized by the current
frequency. The offset cannot substantially exceed the total in longitudinal
component (under the nondegeneracy hypothesis). -/
structure Speed (b : Book) (n : Node b.page) (L : Lines n) (shift : KV 4) : Prop where
  long (y : Word n) : (∀ i, Small b (y i)) → (¬ ∀ j, Hem n y j) →
    Low (b.i 15) (blade n L shift y 0) ∧
    Price (-b.i 10) (shift 0 / blade n L shift y 0) ∧
    ∀ y', Move b n y y' → Price (b.i 12) (blade n L shift y' 0 / blade n L shift y 0 - 1)
  mass (y : Word n) : (∀ i, Small b (y i)) → (¬ ∃ v, ∀ j, Row n y j {v}ᶜ) →
    Low (b.i 15) (square (blade n L shift y)) ∧
    ∀ y', Move b n y y' →
      Price (b.i 12) (square (blade n L shift y') / square (blade n L shift y) - 1)

/-! ## Optical calibration -/

def pilotHalf (n : Node m) (L : Lines n) : KV 4 :=
  ∑ i, if dims.part i ∈ dims.half then (L i).pilot • (L i).momentum else 0

def half (n : Node m) (L : Lines n) (x : Chit m K) : KV 4 :=
  ∑ i, if dims.part i ∈ dims.half then (x ⬝ᵥ (L i).level) • (L i).momentum else 0

def tone (n : Node m) (charge : Tag → K) (x : Chit m K) :=
  x (n.date, .head) + ∑ t, charge t * x (n.date, .foil t)

def Rich (n : Node m) (charge : Tag → K) (x : Chit m K) : Prop :=
  (Low 0 (tone n charge x) ∧ Price 0 (x (n.date, .head))) ∨
  (x (n.date, .head) = 0 ∧ ∀ t, x (n.date, .foil t) = 0)

/-- For a star node. `q` is a prescribed very small number. -/
structure Optic (b : Book) (n : Node b.page) (L : Lines n)
    (q : K) (charge : Tag → K) (targetX targetZ : K) : Prop where
  conserved : pilotHalf n L 0 = 0
  gridX : Price (b.i 5) (pilotHalf n L 2 - targetX)
  gridZ : Price (b.i 5) (pilotHalf n L 1 / thin b - targetZ)
  chargeLaw (x : Chit b.page K) : Small b x →
    Price (b.i 12) (half n L x 0 / q - tone n charge x)
  paid (x : Chit b.page K) : Small b x → n.Dated x → x ≠ 0 → Rich n charge x →
    Low (b.i 15) (half n L x 0 / q) ∧
    (∀ j, Price 0 (half n L x j / (half n L x 0 / q))) ∧
    Price 0 (half n L x 1 / thin b / (half n L x 0 / q))

/-! ## Payments -/

/-- Transfer constraints. Carrier momentum and chirp targets
are normalized by the current frequency, and chirp targets are
per-order. The axial/shear row targets (`a`, `u`, `s`) are not so
normalized. -/
structure Kays (n : Node m) where
  cutMom : Dot → Edge n.kind → KV 4
  cutChirp : Dot → Edge n.kind → Song.Line K
  bid : Chit m K
  bidMom : Edge n.kind → KV 4
  bidChirp : Edge n.kind → Song.Line K
  a : Index m → Edge n.kind → K
  u : Index m → Edge n.kind → K
  s : Index m → Edge n.kind → K

namespace Kays
variable {n : Node m}

def mom (q : Kays n) (j : Index m) (e : Edge n.kind) : KV 4 :=
  (if j.1 = n.date then q.cutMom j.2 e else 0) + q.bid j • q.bidMom e

def curve (q : Kays n) (j : Index m) (e : Edge n.kind) : Song.Line K :=
  (if j.1 = n.date then q.cutChirp j.2 e else 0) + q.bid j • q.bidChirp e

structure Readable {α β : Type} [Reps α β] (q : α → Kays n) : Prop where
  cutMom (j e i) : Lifts fun c => (q c).cutMom j e i
  cutChirp (j e r v) : Lifts fun c => ((q c).cutChirp j e r).coeff v
  bid (j) : Lifts fun c => (q c).bid j
  bidMom (e i) : Lifts fun c => (q c).bidMom e i
  bidChirp (e r v) : Lifts fun c => ((q c).bidChirp e r).coeff v
  a (j e) : Lifts fun c => (q c).a j e
  u (j e) : Lifts fun c => (q c).u j e
  s (j e) : Lifts fun c => (q c).s j e

def Mark : Dot → Prop
  | .knot | .tick | .foil _ => True
  | _ => False

structure Valid (b : Book) {n : Node b.page} (q : Kays n)
    (τ ω coin cash : K) : Prop where
  cut_zero (j e) : ¬(n.kind = .cut ∧ Mark j) →
    q.cutMom j e = 0 ∧ q.cutChirp j e = 0
  cut_price (j e i) : Price (b.i 40) (q.cutMom j e i)
  cut_curve (j e) {r} : 1 ≤ r → r ≤ height →
    (q.cutChirp j e r).totalDegree ≤ Song.cap r ∧
    ∀ v, Price (b.i 40) ((q.cutChirp j e r).coeff v)
  early (j) : n.date ≤ j.1 → q.bid j = 0
  bounded (j) : Price 0 (q.bid j)
  bid_zero (e) : ¬dims.Feature e → q.bidMom e = 0 ∧ q.bidChirp e = 0
  bid_price (e i) : Price (0.5*b.i 16) (q.bidMom e i)
  bid_curve (e) {r} : 1 ≤ r → r ≤ height →
    (q.bidChirp e r).totalDegree ≤ Song.cap r ∧
    ∀ v, Price (0.5*b.i 16) ((q.bidChirp e r).coeff v)
  foil (t : Tag) (e) : n.kind = .pair →
    let j := (n.date, Dot.foil t)
    q.a j e = 0 ∧ q.u j e = 0 ∧ q.s j e = 0
  absent (j e) : ¬n.Live j → q.a j e = 0 ∧ q.u j e = 0 ∧ q.s j e = 0
  fabric (j) (f : dims.Fiber n.kind) (stripe : dims.Stripe) :
    let e := dims.stitch f stripe
    q.a j e = (if j = (n.date, .cash) then cash else 0) ∧ q.u j e = 0 ∧ q.s j e = 0
  price_a (j e) : Price (0.5*b.i 16) (q.a j e / b.boost n.date)
  price_u (j e) : Price (0.5*b.i 16) (q.u j e / b.boost n.date)
  price_s (j e) : Price (0.5*b.i 16) (q.s j e / b.boost n.date)
  lattice (j e) : IntK ((ω * (q.mom j e 0 + τ^3*q.mom j e 1) / τ^13 + q.a j e) / coin)

structure Paid (q : Kays n) (L : Lines n) (τ ω coin : K) : Prop where
  mom (j e) :
    dims.bill (fun i => (L i).level j • (L i).momentum) e = q.mom j e
  curve (j e) {r} : 1 ≤ r → r ≤ height →
    dims.bill (fun i => (L i).level j • (L i).curve r) e = q.curve j e r
  a (j e) : dims.bill (fun i => (L i).shearA j) e = q.a j e
  u (j e) : dims.bill (fun i => (L i).shearX j) e = q.u j e
  s (j e) : dims.bill (fun i => (L i).shearS j) e = q.s j e
  lattice (i j) :
    IntK ((ω * (L i).level j * (1 - τ^3 * (L i).vZ) / τ^13 + (L i).shearA j) / coin)

end Kays

/-! ## The node task -/

/-- Exogenous data per cell. `coin`: axial lattice unit for rounding.
`cash`: U shear payment for one cash digit. `older`: any finite array
of offsets to test (for collisions). -/
structure Cask (n : Node m) (p h : ℕ) (O : Type) where
  center : Leg n.kind → K
  radius : Leg n.kind → K
  targetX : K
  targetZ : K
  g : Song.Form K
  coin : K
  cash : K
  kays : Kays n
  older : O → Index m → KV 4
  screen : Screen p
  storm : Storm h

namespace Cask

variable {p h : ℕ} {O : Type}

def offset {n : Node m} (c : Cask n p h O) (o : O) (x : Chit m K) : KV 4 :=
  ∑ j, x j • c.older o j

structure Readable {n : Node m} {α β : Type} [Reps α β] (u : α → Cask n p h O) : Prop where
  center (i) : Lifts fun c => (u c).center i
  radius (i) : Lifts fun c => (u c).radius i
  targetX : Lifts fun c => (u c).targetX
  targetZ : Lifts fun c => (u c).targetZ
  g (r i j v) : Lifts fun c => ((u c).g r i j).coeff v
  coin : Lifts fun c => (u c).coin
  cash : Lifts fun c => (u c).cash
  kays : Kays.Readable (fun c => (u c).kays)
  older (o j i) : Lifts fun c => (u c).older o j i
  screen : Screen.Readable fun c => (u c).screen
  storm : Storm.Readable fun c => (u c).storm

structure Sound (b : Book) {n : Node b.page} (c : Cask n p h O) (τ ω : K) : Prop where
  center (i) : Price 0 (c.center i)
  radius (i) : 0 < c.radius i ∧ Low 0 (c.radius i)
  targetX : Price 0 c.targetX
  targetZ : Price 0 c.targetZ
  flat : c.g 0 = Glass.plane
  coeff (r i j) : r ≤ height →
    (c.g r i j).totalDegree ≤ 100*r ∧ ∀ v, Price (-b.i 2) ((c.g r i j).coeff v)
  coin_ne : c.coin ≠ 0
  coin : Price (-b.i 2) c.coin
  kays : Kays.Valid b c.kays τ ω c.coin c.cash
  older (o j i) : Price 0 (c.older o j i)
  screen : c.screen.Valid
  storm : c.storm.Valid

/-- Solution conditions on the lines. -/
structure Placed (b : Book) {n : Node b.page} (c : Cask n p h O)
    (τ ω q : K) (charge : Tag → K) (L : Lines n) : Prop where
  box (i) : |(L i).vX - c.center i| < c.radius i
  x (i) : Price 0 (L i).vX
  z (i) : Price (narrow b) (L i).vZ
  pilot (i) : Price 0 (L i).pilot
  conserved (e) : dims.bill (fun i => (L i).pilot • (L i).momentum) e = 0
  close (i j) : Price (b.i 13)
    ((L i).level j - if j = (n.date, .head) then (L i).pilot else 0)
  shearA (i j) : Price 0 ((L i).shearA j / b.boost n.date)
  shearX (i j) : Price 0 ((L i).shearX j / b.boost n.date)
  visible (i j) : ¬ (n.ray i).Sees j →
    (L i).level j = 0 ∧ (L i).shearA j = 0 ∧ (L i).shearX j = 0
  curve (i) {r} : 1 ≤ r → r ≤ height →
    ((L i).curve r).totalDegree ≤ Song.cap r ∧
    ∀ v, Price (-b.i 10) (((L i).curve r).coeff v)
  null (i r) : r ≤ height → Song.eik c.g (L i).vX (L i).vZ (L i).curve r = 0
  paid : c.kays.Paid L τ ω c.coin
  optic : n.kind = .star → Optic b n L q charge c.targetX c.targetZ
  speed : Speed b n L 0
  offset (o x) : Small b x → Speed b n L (c.offset o x)
  tuned : c.screen.Tuned b L
  stable : c.storm.Stable b τ n.date L c.g c.cash

end Cask

end Bazaar

open Place.Bazaar Voltage ZoomCalc

/-- Placement guarantees.
The single dilation is chosen before the per-node tasks (the reference
test data for `light` can be offered before knowing anything about the
phase placement). `place` does not require an avoidance assumption.
Both statements allow an active flag on cells.
-/
class Test [Request] [Design] [Forecast] : Prop where
  light [Zoom] (b : Book) (hb : 0 < b.f)
    (r : K) (hr : 0 < r) (hp : ExactPrice (b.d/5) r)
    (C : Tablet) (hC : Price (-(3*b.d)) (tabCard C))
    (active : C → Prop) (ha : Lifts active)
    {h : ℕ} (s : C → Storm h) (read : Storm.Readable s)
    (ok : ∀ c, active c → (s c).Valid) :
    ∃ τ : K, r ≤ τ ∧ τ ≤ 1.00001 * r ∧ ∀ c, active c → (s c).Lit b τ

  place [Zoom] (b : Book) (hb : 0 < b.f)
    (n : Node b.page)
    (τ ω q : K) (hq : q ≠ 0) (tiny : Price (b.i 40) q)
    (charge : Tag → K) (small : ∀ t, Price 0 (charge t))
    (C : Tablet) (active : C → Prop) (ha : Lifts active)
    {p h : ℕ} {O : Type} [Finite O]
    (s : C → Cask n p h O) (read : Cask.Readable s)
    (ok : ∀ c, active c → (s c).Sound b τ ω) :
    ∃ L : C → Lines n, Bazaar.Readable L ∧
      ∀ c, active c → ∀ extra tick, (s c).Placed b τ ω q charge (write (L c) extra tick)

  single [Zoom] {m : Menu} (n : Node m)
    (v : Leg n.kind) (x : Chit m K)
    (visible : (n.ray v).Visible x) (nz : x ≠ 0) :
    ¬ ∀ j, Hem n (Pi.single v x) j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
