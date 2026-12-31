module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Core

/-!
# Layout at the final splitting

Vocabulary for the splitting station of ADS `demit` ("Splitting with
prescribed axial indices"; see F §F1). Starting from the incoming
catalogue (`Cast`), we add the second clock and place transactions on
the old rays.

Each *transaction* pays for a positive incoming axial label, with one
`Leg` for each participating new beam. A leg has an extrapolated straight
ray in the Penrose chart, an energy and full phase, an axial index.
The sum of phases is exactly that of the old label; the axial indices
add the same way.

On each ray we use a sufficiently fine table of *clauses*, giving the
labels (nonzero axial) we will use. A clause has:

* a constituent old label `part`;
* possibly a transaction `atTx` and integer multiplicities `key` for its
  legs (with coordinate zero at the mark).

Incidence at a point on the chart, with given clock values, asks for
this label to be spanned by **available** waves there. Different
representations are important. Even when the mark itself is available,
to express its clause we use all *other* legs and the target label.
In general one must find an available representative by adding a
multiple of the payment relation.

Constants here also set a few rates and word-length cutoffs for these
calculations.

Coordinate conventions as in `Cast`; `ξ, η` refer to the two clock
values including spectator offsets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide E.Place
open scoped Matrix

variable [Zoom] [Request] [Design]

/-! ## Rates -/

section Rates

variable [Forecast] (y : Slip)

/-- Log-frequency scale of the new beams in Penrose coordinates. -/
abbrev fast : ℝ := d y * c 30

/-- Second clock frequency (in Penrose coordinates). -/
abbrev hiss : ℝ := 0.01 * d y

/-- Second-clock slot exponent. -/
abbrev slit : ℝ := 0.0002 * d y

/-- Second-clock width charge. -/
abbrev width₂ : ℝ := 2 * slit y

/-- Secondary frequency envelope. -/
abbrev extra : ℝ := y.f / y.page.v 241.08

/-- Price of new axial velocity (in Penrose coordinates). -/
abbrev tilt : ℝ := y.f / y.page.v 241.03

/-- Broad footprint precision in a new transverse intercept. -/
abbrev loose : ℝ := pinch y / 2

/-- Target length. -/
abbrev shoot : ℕ := y.page.v 241.29

/-- Clause length. -/
abbrev long : ℕ := y.page.v 241.49

end Rates

/-! ## Addition of phases -/

namespace Phase

omit [Request] [Design] in
@[ext] theorem ext {p q : Phase} (e : p.energy = q.energy) (z : p.z = q.z)
    (t : p.trans = q.trans) (k : p.k = q.k) : p = q := by
  cases p; cases q; simp_all

instance : AddCommGroup Phase where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  add_zero a := ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  zero_add a := ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  neg_add_cancel a := ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _)

end Phase

/-! ## Transactions -/

/-- Number of legs, large enough for eikonal interpolation. -/
def arity : ℕ := 2 * c 31

omit [Zoom] in
theorem arity_two : 2 ≤ arity :=
  Nat.mul_le_mul_left 2 (c_pos (q := 31) (by decide))

abbrev Leg := Fin arity

def mark : Leg := ⟨0, lt_of_lt_of_le (by decide) arity_two⟩

def second : Leg := ⟨1, arity_two⟩

abbrev Charge := Leg → ℤ

/-- Normalize a charge by subtracting the mark coordinate. -/
def trim (a : Charge) : Charge := fun i => a i - a mark

/-- Charge for one copy of a leg. -/
def note (i : Leg) : Charge := trim (Pi.single i 1)

/-- Box bound on charges. -/
def Small (a : Charge) (n : ℕ) : Prop := ∀ i, (a i).natAbs ≤ n

/-- Layout tables. The index for each transaction is a pair index (giving
the target) and a column (we will need two independent responses). -/
structure Stage (C : Cast) where
  -- second clock ν = beats * χ + turn * Y
  beats : K
  turn : K

  -- meeting scale, frequencies
  ε : K
  scale : C.Ray → K
  weight : Leg → K

  -- transactions and their legs
  Pair : Tablet
  target : Pair → C.Label
  slot : Pair × Fin 2 → K
  vx : Pair × Fin 2 → Leg → K
  pitch : Pair × Fin 2 → Leg → K
  wave : Pair × Fin 2 → Leg → Phase

  -- clauses
  Clause : Tablet
  part : Clause → C.Label
  atTx : Clause → Option (Pair × Fin 2)
  key : Clause → Charge
  ax : Clause → K
  phase : Clause → Phase
  flip : Clause → Clause

namespace Stage

variable {C : Cast} (S : Stage C)

/-- Transaction. -/
abbrev Tx := S.Pair × Fin 2

def pay (t : S.Tx) : C.Label := S.target t.1

def onRay (t : S.Tx) : C.Ray := C.ray (S.pay t)

def ray (c : S.Clause) : C.Ray := C.ray (S.part c)

def len (c : S.Clause) : K := C.len (S.part c)

/-- Second clock. -/
def ν (q : KV 4) : K := S.beats * C.lamp.χ q + S.turn * q 3

/-- Leading axial frequency in ν, in the Penrose coordinates:
ν has variation near slope times Z plus the angular term. -/
def slope (g : Glass) : K := - (S.beats * C.lamp.L * g.A)

/-- Leading axial velocity for zero slip across ν. -/
def speed (g : Glass) : K :=
  -(S.turn * C.lamp.D * g.β) / S.slope g

/-- New axial velocity. -/
def vz (r : C.Ray) : K := S.speed (C.pane r)

/-- Central meeting depth (flat prescription). -/
def depth : K := S.ε^2 * C.lamp.D^2

/-- Central meeting coordinates. -/
def meeting (r : C.Ray) : K := C.branch r S.depth

def core (r : C.Ray) : K := C.bias r + C.vx r * S.meeting r

/-- Signed transverse intercept of a leg. -/
def offset (t : S.Tx) (i : Leg) (p : KV 4) : K :=
  p 2 - S.core (S.onRay t) - S.vx t i * (p 3 - S.meeting (S.onRay t))

/-! ## Availability -/

variable [Forecast] (y : Slip)

/-- Old packet cylinder, with the exit cutoff. -/
structure Old (r : C.Ray) (ξ : K) (p : KV 4) : Prop where
  slot (e : ℝ) : 0.81 < e → |ξ - C.slot r| ≤ K.real e * pulse y
  cross : 0 ≤ C.cross r p
  offset : Price (pinch y) (C.offset r p)
  away (e : ℝ) : e < 0.5 → K.real e * S.depth ≤ (C.pane r).port p 2

def footprint (i : Leg) : ℝ :=
  if i = mark ∨ i = second then pinch y else loose y

def radius (i : Leg) : ℝ :=
  if i = mark then 0.81 else 0.90

/-- New leg packet cross-section. -/
structure Foot (t : S.Tx) (i : Leg) (ξ η u : K) : Prop where
  slot (e : ℝ) : radius i < e →
    |ξ - C.slot (S.onRay t)| ≤ K.real e * pulse y
  slot₂ : Price (slit y) (η - S.slot t)
  offset : Price (footprint y i) u

/-- New leg packet cylinder. -/
structure Fresh (t : S.Tx) (i : Leg) (ξ η : K) (p : KV 4) : Prop where
  foot : S.Foot y t i ξ η (S.offset t i p)
  away (e : ℝ) : e < -2 → K.real e * S.depth ≤ (C.pane (S.onRay t)).port p 2

/-- Availability in Penrose coordinates, on the sheet of the ray and
(if the clause involves a transaction) also that of the transaction. -/
structure Live (c : S.Clause) (ξ η : K) (p : KV 4) : Prop where
  old : S.atTx c = none → S.Old y (S.ray c) ξ p
  span (t) : S.atTx c = some t →
    ∃ k : ℤ,
      (C.ax (S.part c) ≠ k * C.ax (S.pay t) →
        S.Old y (S.ray c) ξ p) ∧
      (∀ i, S.key c i + k ≠ 0 → S.Fresh y t i ξ η p)

/-- Availability in pocket coordinates (lifted as above). -/
structure At (c : S.Clause) (ξ η : K) (q : KV 4) : Prop where
  window : q ∈ Glass.window (d y) (C.eye (S.ray c))
  live : S.Live y c ξ η ((C.pane (S.ray c)).back q)

/-! ## Phases -/

/-- Secondary frequency. -/
def keyFreq (t : S.Tx) (η : K) : K :=
  mon (-extra y - slit y) * (η - S.slot t)

/-- Secondary phase in Penrose coordinates, using the second leg
to parameterize a transverse Fourier integral. -/
def secondary (c : S.Clause) (η : K) (p : KV 4) : K :=
  match S.atTx c with
  | none => 0
  | some t => S.key c second * S.keyFreq y t η * S.offset t second p

/-- Full envelope phase as a function of the clocks and pocket coordinates. -/
def theme (c : S.Clause) (ξ η : K) (q : KV 4) : K :=
  let g := C.pane (S.ray c)
  (S.phase c).value C.lamp g ξ q + S.secondary y c η (g.back q)

/-- Clause charge along a leg. Always use a nonzero multiplicity. -/
def Along (c : S.Clause) (t : S.Tx) (i : Leg) (n : ℤ) : Prop :=
  S.atTx c = some t ∧ S.key c = n • note i

/-- Pure harmonic of a leg. -/
def Pure (c : S.Clause) (t : S.Tx) (i : Leg) (n : ℤ) : Prop :=
  S.Along c t i n ∧ S.ax c = n * S.pitch t i

/-- New charge not aligned with a single leg. -/
def Mixed (c : S.Clause) : Prop :=
  S.atTx c ≠ none ∧ ∀ t i n, ¬ S.Along c t i n

/-! ## Basic layout properties -/

/-- Lifting of tables. -/
structure Public : Prop where
  scale : Lifts S.scale
  target : Lifts S.target
  slot : Lifts S.slot
  vx (i) : Lifts (fun t => S.vx t i)
  pitch (i) : Lifts (fun t => S.pitch t i)
  wave (i) : Phase.Public (fun t => S.wave t i)
  part : Lifts S.part
  atTx : Lifts S.atTx
  key : Lifts S.key
  ax : Lifts S.ax
  phase : Phase.Public S.phase
  flip : Lifts S.flip

structure Clock (b : Ann K) : Prop where
  beats : IntK S.beats
  turn : IntK (2*K.pi*b.a*S.turn)
  freq : ExactPrice (-hiss y) (S.beats * C.lamp.L)
  shift : ExactPrice (tilt y - hiss y) (S.turn * C.lamp.D)

/-- Shapes and spacings at meetings.

The unit for s is ε, small even compared to any powers of `margin`.
Flat depth at a new leg has derivative of order ε at the meeting;
specifically we describe this using a bound on the **departure from
the tangent slope in X**, divided by ε. -/
structure Chart (b : Ann K) : Prop where
  clear : ∃ margin, 0 < margin ∧ margin ≤ 1/2 ∧ ExactPrice 0 margin ∧
    C.Separated y b margin ∧
    margin * C.lamp.D^2 ≤ y.nextDial.Ldiam ∧
    margin * y.nextDial.Ldiam ≤ C.lamp.D^2 ∧
    (∀ r, |C.vx r| ≤ margin⁻¹ ∧ |C.bias r| ≤ margin⁻¹) ∧
    ∀ n : ℕ, S.ε < margin^n
  pos : 0 < S.ε
  exact : ExactPrice 0 S.ε
  slot {t t' u} : S.onRay t = S.onRay t' → IntK u →
    Price (slit y) (S.slot t - S.slot t' + u) → t = t'
  angle (t i) :
    let g := C.pane (S.onRay t)
    (S.vx t i - (2*g.κ / g.α)*S.meeting (S.onRay t)) / S.ε ∈ Set.Icc (1:K) 100
  distinct (t i j) : i ≠ j → ExactPrice 0 (S.vx t i - S.vx t j)

/-- Accuracy exponent for a new phase. -/
def newFee : ℝ := 0.08 * d y

/-- Index combining all properties of transaction tables and charges.

`scale` is angular frequency, like the spacetime frequencies in `Carrier`;
ambient dictionary phases themselves are in cycles.
-/
structure Bank (b : Ann K) (mz : K) : Prop where
  count : Price (-100*d y) (tabCard S.Pair)
  pos (t) : 0 < C.ax (S.target t)
  inj : Function.Injective S.target
  len (t) : C.len (S.target t) ≤ 2 * shoot y
  ample (a) : C.len a ≤ shoot y → 0 < C.ax a → ∃ t, S.target t = a

  pay (t) : ∑ i, S.wave t i = C.phase (S.pay t)
  pay_ax (t) : ∑ i, S.pitch t i = C.ax (S.pay t)
  pitch (t i) : IntK (S.pitch t i / mz)

  weight (i) : ExactPrice 0 (S.weight i)
  scale_pos (r) : 0 < S.scale r
  scale (r) : Price (-1.01 * fast y) (S.scale r)
  low (r) : Low (-0.99 * fast y) (S.scale r)
  energy (t i) : Price (newFee y)
    (2*K.pi*(S.wave t i).energy / S.scale (S.onRay t) - S.weight i)
  plane (t i) :
    let r := S.onRay t
    (S.wave t i).Plane b C.lamp (C.pane r) (newFee y) (S.vz r) (S.vx t i)
  lattice (t i) :
    (S.wave t i).Lattice b C.lamp (C.pane (S.onRay t)) y.time.inherited (S.pitch t i)
  degree (t i) : (S.wave t i).trans.totalDegree ≤ c 33
  tail (t i) : Price (-10 * fast y) (S.wave t i).k

structure Roster : Prop where
  count : Price (-200*d y) (tabCard S.Clause)
  ne (c) : S.ax c ≠ 0
  len (c) : S.len c ≤ 2 * long y
  small (c) : Small (S.key c) (long y)
  zero (c) : S.key c mark = 0
  bare (c) : S.atTx c = none ↔ S.key c = 0

  unique {c c'} : S.ray c = S.ray c' → S.ax c = S.ax c' → c = c'
  old {c} : S.atTx c = none → S.ax c = C.ax (S.part c) ∧ S.phase c = C.phase (S.part c)
  new {c t} : S.atTx c = some t →
    S.ray c = S.onRay t ∧
    S.ax c = C.ax (S.part c) + ∑ i, S.key c i * S.pitch t i ∧
    S.phase c = C.phase (S.part c) + ∑ i, S.key c i • S.wave t i

  old_cover (a) : C.ax a ≠ 0 → C.len a ≤ long y →
    ∃ c, S.atTx c = none ∧ S.part c = a
  new_cover (t a k) : C.len a ≤ long y → C.ray a = S.onRay t →
    Small k (long y) → k mark = 0 → k ≠ 0 →
    ∃ c, S.atTx c = some t ∧ S.part c = a ∧ S.key c = k

  flip_ray (c) : S.ray (S.flip c) = S.ray c
  flip_ax (c) : S.ax (S.flip c) = -S.ax c
  flip_len (c) : S.len (S.flip c) = S.len c
  flip_atTx (c) : S.atTx (S.flip c) = S.atTx c
  flip_key (c) : S.key (S.flip c) = -S.key c
  flip_phase (c) : S.phase (S.flip c) = -S.phase c

/-! ## Plane momenta and gaps -/

/-- Normalized unit plane momentum. `z,x` are velocities, so we use
their *negatives* as input transverse covector components. -/
def beam (z x : K) : KV 4 := SW.Rosen.mom 1 ![-z, -x] 1

def oldMom (C : Cast) (r : C.Ray) : KV 4 :=
  beam (C.vz r) (C.vx r)

def trans (t : S.Tx) (i : Leg) : KV 2 :=
  ![-S.vz (S.onRay t), -S.vx t i]

def mom (t : S.Tx) (i : Leg) : KV 4 :=
  Gen.momenta 1 (S.trans t) S.weight i

def chord (t : S.Tx) (k : Charge) : KV 4 :=
  ∑ i, k i • S.mom t i

def lineEnergy (k : Charge) : K :=
  ∑ i, k i * S.weight i

def flat : KMat 4 4 := SW.Rosen.metric 1

/-- Transversality with old ray. -/
def delta (t : S.Tx) (i : Leg) : K :=
  Tree.dot flat (oldMom C (S.onRay t)) (S.mom t i)

structure Gaps : Prop where
  pay (t) : ∑ i, S.mom t i = 0
  delta (t i) : ExactPrice 0 (S.delta t i)
  energy (k) : Small k (2 * tests y) → trim k ≠ 0 →
    ExactPrice 0 (S.lineEnergy k)
  transverse (t k) : Small k (2 * tests y) →
    (∀ i (n : ℤ), trim k ≠ n • note i) →
    ExactPrice 0 (Tree.sq flat (S.chord t k))

/-! ## Rank of the leading soft response -/

/-- Action with the first (plus) polarization at every leg. -/
def action (t : S.Tx) : K :=
  Gen.row 1 1 1 (S.trans t) S.weight Finset.univ 0

/-- Displacement of axial velocity. -/
def yaw (r : C.Ray) : K := S.vz r - C.vz r

def payRow (r : C.Ray) (i : Fin 2) : K :=
  if i = 0 then S.yaw r ^ 2 else S.yaw r

def screen (C : Cast) (r : C.Ray) : Fin 2 → KMat 4 4 :=
  Gen.pol 1 1 ![-C.vz r, -C.vx r]

/-- The soft column, rows rescaled. -/
def column (t : S.Tx) (i : Fin 2) : K :=
  let r := S.onRay t
  Tree.softFactor flat (S.mom t) Finset.univ (oldMom C r) (screen C r i) / S.payRow r i

def mix (a : S.Pair) : KMat 2 2 :=
  Matrix.of fun i j => S.column (a,j) i

structure Rank : Prop where
  action (t) : ExactPrice 0 (S.action t)
  lift : Lifts S.action
  column (t i) : Price 0 (S.column t i)
  det (a) : ExactPrice 0 (S.mix a).det

/-- Basic layout package. Exit preparation and the surrounding
cast/annulus hypotheses are kept separate. -/
structure Clear (b : Ann K) (mz : K) : Prop where
  public_ : S.Public
  clock : S.Clock y b
  chart : S.Chart y b
  bank : S.Bank y b mz
  roster : S.Roster y
  gaps : S.Gaps y
  rank : S.Rank

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
