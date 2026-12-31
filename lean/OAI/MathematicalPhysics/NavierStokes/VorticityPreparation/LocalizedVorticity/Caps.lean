module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PacketScoreEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TraceDefinition
public import OAI.Analysis.Calculus.JetBounds.Holder
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Register


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open Analysis.AsymptoticField Set Metric Filter
open scoped ContDiff Topology FastNormed FastVector

/-!
## Scale convention for the packet software kit

Caps are the chamber-wide parameters. Analytic arguments internal to
one chamber may use fixed-depth derivative estimates with prices
growing with the order. This applies up to `c.depth`, **standard**
when granting capabilities via `ForCaps`. It is part of Caps so
that the capabilities can subsequently be *used* through all
standard orders (saturation).
-/

structure Caps extends Room where
  /-- Grid parameter of the cells. Governs jump accuracy. -/
  N : ℝ
  /-- Service-level parameter. -/
  M : ℝ
  /-- Smallest E. -/
  E0 : ℝ
  depth : ℕ
  outer : ℝ
  proxyRad : ℝ
  pay : ControlBudget

namespace Caps

variable (c : Caps)

abbrev seated (A : Set R3) : ControlBudget := { c.pay with seat := A }

abbrev Allows (E : ℝ) : Prop := c.E0 ≤ E ∧ E ≤ c.V ^ (1e-40 : ℝ)

abbrev cell (E : ℝ) (badge : Set R3 := ∅) : Cell where
  badge := badge
  lean := true
  toRoom := c.toRoom
  N := c.N
  h := c.V ^ (-2 / 3 : ℝ) * E
  E := E

/-- Superpolynomial budgets measuring signal sizes, accuracy and
gain, indexed in ten-thousandths. Use at literals 1 to 1000000. -/
def u (i : ℕ) := Real.exp (c.M ^ ((i : ℝ) / 10000))

/-- Larger scale for tails and jumps, in millionths. -/
def j (i : ℕ) := Real.exp (c.N ^ ((i : ℝ) / 1000000))

abbrev high := c.u 1
abbrev Q := c.u 10000
abbrev X := c.u 1000
abbrev D := c.j 8000
abbrev W := c.u 50

/-- Price per stage of an order-`k` estimate (capped past `depth`
for easy comparison with superpolynomial costs). -/
def tax (k : ℕ) := c.V ^ (1e30 * ((min k c.depth : ℕ) + 1 : ℝ))

theorem tax_eq {k} (hk : k ≤ c.depth) :
    c.tax k = c.V ^ (1e30 * (k + 1 : ℝ)) := by rw [tax, min_eq_left hk]

structure Core : Prop where
  paid : c.pay.Good
  L : c.pay.L = c.L
  round : c.pay.seat = closedBall 0 c.outer
  supports : c.pay.S ⊆ closedBall 0 (c.L / 8)
  radial : ∀ {f g}, c.pay.pose f g → ∀ x, |‖f x‖ - ‖x‖| ≤ 1
  outer : 1 ≤ c.outer ∧ c.outer ≤ c.L / 8
  space : 1000 ≤ c.L ∧ c.L ≤ c.E0 ^ (1e-40 : ℝ)
  pay : 10 ^ 100 ≤ c.pay.P ∧ c.pay.P ≤ c.E0 ^ (1e-40 : ℝ)
  proxy :
    c.E0 ^ (-1e-40 : ℝ) ≤ c.proxyRad ∧ c.proxyRad ≤ c.pay.P ^ (-100 : ℝ)
  M : 1 ≤ c.M ∧ c.M ≤ c.N ^ (1e-40 : ℝ)
  N : 1 ≤ c.N ∧ c.N ≤ c.E0 ^ (1e-40 : ℝ)
  E0 : 1 ≤ c.E0 ∧ c.E0 ≤ c.V ^ (1e-40 : ℝ)
  V : 1 ≤ c.V
  min_depth : 100 ≤ c.depth

/-- Growth facts to pay finite constants and do arithmetic on currencies.
Often used as a hypothesis, so costs can be checked where they arise. -/
class Funds : Prop extends Core c where
  large : 2 ≤ c.M ^ (1e-100 : ℝ)
  log : Real.log c.V ≤ c.M ^ (1e-40 : ℝ)
  depth : (c.depth : ℝ) ≤ c.M ^ (1e-40 : ℝ)
  read_fee : readCost ≤ c.M
  kernel_fee : shellC 3 * newtonC ≤ c.M

theorem read_fee [c.Funds] : readCost ≤ c.M := Funds.read_fee

theorem kernel_fee [c.Funds] : shellC 3 * newtonC ≤ c.M := Funds.kernel_fee

end Caps

structure CapsScale [Scale] (c : RepresentativeSequence Caps) : Prop where
  core : Ev i, (c i).Core
  grows_M : Grows fun i => (c i).M
  poly : PolyGrowth fun i => (c i).V
  depth : ∃ k, Ev i, (c i).depth = k

/-- Available at scale. -/
def ForCaps (P : Caps → Prop) : Prop :=
  ∀ [Scale] ⦃c⦄, CapsScale c → Ev i, P (c i)

namespace ForCaps

variable {P Q : Caps → Prop}

theorem and (h : ForCaps P) (k : ForCaps Q) :
    ForCaps fun c => P c ∧ Q c :=
  fun hc => (h hc).and (k hc)

theorem mono (h : ForCaps P) (k : ∀ c, P c → Q c) : ForCaps Q :=
  fun hc => (h hc).mono fun _ => k _

end ForCaps

/-! ## Chamber weather ranges -/

abbrev Caps.Mild (c : Caps) (E : ℝ) (I : Set ℝ) (e : Env) :=
  Env.Small c.toRoom (E ^ (-3.995 : ℝ)) I e

/-- Tighter, no-badge subdomain of Spring. -/
abbrev Caps.Cool (c : Caps) (E : ℝ) (I : Set ℝ) (e : Env) :=
  e.Charged c.toRoom ∅ (E ^ (-3.992 : ℝ)) (E ^ (-3.992 : ℝ) / c.V)
    (E ^ (-3.992 : ℝ) / c.V) I

/-- Range of environments for firing a basic tile. -/
abbrev Caps.Spring (c : Caps) (B : Set R3) (E : ℝ) (I : Set ℝ) (e : Env) : Prop :=
  e.Charged c.toRoom B (E ^ (-3.991 : ℝ)) (E ^ (-3.991 : ℝ) / c.V)
    (c.V ^ (-0.36 : ℝ)) I

/-- Coarse ceiling for ambient estimates. -/
structure Caps.Calm (c : Caps) (I : Set ℝ) (e : Env) : Prop extends e.Regular c.toRoom I where
  viscosity : ∀ t, ‖e.ζ c.toRoom t‖ ≤ 1 / 2
  speed : ∀ t ∈ I, SupLe (e.w t) c.V

structure Env.Agrees (I : Set ℝ) (e e' : Env) : Prop where
  w : Set.EqOn e.w e'.w I
  ν : Set.EqOn e.ν e'.ν I

/-- Clipping the weather to a (right-open) interval; for ordinary
paths and proxies one can just use `Set.indicator`. -/
def Caps.clip (c : Caps) (I : Set ℝ) (e : Env) : Env := by
  classical
  exact ⟨I.indicator e.w, fun t => if t ∈ I then e.ν t else (c.V ^ 2)⁻¹⟩

/-!
## Packet boards

The address space ι will be finite; we do not depend on an enumeration.

Each entry has its own cell length and port center, support radius
(in those cell coordinates), and positive fee **in physical vorticity
units**. A payload is an array of cell-coordinate packet profiles, in
units of the corresponding fee.
-/

section

@[ext] structure Board (ι : Type) where
  port : ι → Port
  fee : ι → ℝ
  rad : ι → ℝ

variable {ι κ : Type}

def Cell.board (p : Cell) (centers : ι → R3) (fee rad : ℝ) : Board ι where
  port i := p.port (centers i)
  fee _ := fee
  rad _ := rad

namespace Board

def empty [IsEmpty ι] : Board ι where
  port := isEmptyElim
  fee := isEmptyElim
  rad := isEmptyElim

variable (A : Board ι)

def map (f : κ → ι) : Board κ where
  port := A.port ∘ f
  fee := A.fee ∘ f
  rad := A.rad ∘ f

def sum (B : Board κ) : Board (ι ⊕ κ) where
  port := Sum.elim A.port B.port
  fee := Sum.elim A.fee B.fee
  rad := Sum.elim A.rad B.rad

def grow (K : ℝ) : Board ι := { A with rad := fun i => K * A.rad i }

def shifted (z : R3) : Board ι :=
  { A with port := fun i => { A.port i with center := z + (A.port i).center } }

def Has (x : ι → VF) : Prop := ∀ i, IsPacket (A.rad i) (x i)

/-- Physical load at given marks. -/
def load (c : Caps) (α : ι → ℂ) (x : ι → VF) : VF :=
  ∑' i, (α i * (A.fee i : ℂ)) • (A.port i).packet c.toRoom (x i)

abbrev weight (c : Caps) (x : ι → VF) : VF := A.load c 1 x

def extract (K : ℝ) (f : VF) : ι → VF :=
  fun i => (A.fee i)⁻¹ • (A.port i).extract (K * A.rad i) f

structure OK (c : Caps) : Prop where
  h (i) : c.V ^ (-0.667 : ℝ) ≤ (A.port i).h ∧ (A.port i).h ≤ c.V ^ (-0.6666 : ℝ)
  rad (i) : 1 ≤ A.rad i ∧ A.rad i ≤ c.V ^ (0.00001 : ℝ)
  center (i) : ‖(A.port i).center‖ ≤ c.L / 8
  fee (i) : c.Q ^ (-2 : ℝ) ≤ A.fee i ∧ A.fee i ≤ c.V
  card : (Nat.card ι : ℝ) ≤ c.V ^ 10

def Apart : Prop :=
  ∀ i j, i ≠ j →
    20 * A.rad i * (A.port i).h + 20 * A.rad j * (A.port j).h <
      dist (A.port i).center (A.port j).center

def Within (S : Set R3) : Prop :=
  ∀ i, closedBall (A.port i).center (A.rad i * (A.port i).h) ⊆ S

theorem load_eq [Fintype ι] (c : Caps) (α x) :
    A.load c α x = ∑ i, (α i * (A.fee i : ℂ)) • (A.port i).packet c.toRoom (x i) :=
  tsum_fintype _

end Board

end

/-! ## Prices for smooth inputs and outputs -/

abbrev Jets (k : ℕ) (A : ℝ) (f : VF) : Prop :=
  JetBoundOn k 1 1 f univ A

abbrev Silky (k : ℕ) (θ A : ℝ) (f : VF) : Prop :=
  HolderJetOn k θ 1 f univ A

def Pace (I : Set ℝ) (k : ℕ) (A : ℝ) (f : ℝ → VF) : Prop :=
  ∀ t ∈ I, Jets k A (f t)

/-- Allowed duration range for heating operations. -/
abbrev Caps.Length (c : Caps) (d : ℝ) : Prop :=
  c.V ^ (-9000 : ℝ) ≤ d ∧ d ≤ 1

structure MotionSchedule.Regular (c : Caps) (S : MotionSchedule) : Prop where
  reg : CxRPer ∞ c.L S.H S.I
  div : ∀ t ∈ S.I, coordDivergence (S.H t) = 0
  jet (k) : ∀ t ∈ S.I, JetBoundOn k 2 c.pay.P⁻¹ (S.H t) univ c.pay.P

structure Grade (c : Caps) (S : MotionSchedule) : Prop extends MotionSchedule.Regular c S where
  length : c.Length (S.b - S.a)

namespace Caps

/-- A smooth velocity sliced in time (with spatial estimates). -/
structure IsProxy (c : Caps) (I : Set ℝ) (q : ℝ → VF) (δ : ℝ) : Prop where
  reg : CxRPer ∞ c.L q I
  div : ∀ t ∈ I, coordDivergence (q t) = 0
  bc : Pace I 1 δ q

/-- Price range of proxies at interfaces of the SDK. -/
abbrev Proxy (c : Caps) (I : Set ℝ) (q : ℝ → VF) : Prop :=
  c.IsProxy I q (c.E0 ^ (-5 : ℝ) / c.V)

/-- Long-range Biot–Savart component. -/
def project (c : Caps) (f : VF) : VF :=
  biotSavart c.L f - biotSavart c.proxyRad f

abbrev proxyOf (c : Caps) (J : ℝ → VF) : ℝ → VF :=
  fun t => c.project (J t)

end Caps

/-!
## Disclosing vorticity: the auxiliary trajectory

Think of J as a small piecewise exact evolution; K removes the tiny seams.
That is, K is a continuous path whose **right derivative** is the
one given by the equation at J. The increment accounting below
allows abstracting away all the cuts and still controlling high
derivatives.
-/

structure Continuation (c : Caps) (S : MotionSchedule) (e : Env) (J K : ℝ → VF) : Prop where
  reg : CxPer ∞ c.L K S.I
  div : ∀ t ∈ S.I, coordDivergence (K t) = 0
  start : K S.a = J S.a
  pde : HasDtR K (fun t x =>
    e.ν t • coordLaplacian (J t) x - lieTwo (induced c.L (S.drift e) J t) (J t) x) S.I
  correction : ∀ t ∈ S.I, SupLe (K t - J t)
    (c.Q ^ (-0.4 : ℝ) * ((S.b - S.a) * c.V ^ (10000 : ℝ) - 1))
  increment {k : ℕ} {A : ℝ} :
    Pace S.J k A J → ∀ t ∈ S.I,
      Jets k (A * (S.b - S.a) * c.V ^ (10000 : ℝ)) (K t - K S.a)

structure Trajectory (c : Caps) (S : MotionSchedule) (e : Env) (J : ℝ → VF) : Prop where
  span : S.a < S.b
  reg : CxRPer ∞ c.L J S.I
  div : ∀ t ∈ S.I, coordDivergence (J t) = 0
  left (x : R3) : ContinuousWithinAt (fun t => J t x) S.I S.b
  limit : ∀ t ∈ Ioc S.a S.b, ∃ g : VF, SpatiallyPeriodic ∞ c.L g ∧
    ∀ k, Tendsto (fun s => bcNorm k (J s - g)) (𝓝[<] t) (𝓝 0)
  continues : ∃ K, Continuation c S e J K

/-- Leak budget in the solver interface. -/
abbrev Caps.Light (c : Caps) (E : ℝ) : VF → Prop :=
  Through c.L (E ^ (-0.005 : ℝ)) (E ^ (-0.005 : ℝ) / c.V)
    (E ^ (-85 : ℝ) / c.V)

/-- Leakage outside the outer seat. -/
def Caps.Tail (c : Caps) (f : VF) : Prop :=
  ∀ x ∈ perBox c.L, c.outer + 4 ≤ ‖x‖ → ‖f x‖ ≤ Real.exp (-(c.V ^ (0.01 : ℝ)))

structure Radiant (c : Caps) (E : ℝ) (S : MotionSchedule) (e : Env) (J : ℝ → VF) : Prop
    extends Trajectory c S e J where
  through : ∀ t ∈ S.I, c.Light E (J t)
  tail : ∀ t ∈ S.I, c.Tail (J t)

/-- With small seams at both ends. -/
structure Radiant.Plain (c : Caps) (E : ℝ) (S : MotionSchedule) (e : Env) (J : ℝ → VF) : Prop
    extends Radiant c E S e J where
  start : SupLe (J S.a) (c.Q ^ (-0.45 : ℝ))
  finish : SupLe (J S.b) (c.Q ^ (-0.45 : ℝ))

/-!
## Tile semantics

One tile is just one uncut chamber evolution, with offline passenger
readings. Each port is attached to a bus (`σ` is their index set).
All fields on the bus use the same mark. If α is the array of marks:
* actual payload x starts the chamber with each port's field
  multiplied by its bus's mark (as well as its own fee),
* output y is extracted at each port from the **passenger**
  from its own bus, evolved by the same velocity **without**
  the mark (so idle stores, dark receivers, etc., are available
  even when physically invisible).

`Fired` verifies that the passenger output fields are all well
accounted for by this extraction, and supplies through estimates.
This formulation has strong exact linearities built in. In
particular dark traffic (on mark-zero buses) has no effect on
emission or any outputs except on the same bus.
-/

structure Tile (ι κ σ : Type) where
  A : Board ι
  B : Board κ
  src : ι → σ
  dst : κ → σ
  score : MotionSchedule

namespace Tile
variable {ι κ σ : Type}

/-- Bus selector. -/
def select (p : ι → σ) (b : σ) (i : ι) : ℂ := by
  classical exact if p i = b then 1 else 0

theorem norm_select (p : ι → σ) (b i) : ‖select p b i‖ ≤ 1 := by
  unfold select
  split <;> simp

variable (T : Tile ι κ σ) (c : Caps) (e : Env) (x : ι → VF) (α : σ → ℂ)

def inp : VF := T.A.load c (α ∘ T.src) x

abbrev emit := run c.toRoom T.score e (T.inp c x α)

abbrev velocity := wind c.toRoom T.score e (T.inp c x α)

abbrev test (b : σ) :=
  probe c.toRoom T.score e (T.inp c x α)
    (T.A.load c (select T.src b) x)

def out (j : κ) : VF :=
  T.B.extract 1 (T.test c e x α (T.dst j) T.score.b) j

structure Fired (rate : VF → Prop) : Prop where
  plays : Plays c.toRoom T.score e (T.inp c x α)
  through : ∀ t ∈ T.score.I, rate (T.emit c e x α t)
  gain : Gain c.L e.ν (T.velocity c e x α) T.score.a T.score.b (c.u 30000)
  close (b : σ) : SupLe
    (T.test c e x α b T.score.b - T.B.load c (select T.dst b) (T.out c e x α))
    (c.j 8300)⁻¹

/-- Stronger price allowing some extra storage. Compare
`Fired` at rate `c.Light E`. -/
abbrev Fires (E : ℝ) :=
  T.Fired c e x α (Through c.L (E ^ (-0.009 : ℝ)) (E ^ (-0.009 : ℝ) / c.V)
    (E ^ (-90 : ℝ) / c.V))

/-- Common layout hypotheses for tile semantics theorems. -/
structure Ready : Prop where
  grade : Grade c T.score
  inlet : T.A.OK c
  outlet : T.B.OK c
  apart : T.B.Apart
  card : (Nat.card σ : ℝ) ≤ c.V ^ 20

end Tile

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
