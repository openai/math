module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Register
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ChamberVorticitySolutions
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Pulse
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Algebra


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity.Arithmetic

/-!
## Layout and instructions for arithmetic and stable storage

See Paper I "Arithmetic with scalar packets". Each site has a stack of
occupied lanes. Sites participate in parallel. A basic instruction
copies the top item, adds or multiplies two items, or restores the signs
on a stack of bits. Additionally there can be idle lanes in an arithmetic
instruction. All lanes can be rearranged between source and destination.

We give two versions of the reference transfers: whole-lane and
per-arrow. Each arrow carries a vorticity component from one input lane
to one output lane. Addition has two arrows ending at the top output;
multiplication has just one, carrying from the receiver lane (the other
input, called the source, feeds back through the equation for the
velocity).
-/

/-- Sparse arrangement of sites (in physical coordinates). -/
structure Sites (N h gap R : ℝ) {α : Type} (c : α → R3) : Prop where
  bound (a) : ‖c a‖ ≤ R
  grid (a i) : ∃ k : ℤ, c a i = N ^ 2 * h * k
  sep (a b) (hne : a ≠ b) : h * gap ≤ dist (c a) (c b)

/-- Lanes within a site (offsets measured in cells). -/
structure Lanes (N : ℝ) {n : ℕ} (u : Fin n → R3) : Prop where
  count : n ≤ N ^ (0.004 : ℝ)
  bound (i) : ‖u i‖ ≤ N ^ 2 / 20
  grid (i j) : ∃ k : ℤ, u i j = N * k
  inj : Function.Injective u

def place (h : ℝ) {α ι : Type} (c : α → R3) (u : ι → R3) (j : α × ι) : R3 :=
  c j.1 + h • u j.2

/-- Operations, in parallel across sites. The stack top has index 0. -/
inductive Op
  /-- Copy the top item. `n` idle. -/
  | copy (n : ℕ)
  /-- Replace the top two items by a linear combination. `n` idle. -/
  | sum (n : ℕ) (a b : ℝ)
  /-- Product: top (receiver) times second (source). `n` idle. -/
  | product (n : ℕ)
  /-- Restore `n` signs, stored at levels `κ`. -/
  | restore (n : ℕ) (κ : Fin n → ℝ)

namespace Op

abbrev nin : Op → ℕ
  | copy n => n + 1
  | sum n .. | product n => n + 2
  | restore n .. => n

abbrev nout : Op → ℕ
  | copy n => n + 2
  | sum n .. | product n => n + 1
  | restore n .. => n

abbrev edges : Op → ℕ
  | copy n | sum n .. => n + 2
  | product n => n + 1
  | restore n .. => n

abbrev Input (g : Op) := Fin g.nin
abbrev Output (g : Op) := Fin g.nout
abbrev Edge (g : Op) := Fin g.edges

local infixr:67 " +:: " => Matrix.vecCons

def src (g : Op) : g.Edge → g.Input :=
  match g with
  | copy .. => 0 +:: id
  | product .. => 0 +:: fun i => i.succ.succ
  | sum .. | restore .. => id

def dst (g : Op) : g.Edge → g.Output :=
  match g with
  | sum .. => 0 +:: id
  | copy .. | product .. | restore .. => id

/-- Ideal value at an output. -/
def eval (g : Op) : (g.Input → ℂ) → g.Output → ℂ :=
  match g with
  | copy .. => fun x => x 0 +:: x
  | sum _ a b => fun x =>
    (a * x 0 + b * x (Fin.succ 0)) +:: fun i => x i.succ.succ
  | product .. => fun x =>
    (x 0 * x (Fin.succ 0)) +:: fun i => x i.succ.succ
  | restore .. => fun x i => (3 * x i - x i ^ 3) / 2

/-- Ideal value on an edge. -/
def sends (g : Op) : (g.Input → ℂ) → g.Edge → ℂ :=
  match g with
  | copy n => (copy n).eval
  | sum _ a b => fun x =>
    a * x 0 +:: b * x (Fin.succ 0) +:: fun i => x i.succ.succ
  | product n => (product n).eval
  | restore n κ => (restore n κ).eval

/-- Restrictions on constants (sum) or prescribed levels (restore). -/
def fits (g : Op) (bound floor : ℝ) : Prop :=
  match g with
  | sum _ a b => |a| ≤ bound ∧ |b| ≤ bound
  | restore _ κ => ∀ i, κ i ∈ Set.Icc floor 1
  | _ => True

end Op

/-! ## Registers

A value is stored in a continuous packet of vorticity (solenoidal in
the distributional sense), in cell units. The scalar readout admits a
section `write` into canonical profiles. Arrays use the maximum of
`regNorm`.
-/

/-- Space of packets. Support radius `p.regRad` is `p.N ^ 0.1`. -/
abbrev IsState (p : Cell) (f : VF) : Prop :=
  WeakPacket p.regRad f

def write (r : Register) (z : ℂ) : VF :=
  z • r.profile

def weightNorm (f : VF) : ℝ :=
  ⨆ x, (1 + ‖x‖) ^ 6 * ‖f x‖

/-- As in `write:norm`: max of absolute scalar reading and cost of the
shape error. -/
def regNorm (r : Register) (f : VF) : ℝ :=
  max ‖r.read f‖ (weightNorm (f - write r (r.read f)))

/-- Calibrated register. `Good` also includes sup estimates versus the
Gaussian dipole and fixed scalar probe (`readChi`). Its radius parameter
here is 1/128 of the nominal N (we use a finer lattice internally).
`C₀` is absolute. -/
structure Calibrated (p : Cell) (r : Register) (C₀ : ℝ) : Prop
    extends r.Good (p.N / 128) where
  state (z : ℂ) : IsState p (write r z)
  read (z : ℂ) : r.read (write r z) = z
  norm (z : ℂ) : regNorm r (write r z) = ‖z‖
  equiv (f) : IsState p f →
    regNorm r f ≤ C₀ * weightNorm f ∧ weightNorm f ≤ C₀ * regNorm r f

variable {ι α : Type}

def Arrays (p : Cell) (ι : Type) : Set (ι → VF) :=
  {X | ∀ i, IsState p (X i)}

/-- Max array norm; on finite arrays. -/
def arrayNorm (r : Register) (X : ι → VF) : ℝ :=
  ⨆ i, regNorm r (X i)

/-! ## The chamber -/

abbrev Command := ℝ → R3 → R3

/-- Extended pulses with aperture `W`, cost `P` (jet bounds of Gevrey
order two). Pulse profile `β` is shared. Slot lengths at least `1/P`;
disjoint open slots within `(a, b)` and zero outside them
(in particular `Pulsed.rest`). -/
structure Train (β : ℝ → ℝ) (W P a b : ℝ) (H : Command) : Prop where
  supported (t x) : 8 * W < ‖x‖ → H t x = 0
  div (t) : coordDivergence (H t) = 0
  /-- The instrument and its scalar may depend on time. The equality holds throughout the
  ball of radius `W`. -/
  single_instrument (t) : H t ∈ PotentialSynthesis.BasicOn (Metric.ball 0 W)
  pulses : PotentialSynthesis.Pulsed β a b P H
  smooth : ContDiff ℝ ∞ (Function.uncurry H)
  cost (k z) : JetBoundAt k 2 P⁻¹ (Function.uncurry H) z P

/-- On the workspace each instantaneous field agrees with the gradient of a harmonic
polynomial of degree at most three. -/
theorem Train.harmonic {β : ℝ → ℝ} {W P a b : ℝ} {H : Command}
    (h : Train β W P a b H) (t : ℝ) : H t ∈ PotentialSynthesis.HarmOn (Metric.ball 0 W) :=
  PotentialSynthesis.BasicOn_subset_HarmOn _ (h.single_instrument t)

/-- Disturbances. For viscosity changes, globally defined,
right-continuous in time (e.g., a constant). External wind `w`
bounded-measurable in time, spatially C¹; representatives with
bounds holding everywhere on the interval. -/
structure Light (p : Cell) (δ : ℝ) (I : Set ℝ) (e : Env) : Prop where
  meas : MeasPer 1 p.L e.w I
  div : ∀ t ∈ I, coordDivergence (e.w t) = 0
  bound : ∀ t ∈ I, bcNorm 1 (e.w t) ≤ δ / p.V
  cont : ContinuousOnR e.ν univ
  visc : ∀ t, ‖e.ζ p.toRoom t‖ ≤ δ

abbrev calm (p : Cell) (B : ℝ) := B * p.E ^ (-4 : ℤ)

/-- Allowed disturbances (Paper I `stroke:perturb`). -/
abbrev Weather (p : Cell) (B : ℝ) :=
  Light p (calm p B)

def RealWeather (I : Set ℝ) (e : Env) : Prop :=
  (∀ t, (e.ν t).im = 0) ∧ ∀ t ∈ I, RealVF (e.w t)

/-! ### Componentwise evolution

As in stroke:equation, in normalized units throughout.

A packet at level κ represents vorticity
`unit * κ • pack center profile`, with velocity source coefficient
say c. Divide its equation through by `unit * κ`, so the component
has initial value just the translated and scaled profile, `pack center profile`.

Thus the **only** weight appearing below is `m = κ * c`. For
addition the summands must be in common units if one wants to add
the actual trimmed packets; both may have arbitrary source coefficients.
The level of an output is that of its incoming arrow(s) — so in
particular a product has the level of its receiver.

`Flux.Solution` is a mild vorticity equation, including incompressibility.
For low regularity we place the curl on the heat side. It is on the torus,
also for the velocity source law `bs`, which uses a cut-off Newtonian kernel
(short distances: Euclidean Biot–Savart).
-/

section Run
variable [Fintype ι]

/-- Command plus disturbance. -/
def imposed (p : Cell) (H : Command) (e : Env) : ℝ → VF :=
  (fun t x => ofRealVec ℂ (periodize p.L (H t) x)) + e.w

/-- Total velocity. -/
def flowVelocity (p : Cell) (H : Command) (e : Env) (m : ι → ℂ)
    (w : ι → ℝ → VF) : ℝ → VF :=
  induced p.L (imposed p H e) (fun t => ∑ i, (p.unit * m i) • w i t)

/-- Coupled evolution of the packets initially placed at `d`.
`m` gives weights as explained above. -/
def Runs (p : Cell) (d : ι → R3) (a b : ℝ) (H : Command) (e : Env)
    (m : ι → ℂ) (X : ι → VF) (w : ι → ℝ → VF) : Prop :=
  ∀ i, Flux.Solution p.L e.ν (flowVelocity p H e m w) (w i) (Icc a b) ∧
    w i a = p.pack (d i) (X i)

def blend (p : Cell) (d : ι → R3) (m : ι → ℂ) (X : ι → VF) :=
  ∑ i, (p.unit * m i) • p.pack (d i) (X i)

/-- Weighted sum evolved as a single active vorticity. -/
def response (p : Cell) (d : ι → R3) (a b : ℝ) (H : Command) (e : Env)
    (m : ι → ℂ) (X : ι → VF) : ℝ → VF :=
  Flux.evolve p.L e.ν (imposed p H e) a b (blend p d m X)

/-- The trajectories (on successful execution). One can take them
defined by passive evolution along the active response. -/
def components (p : Cell) (d : ι → R3) (a b : ℝ) (H : Command) (e : Env)
    (m : ι → ℂ) (X : ι → VF) : ι → ℝ → VF :=
  let v := induced p.L (imposed p H e) (response p d a b H e m X)
  fun i => Flux.travel p.L e.ν v a b (p.pack (d i) (X i))

/-- Regardless of how it is found, we require an actual, unique solution
of the coupled problem. -/
structure Successful (p : Cell) (d : ι → R3) (a b : ℝ) (H : Command) (e : Env)
    (m : ι → ℂ) (X : ι → VF) (w : ι → ℝ → VF) : Prop where
  run : Runs p d a b H e m X w
  unique (w') : Runs p d a b H e m X w' → ∀ i, EqOn (w' i) (w i) (Icc a b)
  regular : MeasPer 0 p.L (flowVelocity p H e m w) (Icc a b)
  incompressible : ∀ t ∈ Icc a b, Solenoidal (flowVelocity p H e m w t)

end Run

/-! ## One instruction

Inputs located at `d`, outputs at `d'`. We cut each component separately
at each destination of its arrows and repack in the corresponding lane.
This allows e.g. routing and erasures.

An interval of execution is `[a, b]`; `H` the command; `e` the
environment; `m` the weights. `X` the input array, `w` the trajectories.

"Idle" lanes in a copy/sum/product instruction are data preserved by
that instruction. They're not necessarily empty. Not all geometric
lane positions need participate. And a blank even *within* the array
can be modeled by a zero input.
-/

namespace Op

/-- Transmission along an edge, i.e. localized to one destination
from one input component. Site `s`. Here `extract` performs the terminal
cut: take cell coordinates and trim solenoidally. -/
def edge (g : Op) (p : Cell) (d' : α × g.Output → R3)
    (b : ℝ) (w : α × g.Input → ℝ → VF) (s : α) (k : g.Edge) : VF :=
  (p.port (d' (s, g.dst k))).extract p.regRad (w (s, g.src k) b)

/-- Component's discarded tail. -/
def discard (g : Op) (p : Cell) (d' : α × g.Output → R3)
    (b : ℝ) (w : α × g.Input → ℝ → VF) (s : α) (i : g.Input) : VF :=
  w (s, i) b - ∑ k : g.Edge with g.src k = i,
    p.pack (d' (s, g.dst k)) (g.edge p d' b w s k)

/-- The actual output array after cutting. -/
def result (g : Op) (p : Cell) (d' : α × g.Output → R3)
    (b : ℝ) (w : α × g.Input → ℝ → VF) : α × g.Output → VF :=
  fun (s, j) => ∑ k : g.Edge with g.dst k = j, g.edge p d' b w s k

/-- Weight choices. Unit weight for the source in a product; use
level and source coefficient one. Unit source coefficients
(weight `m` equals level) in restoration. Other source coefficients can
be zero (transparent components). -/
def weights (g : Op) : (g.Input → ℂ) → Prop :=
  match g with
  | product .. => fun m => m (Fin.succ 0) = 1
  | restore _ κ => fun m => ∀ i, m i = κ i
  | _ => fun _ => True

end Op

def accuracy (p : Cell) : ℝ := p.E ^ (-0.01 : ℝ)

/-- Intended shape and reading up to small error. -/
structure Accurate (p : Cell) (r : Register) (Y : VF) (z : ℂ) : Prop where
  state : IsState p Y
  error : regNorm r (Y - write r z) ≤ accuracy p
  scalar : ‖r.read Y - z‖ ≤ accuracy p

namespace Op
variable [Fintype α]

/-- Successful execution and accuracy (of each output; also of each
incoming contribution in a sum). Also, localization at the aperture
and control of discards. -/
structure Correct (g : Op) (p : Cell) (r : Register) (W : ℝ)
    (d : α × g.Input → R3) (d' : α × g.Output → R3)
    (a b : ℝ) (H : Command) (e : Env) (m : α × g.Input → ℂ)
    (X : α × g.Input → VF) (w : α × g.Input → ℝ → VF) : Prop
    extends Successful p d a b H e m X w where
  blank (i) : X i = 0 → ∀ t ∈ Icc a b, w i t = 0
  blank_edge (s k) : X (s, g.src k) = 0 → g.edge p d' b w s k = 0
  outputs (s j) :
    Accurate p r (g.result p d' b w (s, j)) (g.eval (fun i => r.read (X (s, i))) j)
  arrows (s k) :
    Accurate p r (g.edge p d' b w s k) (g.sends (fun i => r.read (X (s, i))) k)
  tail (s i) : SupLe (g.discard p d' b w s i) (p.expTail 0.008)
  exterior (i) : ∀ t ∈ Icc a b, ∀ x ∈ perBox p.L,
    W / 2 ≤ ‖x‖ → ‖w i t x‖ ≤ p.expTail 0.008
  real : RealWeather (Icc a b) e → (∀ i, (m i).im = 0) →
    (∀ i, RealVF (X i)) →
    (∀ i, ∀ t ∈ Icc a b, RealVF (w i t)) ∧
      (∀ j, RealVF (g.result p d' b w j))

/-- Program works for all admissible inputs (budget `B`). -/
def Reliable (g : Op) (p : Cell) (r : Register) (W B : ℝ)
    (d : α × g.Input → R3) (d' : α × g.Output → R3)
    (a b : ℝ) (H : Command) : Prop :=
  ∀ e, Weather p B (Icc a b) e →
    ∀ m, (∀ i, ‖m i‖ ≤ B) → (∀ s, g.weights (fun i => m (s, i))) →
    ∀ X ∈ Arrays p _, arrayNorm r X ≤ B →
      g.Correct p r W d d' a b H e m X (components p d a b H e m X)

end Op

/-! ## Restoring signs -/

def center (r : Register) (b : ι → ℂ) : ι → VF :=
  fun i => write r (b i)

/-- The array can store every assignment of signs ±1. Furthermore,
positions can be left **blank** (denoted by 0). This does not mean we
support error-correction of zeros; a blank doesn't even have a packet
(modeled by the zero profile throughout). -/
def alphabet (b : ι → ℂ) : Prop := ∀ i, b i = 0 ∨ b i = 1 ∨ b i = -1

/-- If not using blanks, all arrays. -/
def arraysOn (p : Cell) (b : ι → ℂ) : Set (ι → VF) :=
  {X | X ∈ Arrays p ι ∧ ∀ i, b i = 0 → X i = 0}

def ballRadius : ℝ := 1 / 100

/-- Closed ball about `center`. -/
def signBall (p : Cell) (r : Register) (b : ι → ℂ) : Set (ι → VF) :=
  {X | X ∈ arraysOn p b ∧ arrayNorm r (X - center r b) ≤ ballRadius}

/-- One restoration round. -/
def round [Fintype α] (p : Cell) {m : ℕ} (κ : Fin m → ℝ)
    (d : α × Fin m → R3) (a b : ℝ) (H : Command) (e : Env)
    (X : α × Fin m → VF) : α × Fin m → VF :=
  let w := components p d a b H e (fun j => κ j.2) X
  (Op.restore m κ).result p d b w

/-- `F e` will be the array map of one restoration round.
`B` is the input (and environment) budget.
`safe` ensures the execution guarantees in `Reliable` apply.
The iteration may have additive errors `err`. -/
structure Stability (p : Cell) (r : Register) (B : ℝ) (I : Set ℝ)
    (F : Env → (ι → VF) → (ι → VF)) : Prop where
  safe (b : ι → ℂ) : alphabet b → center r b ∈ signBall p r b ∧
    ∀ X ∈ signBall p r b, arrayNorm r X ≤ B
  contraction (b e) : alphabet b → Weather p B I e →
    ∀ X ∈ signBall p r b, ∀ Y ∈ signBall p r b,
    arrayNorm r (F e X - F e Y) ≤ arrayNorm r (X - Y) / 2
  restored (b) (e : ℕ → Env) (err X : ℕ → (ι → VF)) (ε : ℝ) :
    alphabet b → (∀ k, Weather p B I (e k)) →
    ε ≤ ballRadius / 4 →
    (∀ k, err k ∈ arraysOn p b ∧ arrayNorm r (err k) ≤ ε) →
    X 0 ∈ signBall p r b →
    (∀ k, X (k + 1) = F (e k) (X k) + err k) →
    ∀ k, X k ∈ signBall p r b ∧
      arrayNorm r (X k - center r b) ≤
        ballRadius / 2 ^ k + 2 * ε + 2 * accuracy p

/-! ## Result -/

/-- Set up a bank operated at cell scales `p`.

* We support arbitrary allowed layouts within array radius `R`.
* Arithmetic and restoration, with routing (act on the top of each
  stack and carry idle entries). The `restore` operation approximates
  the restoring cubic, on arbitrary data in the input budget.
* Stable storage: use one fixed program (and fixed levels by lane)
  repeatedly to store signs; tolerance to additive errors uniform for
  any number of rounds.

The duration of an operation (or one round) is chosen by the user from
`[1/B, 1]`.
`B` is a budget parameter for the hypotheses and `floor` a lower bound
on storage levels. -/
structure Capabilities (p : Cell) (β : ℝ → ℝ) (r : Register)
    (R W P B floor : ℝ) : Prop where
  instructions {α : Type} [Fintype α] (g : Op) (c : α → R3)
      (u : g.Input → R3) (v : g.Output → R3) (a b : ℝ) :
    Sites p.N p.h (p.E ^ 24) R c → Lanes p.N u → Lanes p.N v →
    g.fits B floor → b - a ∈ Icc B⁻¹ 1 →
    ∃ H, Train β W P a b H ∧
      g.Reliable p r W B (place p.h c u) (place p.h c v) a b H
  storage {α : Type} [Fintype α] {m : ℕ} (c : α → R3)
      (u : Fin m → R3) (κ : Fin m → ℝ) (a b : ℝ) :
    Sites p.N p.h (p.E ^ 24) R c → Lanes p.N u →
    (∀ i, κ i ∈ Icc floor 1) → b - a ∈ Icc B⁻¹ 1 →
    let d := place p.h c u
    ∃ H, Train β W P a b H ∧
      (Op.restore m κ).Reliable p r W B d d a b H ∧
      Stability p r B (Icc a b) (round p κ d a b H)

/-- Cell parameters of Paper I stroke:setup. `N` is the nominal pitch.
Cell length can include any additional power `n^γ`, `|γ| ≤ A`. -/
def bank (η K n γ : ℝ) (N : ℕ) (L : ℝ) : Cell :=
  let V := n ^ K
  let E := V ^ η
  { V := V
    E := E
    N := N
    h := n ^ γ * V ^ (-2 / 3 : ℝ) * E
    L := L }

/-- Paper I, arithmetic and stable storage.

`A` arbitrarily large. The workspace (aperture `W`) may cost an
arbitrarily small power of n relative to the radius `R` allotted for
the array of sites. Choose them from polynomial ranges; choose the
period allowing room for compact motions. `L` is in particular large
enough for Euclidean interactions throughout the aperture and
motion support.

The pulse cost exponent is fixed before `K`. Polynomial budgets
`n^A` for disturbance prefactors, normalized inputs, weights and sum
constants. Restoration at any levels between `V^-A` and `1`, repeated
across sites. Recovery error up to the arithmetic error
`E^(-0.01) = V^(-0.01 * η)`. -/
def ArithmeticAndStableStorage : Prop :=
  ∃ β, PotentialSynthesis.Profile β ∧
  ∃ C₀ : ℝ, ∃ reg : ℕ → Register, ∀ A : ℝ, 2 ≤ A →
  ∀ η ∈ Ioc 0 (0.00001 : ℝ), ∃ C : ℝ, ∀ᶠ K : ℝ in atTop,
    ∀ d ∈ Ioc (0 : ℝ) 1,
    ∀ᶠ n : ℝ in atTop,
    ∀ N : ℕ, (N : ℝ) ∈ Icc (n ^ d) (n ^ A) →
    ∀ γ ∈ Icc (-A) A,
    ∀ R ∈ Icc (n ^ (-A)) (n ^ A),
    ∀ W ∈ Icc (n ^ d * R) (n ^ (2 * A)),
    ∀ L ∈ Icc (1000 * W) (n ^ (3 * A)),
    let p := bank η K n γ N L
    let r := reg N
    Calibrated p r C₀ ∧
      Capabilities p β r R W (n ^ C) (n ^ A) (p.V ^ (-A))

end VorticityPreparation.LocalizedVorticity.Arithmetic

end

end OAI.MathematicalPhysics.NavierStokes
