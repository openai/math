module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Interior stability and launch: formulation on a torus

We use the spatial 3-torus as a convenient extension of the chamber disk.
We evolve cycle by cycle, cutting down Cauchy data at each seam to discard
any contamination of the estimates by the dynamics outside the disk.
On the disk where the cutoff is idle we have actual smooth solutions
across the seams.

A `Plant` is centered on the calibrated prototype. The unknown is the
deviation in metric variables. Besides the cycle settings there can be
parameters read with a delay, and a scalar state updated at the seams
(for a cosmological term).

The stability criteria here are used in place of some more detailed
conclusions in Vu2–3.

* A high but **finite** precision reserve suffices.
* We ask for decay by a small factor over a variable number of cycles, just
  at a single high wave level (and accompanying stability bounds).
* Additionally we ask for a qualitative high-derivative statement: no runaway
  (super-polynomial) growth by concentration in the principal symbol.
* The criteria allow a principal perturbation, controlled through level m−1
  in estimates at wave level m.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise

open PDE

local notation "X" => V 4
local notation "Y" => V 3
local notation "Z" => V 10

section Norms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth spatially periodic on a slab. -/
structure Regular (I : Set ℝ) (w : X → E) : Prop where
  per : PerOn I w
  smooth : ContDiffOn ℝ ∞ w (slab I)

/-- Spatial norm. -/
def spNorm (m : ℕ) (w : Y → E) : ℝ :=
  (Gauge.L2 vol).norm (jnorm m w)

/-- Norm on a time slice including time derivatives. -/
def atNorm (m : ℕ) (w : X → E) (t : ℝ) : ℝ :=
  (Gauge.L2 vol).norm (slice (jnorm m w) t)

/-- Slab norm, used on fixed compact slabs with smooth periodic neighborhoods. -/
def full (J : Set ℝ) (m : ℕ) (w : X → E) : ℝ :=
  sSup (atNorm m w '' J)

abbrev State (E : Type) := (Y → E) × (Y → E)

structure GoodState (d : State E) : Prop where
  per₁ : IsPeriodic d.1
  per₂ : IsPeriodic d.2
  smooth₁ : ContDiff ℝ ∞ d.1
  smooth₂ : ContDiff ℝ ∞ d.2

def state (w : X → E) (t : ℝ) : State E :=
  (slice w t, slice (pd 0 w) t)

def cut (χ : Y → ℝ) (d : State E) : State E :=
  (χ • d.1, χ • d.2)

def energy (m : ℕ) (d : State E) : ℝ :=
  spNorm m d.1 + spNorm (m-1) d.2

end Norms

/-- Fixed cycle-local equations. -/
structure Hardware (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  T : ℝ
  o : ℝ
  W : Wave P Z

/-- Cycle-dependent parameters. -/
structure Program (P : Type) where
  param (i : ℕ) (lam : ℝ) (w : X → Z) : X → P
  /-- Linearization of param at 0, in the field direction. -/
  push (i : ℕ) (w : X → Z) : X → P
  /-- Multiplier to update lam. -/
  gain (i : ℕ) (w : X → Z) : ℝ

/-- Cycle phase-local system on an auxiliary torus, centered at a
prototype. Cycle `i` has its own parameters. The `lam` argument in
`param` can serve as a scale-adjusted cosmological constant. -/
structure Plant (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    extends Hardware P, Program P where
  χ : Y → ℝ
  /-- Main wave order. -/
  j : ℕ
  /-- Small parameter, e.g. a fixed positive power of the calendar h. -/
  ε : ℕ → ℝ

/-- Configure a plant. -/
def Hardware.plant {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (h : Hardware P) (p : Program P) (χ : Y → ℝ) (j : ℕ) (ε : ℕ → ℝ) : Plant P :=
  ⟨h, p, χ, j, ε⟩

namespace Plant

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (s : Plant P)

def I : Set ℝ := Ioo (-2 * s.o) (s.T + 2 * s.o)
def J : Set ℝ := Icc (-s.o) (s.T + s.o)

def reset (w : X → Z) : State Z := cut s.χ (state w s.T)

def base (i : ℕ) : X → P := s.param i 0 0

def defect (i : ℕ) (x : X) : Z := s.W.F ((s.base i x, 0), 0)

def a (i : ℕ) (x : X) : Mat 4 4 := (s.W.g (s.base i x, 0))⁻¹

def lin (i : ℕ) (w : X → Z) (x : X) : Z :=
  fderiv ℝ s.W.F ((s.base i x, 0), 0)
    ((s.push i w x, w x), grad w x)

/-- Linear wave operator including principal perturbation. -/
def L (i : ℕ) (p : X → Mat 4 4) (w : X → Z) (x : X) : Z :=
  wavePrincipal (s.a i x + p x) w x - s.lin i w x

/-- Polynomial upper bound (used on nonnegative quantities). -/
def Poly (f : ℕ → ℝ) : Prop :=
  ∃ d : ℕ, ∀ᶠ i in atTop, f i ≤ (s.ε i ^ d)⁻¹

structure Small (r l : ℝ) (w : X → Z) : Prop where
  reg : Regular s.I w
  jet : ∀ x ∈ slab s.J, jnorm 1 w x ≤ r
  lam : |l| ≤ r

/-- Basic parameter regularity. Also records smoothness of the linearized
parameter, needed in using the residual norms. -/
structure ParamRegular (r : ℝ) (i : ℕ) : Prop where
  param {l w} : s.Small r l w → Regular s.I (s.param i l w)
  push {w} : Regular s.I w → Regular s.I (s.push i w)

/-- Agreement across a seam. Note the next λ is already known from the
preceding cycle, but the parameter fields could a priori depend on their
respective readings. -/
def Matches (i : ℕ) (l : ℝ) (w v : X → Z) : Prop :=
  EqOn (fun x => s.param i l w (x + tx s.T 0))
    (s.param (i+1) (l * s.gain i w) v) (slab (Ioo (-s.o) s.o))

structure ReadingEst (r : ℝ) (k : ℕ) (C : ℝ) (i : ℕ) : Prop where
  /-- Delay and continuity. -/
  delay {l l' w w'} : s.Small r l w → s.Small r l' w' →
    ∀ t ∈ Icc 0 s.T, ∀ δ : ℝ, |l-l'| ≤ δ →
    (∀ x ∈ slab (Ioo 0 t), jnorm 1 (w-w') x ≤ δ) →
    (∀ x ∈ slab s.I, x 0 < t + 3 * s.o →
      jnorm k (s.param i l w - s.param i l' w') x ≤ C * δ) ∧
      (t = s.T → |s.gain i w - s.gain i w'| ≤ C * δ)
  /-- Taylor error. (Only need λ = 0 here.) -/
  quadratic {δ w} : δ ≤ r → s.Small δ 0 w →
    ∀ x ∈ slab s.I, jnorm k (s.param i 0 w - s.base i - s.push i w) x ≤ C * δ^2

structure SensorOK (r : ℝ) : Prop where
  regular : ∀ᶠ i in atTop, s.ParamRegular r i
  seam : ∀ᶠ i in atTop, ∀ l w v, s.Small r l w → s.Small r (l * s.gain i w) v →
    s.Matches i l w v
  decay : ∃ c < 1, ∀ᶠ i in atTop, ∀ w, s.Small r 0 w → |s.gain i w| ≤ c
  estimates : ∀ k, ∃ C > 0, ∀ᶠ i in atTop, s.ReadingEst r k C i

/-- Background coefficient tests. All stated on the cycle torus. -/
structure BaseOK : Prop where
  regular : ∀ᶠ i in atTop, Regular s.I (s.base i)
  compact : ∃ K : Set P, IsCompact K ∧ (∀ z ∈ K, (z, (0 : Z)) ∈ s.W.dom) ∧
    ∀ᶠ i in atTop, MapsTo (s.base i) (slab s.I) K
  low : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ slab s.I, jnorm 24 (s.base i) x ≤ C
  bound : ∀ᶠ i in atTop, ∀ x ∈ slab s.I,
    (1 + jnorm s.j (s.base i) x) ^ s.j ≤ (s.ε i)⁻¹
  high : ∀ k, ∃ d : ℕ, ∀ᶠ i in atTop, ∀ x ∈ slab s.I,
    jnorm k (s.base i) x ≤ (s.ε i ^ d)⁻¹
  residual : ∀ᶠ i in atTop, ∀ x ∈ slab s.I, jnorm s.j (s.defect i) x ≤ s.ε i ^ 20

structure Sound : Prop where
  order : 50 ≤ s.j
  margin : 0 < s.o
  period : 4 * s.o < s.T
  cutoff : ContDiff ℝ ∞ s.χ ∧ IsPeriodic s.χ
  scale : Tendsto s.ε atTop (𝓝[>] 0)
  baseline : s.BaseOK
  sensor : ∃ r > 0, s.SensorOK r

/-! ## Linear estimates -/

/-- Size of a cycle residual. -/
def err (i m : ℕ) (p : X → Mat 4 4) (w : X → Z) : ℝ :=
  full s.J (m-1) (s.L i p w)

/-- Short stability (one cycle). -/
def OneCycle : Prop :=
  ∀ᶠ i in atTop, ∀ m ∈ Icc 10 s.j, ∀ p w,
    Regular s.I p → Regular s.I w → full s.J (m-1) p ≤ s.ε i →
    (∀ x ∈ slab s.I, (p x).IsSymm) →
    s.ε i * full s.J m w ≤ energy m (state w 0) + s.err i m p w

/-- A family reset between cycles. -/
def Resets (D : Set ℕ) (w : ℕ → X → Z) : Prop :=
  ∀ i ∈ D, i+1 ∈ D → state (w (i+1)) 0 = s.reset (w i)

/-- The block ending at cycle n starts at b n. We test all suffixes for
stability, and full blocks for contraction. -/
structure Schedule (b : ℕ → ℕ) : Prop where
  late : Tendsto b atTop atTop
  le : ∀ᶠ n in atTop, b n ≤ n
  slow : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ i ∈ Icc (b n) (n+1),
    |s.ε i / s.ε n - 1| ≤ δ

/-- Two fields agree across a seam, as germs in the interior. -/
def Join {E : Type} (u v : X → E) : Prop :=
  ∀ y, (∀ᶠ x in 𝓝 y, s.χ x = 1) →
    v =ᶠ[𝓝 (tx 0 y)] fun x => u (x + tx s.T 0)

/-- Block stability. -/
def Blocks (b : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ k ∈ Icc (b n) n,
    ∀ (p : ℕ → X → Mat 4 4) (w : ℕ → X → Z) (R : ℝ),
    (∀ i ∈ Icc k n, Regular s.I (p i) ∧ Regular s.I (w i) ∧
      (∀ x ∈ slab s.I, (p i x).IsSymm) ∧
      full s.J (s.j-1) (p i) ≤ s.ε i ∧ s.err i s.j (p i) (w i) ≤ R) →
    s.Resets (Icc k n) w →
    (∀ i ∈ Ico k n, s.Join (p i) (p (i+1))) →
    s.ε n * energy s.j (s.reset (w n)) ≤
      (if k = b n then s.ε n / 4 else 1) * energy s.j (state (w k) 0) + R

/-! ## Nonlinear launch -/

structure Input where
  data : State Z
  lam : ℝ

structure Path where
  w : ℕ → X → Z
  lam : ℕ → ℝ

structure Admits (n : ℕ) (z : Input) : Prop where
  good : GoodState z.data
  tiny : energy s.j z.data ≤ s.ε n ^ 20
  lam : |z.lam| ≤ s.ε n ^ 20

structure Solves (i : ℕ) (l : ℝ) (w : X → Z) : Prop where
  regular : Regular s.I w
  dom : ∀ x ∈ slab s.I, (s.param i l w x, w x) ∈ s.W.dom
  equation : ∀ x ∈ slab s.I, s.W.resid (s.param i l w) w x = 0

/-- High-frequency stability criterion on a fixed tail. One only has
to exclude runaway concentration when we already have polynomial
control one order lower. -/
def Higher : Prop :=
  ∀ m > s.j, ∀ u : Path, let w := u.w
    (∀ᶠ i in atTop, s.Solves i (u.lam i) (w i) ∧
      state (w (i+1)) 0 = s.reset (w i) ∧ s.Join (w i) (w (i+1)) ∧
      u.lam (i+1) = u.lam i * s.gain i (w i) ∧
      |u.lam i| ≤ s.ε i ^ 20 ∧ full s.J s.j (w i) ≤ s.ε i ^ 8) →
    s.Poly (fun i => full s.J (m-1) (w i)) →
    s.Poly (fun i => full s.J m (w i))

structure Stable : Prop where
  short : s.OneCycle
  long : ∃ b, s.Schedule b ∧ s.Blocks b
  high : s.Higher

structure Launched (n : ℕ) (z : Input) (u : Path) : Prop where
  data : state (u.w n) 0 = z.data
  lam : u.lam n = z.lam
  solves : ∀ i, n ≤ i → s.Solves i (u.lam i) (u.w i)
  update : ∀ i, n ≤ i → u.lam (i+1) = u.lam i * s.gain i (u.w i)
  reset : s.Resets (Ici n) u.w
  glue : ∀ i, n ≤ i → ∀ y, (∀ᶠ x in 𝓝 y, s.χ x = 1) →
    u.w (i+1) =ᶠ[𝓝 (tx 0 y)] fun x => u.w i (x + tx s.T 0)
  lam_small : ∀ i, n ≤ i → |u.lam i| ≤ s.ε i ^ 20
  small : ∀ i, n ≤ i → ∀ x ∈ slab s.J, jnorm (s.j-3) (u.w i) x ≤ s.ε i ^ 8

  high : ∀ k, ∃ d : ℕ, ∀ᶠ i in atTop, ∀ x ∈ slab s.J,
    jnorm k (u.w i) x ≤ (s.ε i ^ d)⁻¹

structure Solver (n : ℕ) (run : Input → Path) : Prop where
  solves : ∀ z, s.Admits n z → s.Launched n z (run z)
  continuity : ∀ {ι : Type} (l : Filter ι) (z : ι → Input) (z₀ : Input),
    s.Admits n z₀ → (∀ᶠ k in l, s.Admits n (z k)) →
    Tendsto (fun k => (z k).data) l (𝓝 z₀.data) →
    Tendsto (fun k => (z k).lam) l (𝓝 z₀.lam) →
    ∀ i, n ≤ i →
      Tendsto (fun k => (run (z k)).lam i) l (𝓝 ((run z₀).lam i)) ∧
      TendsCOn (s.j-20 : ℕ) l (fun k => (run (z k)).w i) ((run z₀).w i) (slab (interior s.J))

end Plant

class PlantAPI : Prop where
  solve {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (s : Plant P) (ok : s.Sound) (stable : s.Stable) :
    ∀ᶠ n in atTop, ∃ run, s.Solver n run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior
