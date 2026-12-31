module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Bill
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow

/-!
# Charts for the long propagation on the cylinder

See V.D1.2–3. Fields on punctured physical `V 4` (dilation cylinder)
are accessed on two kinds of tori:

* `Cyl.spot`: isotropic dilation at the scale of a fixed shell; these
  tori are for definitions of packets, observation, and localized
  interactions and estimates.
* `Chart`: hyperbolic dilation depending on time; from a single
  source shell this chart works out to very long times. Use it to
  propagate waves. Time is further compressed by a factor `D` so
  one chart covers the whole propagation; frequency envelopes
  accommodate this much compression because `D` is subpower. For
  sharp bounds use derivatives before compression.

The cutoffs below localize to the valid region in a chart, including
along all relevant ray segments. Width parameters in `[0,1]` serve for
nesting cutoffs, with larger (wider) cutoffs equal to 1 on a smaller
cutoff's support.

Physical spacetime coordinates are `x` and chart coordinates `y` (in
slice statements, `x` can also denote chart spatial coordinates). With
`t = y 0`, natural time is `D*t`. Quantities `rho` and `R` are the
dimensionless ratio `rad x / R` and the length `2^j cosh (D*t)`.
In natural coordinates the derivative relation is

`R ∂phys = J δ`.

Here `J` goes from natural covectors to scaled physical ones, and δ
(`delta`) means natural derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Micro

structure Chart where
  B : ℝ
  D : ℝ
  m : ℝ

namespace Chart

variable (c : Chart)

def R (j : ℤ) (t : ℝ) : ℝ := 2 ^ j * Real.cosh (c.D * t)

def tau (t : ℝ) : ℝ := Real.tanh (c.D * t)

def damp (t : ℝ) : ℝ := (Real.cosh (c.D * t))⁻¹

def phys (j : ℤ) (y : V 4) : V 4 :=
  tx (2 ^ j * Real.sinh (c.D * y 0)) ((c.B * c.R j (y 0)) • sp y)

def coords (j : ℤ) (x : V 4) : V 4 :=
  let t := Real.arsinh (x 0 / 2 ^ j) / c.D
  tx t ((c.B * c.R j t)⁻¹ • sp x)

def base (y : V 4) : V 4 :=
  tx (c.tau (y 0)) (c.B • sp y)

def rho (y : V 4) : ℝ := rad (c.base y)

def rate (i : Fin 4) : ℝ :=
  if i = 0 then c.D⁻¹ else 1

/-- A natural unit displacement in coordinates, in which time
hasn't been compressed. -/
def step (z : V 4) : V 4 :=
  tx (c.D⁻¹ * z 0) (sp z)

variable {E : Type*}

/-- Natural partial derivative. -/
def delta [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin 4)
    (f : V 4 → E) (y : V 4) : E :=
  c.rate i • pd i f y

open scoped Matrix

/-- Maps a natural chart covector to physical covector times `R`. -/
def J (y : V 4) : Mat 4 4 :=
  Matrix.of (Fin.cons
    (tx 1 (-c.tau (y 0) • sp y))
    (fun i => tx 0 (Pi.single i c.B⁻¹)))

/-- Finite range assumptions (mostly to avoid degeneracies).
Validity implies these. -/
structure Works : Prop where
  bLarge : 10^6 ≤ c.B
  dLarge : 1 ≤ c.D

/-- Pair of widths used for a cutoff. -/
structure Width (a b : ℝ) : Prop where
  nonneg : 0 ≤ a
  lt : a < b
  le_one : b ≤ 1

/-! ### Cutoffs and windows -/

/-- Nested true-chart region, `0 ≤ w ≤ 1`. -/
def zone (w : ℝ) : Set (V 4) :=
  {y | |y 0| ≤ (1+w)/10 ∧
    (2-w)/c.B ≤ c.rho y ∧ c.rho y ≤ (1+w)*c.B/16}

/-- Equals one on the inner zone; support inside the outer zone
(`0 ≤ a < b ≤ 1`). -/
def cut (a b : ℝ) (y : V 4) : ℝ :=
  Real.smoothTransition ((1+b - 10*y 0) / (b-a)) *
  Real.smoothTransition ((1+b + 10*y 0) / (b-a)) *
  Real.smoothTransition ((c.B * c.rho y - (2-b)) / (b-a)) *
  Real.smoothTransition ((1+b - 16*c.rho y / c.B) / (b-a))

/-- Shell labels which can be read at a physical point. -/
def rowsAt (x : V 4) : Finset ℤ := by
  classical
  let s := {j : ℤ | c.coords j x ∈ c.zone 1}
  exact if h : s.Finite then h.toFinset else ∅

/-- Roomy window size: the maximum radial reach in spot indices
is much smaller than this (longer than the compressed halfwidth). -/
def span : ℤ := ⌈c.D⌉

def window (k : ℤ) : Finset ℤ :=
  Finset.Icc (k - c.span) (k + c.span)

section

variable [AddCommMonoid E] [Module ℝ E]

/-- Physical cylinder → chart torus (with cutoff). -/
def pull (j : ℤ) (a b : ℝ) : (V 4 → E) →ₗ[ℝ] (V 4 → E) where
  toFun f := Cyl.wrapFun (fun y => c.cut a b y • f (c.phys j y))
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

/-- Chart torus → physical cylinder (with cutoff). -/
def push (j : ℤ) (a b : ℝ) : (V 4 → E) →ₗ[ℝ] (V 4 → E) where
  toFun f x := c.cut a b (c.coords j x) • f (c.coords j x)
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

/-- Push back, summing all chart labels. -/
def pushes (a b : ℝ) : (ℤ → V 4 → E) →ₗ[ℝ] (V 4 → E) where
  toFun f x := ∑ j ∈ c.rowsAt x, c.push j a b (f j) x
  map_add' _ _ := funext fun _ => by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

variable (j : ℤ) (a b : ℝ)

theorem pull_def (f : V 4 → E) :
    c.pull j a b f = Cyl.wrapFun (fun y => c.cut a b y • f (c.phys j y)) := rfl

theorem push_apply (f : V 4 → E) (x : V 4) :
    c.push j a b f x = c.cut a b (c.coords j x) • f (c.coords j x) := rfl

theorem pushes_apply (f : ℤ → V 4 → E) (x : V 4) :
    c.pushes a b f x = ∑ j ∈ c.rowsAt x, c.push j a b (f j) x := rfl

attribute [irreducible] pull push pushes

end

/-- Width available for frequency cutoffs. -/
def buffer : ℝ := Real.exp (c.D / Real.sqrt (c.m * Real.sqrt c.m))

def barrier (y : V 4) : ℝ :=
  let h := (c.B / 10000) * |c.tau (y 0)|
  min (c.rho y + h - 1/256) (1 - c.B * rad (sp y) + h)

/-- The compressed propagation interval, beyond the last edge
cutoff; damping makes those last times immaterial. -/
def interval : Set ℝ := Set.Icc (-1/8) (1/8)

variable [Freq]

/-- Calendaring assumptions for a chart configuration.
Used with `N` huge over level two. -/
structure Valid (c : Hy Chart) : Prop where
  bLarge : Ev (10^6 ≤ c.B)
  bBound : c.B ≲[Budget.level 2] 1
  mHuge : Huge 0 c.m
  mBound : c.m ≲[Budget.level 2] 1
  duration : Ev (c.D = Real.log Freq.N * Real.sqrt c.m)

/-- The age budget. Larger than sharp (level two) by at most
arbitrary fixed powers of the very slow exponential. In particular,
any fixed fractional power of the endpoint damping pays for it. -/
def age (c : Hy Chart) (t : Hy ℝ) : Budget :=
  by
    classical
    let b := Budget.poly 0 (Real.exp (|c.D * t| / c.m))
    exact if b ≤ Budget.level 2 then Budget.level 2 else b

def mid (c : Hy Chart) : Budget := age c 1

/-- Region reachable (as bounded by our barriers); stable under
subpower-halo displacements. We use this on the spatial torus, only
at unwrapped times in or near `interval`. -/
def Reach (c : Hy Chart) (t : Hy ℝ) (x : Hy (V 3)) : Prop :=
  Ev (0 < c.barrier (tx t (Cyl.wrap x))) ∧
    1 ≲ₛ c.barrier (tx t (Cyl.wrap x))

end Chart

/-- Upper dyad index used for reconstructions. -/
def lastBlock (N : ℝ) : ℕ :=
  ⌈Real.logb 2 (N^3)⌉₊

def blocks (N : ℝ) : Finset ℕ :=
  Finset.range (lastBlock N + 1)

/-! ### Band calculus on the physical cylinder -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform jet bound on the physical cylinder. For inverse length
scale `p`, amplitude `A`. -/
structure CNice (b : Budget) (p A : Hy ℝ) (f : Hy (V 4 → E)) : Prop where
  zero : Ev (f 0 = 0)
  at_pt ⦃x : Hy (V 4)⦄ : Ev (x ≠ 0) →
    AllJetAt b A (fun y => f (x + (rad x / p) • y)) 0

variable [Freq]

abbrev CReg (f : Hy (V 4 → E)) : Prop := CNice poly 1 1 f

structure CLow (p : Hy ℝ) (f : Hy (V 4 → E)) : Prop where
  zero : Ev (f 0 = 0)
  spot (j : Hy ℤ) : Low p (Cyl.spot j f)

structure CPacket (p : Hy ℝ) (f : Hy (V 4 → E)) : Prop where
  zero : Ev (f 0 = 0)
  spot (j : Hy ℤ) : Packet p (Cyl.spot j f)

structure CBundle (tight : Prop) (p : Hy ℝ) (f : Hy (V 4 → E)) : Prop where
  low : CLow p f
  packet : tight → High p → CPacket p f

end

namespace Tariff

variable [Freq] {I : Hy Type} {ι : Type}

/-- Absolute slice cost on the cylinder. -/
def CCost {b : Budget} (t : Tariff b I)
    (f : Family (I → V 4 → ι → ℂ)) (A : Hy ℝ) : Prop :=
  ∀ j : Hy ℤ, t.SliceCost (fun i => Cyl.spot j (f i)) A

structure CBill [Fintype ι] (t : Tariff subpow I)
    (tight : Prop) (p : Hy ℝ) (f : Family (I → V 4 → ι → ℂ)) (A : Hy ℝ) : Prop where
  scale : Scale p
  tame : Tame A
  bundle (i : Family I) : CBundle tight p (f i)
  cost : t.CCost f A

end Tariff

def CSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Budget) (f : Hy (V 4 → E)) (A : Hy ℝ) : Prop :=
  ∀ j : Hy ℤ, Slice b (Cyl.spot j f) A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
