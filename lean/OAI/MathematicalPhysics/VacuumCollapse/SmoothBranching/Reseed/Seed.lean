module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound

/-!
# Interfaces for Kerr density

Following Ig, with the ten-dimensional parameter family varying on the
*outer* side (and returning to rest via a bend).

To simplify limit arguments (in particular uniformity) we also use
nonstandard notation: 'huge n', 'bounded p', etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Ultra
open scoped Matrix.Norms.Elementwise ContDiff

/-! ## Scales and bounds -/

def R (n : ℕ) : ℝ := 2 ^ n

def τ (n : ℕ) : ℝ := (√(R n))⁻¹

def zoom (r : ℝ) (d : Data) : Data :=
  fun x => (d.h (r • x), r • d.k (r • x))

def Huge (n : Hy ℕ) : Prop := Tendsto @n uf atTop

def ringSet (a b : ℝ) : Set (V 3) := {x | a < rad x ∧ rad x < b}

-- full dyadic shell

def shell := ringSet 0.5 2

-- shell convenient for soft flux comparisons

def band := ringSet 0.65 1.9

-- narrower; transition region

def neck := ringSet 0.65 1.1

def exterior : Set (V 3) := {x | 0.25 < rad x}

def Vac (s : Set (V 3)) (d : Data) : Prop :=
  ∀ x ∈ s, ContDiffAt ℝ ∞ d x ∧ d.VacAt x

/-- `O(t)` uniformly through `j` derivatives. -/
def BigC (j : ℕ) (s : Set (V 3)) (d : Hy Data) (t : Hy ℝ) : Prop :=
  ∃ b : Hy ℝ, b ≲ t ∧ Ev (PDE.CBall j s d b)

/-- `o(t)` uniformly through `j` derivatives. -/
def SmallC (j : ℕ) (s : Set (V 3)) (d : Hy Data) (t : Hy ℝ) : Prop :=
  ∃ b : Hy ℝ, b ≺ t ∧ Ev (PDE.CBall j s d b)

def energy (j : ℕ) (s : Set (V 3)) (d : Data) : ENNReal :=
  (∫⁻ x in s, WideNorm.energy j d.h x) +
  ∫⁻ x in s, WideNorm.energy (j-1) d.k x

def TinySq (x : Hy ENNReal) (t : Hy ℝ) : Prop :=
  ∃ b : Hy ℝ, b ≺ t ∧ Ev (x ≤ ENNReal.ofReal b ^ 2)

/-- `o(t)` in the `H^j × H^{j−1}` norm, on smooth-enough pairs of matrix fields. -/
structure SmallH (j : ℕ) (s : Set (V 3)) (d : Hy Data) (t : Hy ℝ) : Prop where
  cd : Ev (ContDiffOn ℝ j d s)
  tiny : TinySq (energy j s d) t

/-! ## The Kerr tail -/

abbrev Mono := ℝ × V 3
abbrev Dip := V 3 × V 3
/-- Parameter (or charge) space in the glue.
Parameters in order are `((u,v), (z,a))`: mass variation, tilt, center, spin per unit mass. -/
abbrev Ten := Mono × Dip

-- shifted mass

def mass (m : ℝ) (n : ℕ) (p : Ten) := m + τ n ^ 3 * p.1.1

-- Schwarzschild to compare with

def base (m : ℝ) (n : ℕ) := zoom (R n) (rest m 0 0)

-- isotropic first-order model

def first (m : ℝ) (n : ℕ) : Data :=
  fun x => ((1 + 2*m / (R n * rad x)) • 1, 0)

def outerRest (m : ℝ) (n : ℕ) (p : Ten) :=
  zoom (R n) (rest (mass m n p) p.2.1 p.2.2)

open scoped Matrix
open Matrix (vecMulVec)

/-- Order `τ^4` coefficient of change from Schwarzschild. -/
def A (m : ℝ) (q : Dip) : Data := fun x =>
  let ν := dir x
  let z := q.1
  let a := q.2
  let c := a ⨯₃ ν
  ( (2*m*(z ⬝ᵥ ν) / rad x ^ 2) • 1 +
      (rad x ^ 2)⁻¹ •
        ((a ⬝ᵥ ν)^2 • 1 - (a ⬝ᵥ a) • vecMulVec ν ν + vecMulVec c c),
    (-3*m / rad x ^ 3) • (vecMulVec ν c + vecMulVec c ν))

/-- Order `τ^5` coefficient. -/
def B (m : ℝ) (r : Mono) : Data := fun x =>
  let ν := dir x
  let b := r.2
  ((2*r.1 / rad x) • 1,
    (m / rad x ^ 2) •
      ((2 : ℝ) • (vecMulVec ν b + vecMulVec b ν) - (b ⬝ᵥ ν) • 1))

-- Outgoing, already zoomed

abbrev Out := ℕ → Ten → Data

/-- Good outgoing tail for an infinite shell index and bounded parameters. -/
structure Sends (m : ℝ) (n : Hy ℕ) (p : Hy Ten) (o : Hy Data) : Prop where
  vac : Ev (Vac exterior o)
  far : Ev (∀ x, 1.4 ≤ rad x → o x = outerRest m n p x)
  at_rest : Ev (p.1 = 0 → Set.EqOn o (outerRest m n p) exterior)
  expansion :
    SmallC 2 neck
      (o - base m n - τ n ^ 4 • A m p.2 - τ n ^ 5 • B m p.1)
      (τ n ^ 5)
  near (j) : SmallC j neck (o - base m n) (τ n ^ 3)
  bend (j) : ‖p.1‖ ≺ 1 → SmallC j shell (o - base m n) (τ n ^ 3)

/-- A family of outgoing tails. -/
structure Family (m : ℝ) (f : Out) : Prop where
  sends {n : Hy ℕ} (hn : Huge n) {p : Hy Ten} (hp : ‖p‖ ≲ 1) : Sends m n p (f n p)
  joint {n : Hy ℕ} (hn : Huge n) {p : Hy Ten} (hp : ‖p‖ ≲ 1) :
    Ev (∀ x ∈ exterior, ContDiffAt ℝ ∞ (Function.uncurry (f n)) (p, x))

structure Baseline (m : ℝ) (n : Hy ℕ) : Prop where
  vac : Ev (Vac exterior (base m n))
  near (j) : BigC j shell (base m n - Data.euclidean) (τ n ^ 2)
  model (j) : BigC j shell (base m n - first m n) (τ n ^ 4)

/-- Kerr model and outgoing expansion. -/
class TailAPI : Prop where
  family {m : ℝ} (hm : 0 < m) : ∃ f, Family m f
  baseline {m : ℝ} (hm : 0 < m) {n : Hy ℕ} (hn : Huge n) : Baseline m n
  weak {m : Hy ℝ} (hm : Ev (0 < m)) (hm' : m ≐ 1)
    {n : Hy ℕ} (hn : Huge n) {q : Hy Dip} (hq : ‖q‖ ≲ 1) (j : ℕ) :
    BigC j shell (zoom (R n) (rest m q.1 q.2) - first m n) (τ n ^ 4)
  stable {m : ℝ} (hm : 0 < m) (q : Dip) :
    ∃ r : ℝ, ∀ᶠ l : ℝ × Dip in 𝓝 (m, q), ∀ x, r < rad x →
      (rest l.1 l.2.1 l.2.2).VacAt x ∧
      ContDiffAt ℝ ∞ (fun y : (ℝ × Dip) × V 3 =>
        rest y.1.1 y.1.2.1 y.1.2.2 y.2) (l, x)

/-! ## Residual charges and soft flux -/

open Constraint

-- Which ten equations we'll solve

def test (x : V 3) (u : Mono) : Ten :=
  (u, (u.1 • x, x ⨯₃ u.2))

def moments (f : Source) : Ten :=
  ∫ x, test x (f x)

def charge (w : Data) := moments (Res 0 w)

-- normalize the two groups of charges separately

def normalize (n : ℕ) (p : Ten) : Ten :=
  ((τ n ^ 5)⁻¹ • p.1, (τ n ^ 4)⁻¹ • p.2)

def ramp (a b r : ℝ) := Real.smoothTransition ((r - a)/(b - a))

/-- Radial profile increasing from 0 to 1 through the range [.8,.9]. -/
def step := ramp 0.8 0.9

def H (d : Data) (x : V 3) := (d.h x).trace • 1 - d.h x
def K (d : Data) (x : V 3) := d.k x - (d.k x).trace • 1

-- Charge integrand for the linearized constraints of d, after IBP.

def boundary (d : Data) (x : V 3) : Ten :=
  let ν := dir x
  let e : ℝ := ∑ i, ∑ j, pd i (H d) x i j * ν j
  let p := K d x *ᵥ ν
  ((e, p), (e • x - H d x *ᵥ ν, x ⨯₃ p))

def flux (d : Data) : Ten :=
  ∫ x, deriv step (rad x) • boundary d x

/-! ## Shells -/

/-- Incoming, vacuum on the shell. This is for flux estimates. -/
structure Light (m : ℝ) (n : Hy ℕ) (i : Hy Data) : Prop where
  vac : Ev (Vac band i)
  near : SmallC 2 band (i - base m n) (τ n ^ 3)

/-- Incoming, with global vacuum and higher norms on the shell. -/
structure Stock (j : ℕ) (m : ℝ) (n : Hy ℕ) (i : Hy Data) : Prop extends Light m n i where
  global_vac : Ev i.SmoothVac
  small : SmallH j shell (i - base m n) (τ n ^ 3)

structure Joined (i o w : Data) : Prop where
  smooth : ContDiff ℝ ∞ w
  valid (x) : w.ValidAt x
  inner (x) (hx : rad x < 0.75) : w x = i x
  outer (x) (hx : 0.95 < rad x) : w x = o x
  solves (h : charge w = 0) : w.SmoothVac

/-- A glued pair; supported repair succeeds if its charges vanish. -/
structure Join (j : ℕ) (m : ℝ) (n : Hy ℕ) (i o w : Hy Data) : Prop where
  joined : Ev (Joined i o w)
  near : SmallC 2 neck (w - base m n) (τ n ^ 3)
  small : SmallH j (ringSet 0.7 1) (w - base m n) (τ n ^ 3)

/-- Supported solver: gluing to the family of outgoing tails,
with continuous dependence of the charges. -/
class GlueAPI : Prop where
  make {j} (hj : 100 ≤ j) {m : ℝ} {n : Hy ℕ} (hn : Huge n)
    (base_ok : Baseline m n) {i : Hy Data} (in_ok : Stock j m n i)
    {f} (out_ok : Family m f) :
    ∃ w : Hy (Ten → Data), ∀ p : Hy Ten, ‖p‖ ≲ 1 →
      Join j m n i (f n p) (w p) ∧ Ev (ContinuousAt (fun q => charge (w q)) p)

/-! ## Flux estimates -/

/-- Two soft flux calculations. No explicit Kerr formulas about charges here. -/
class EchoAPI : Prop where
  balance {j : ℕ} {m : ℝ} {n : Hy ℕ} (hn : Huge n) (base_ok : Baseline m n)
    {i : Hy Data} {p : Hy Ten} {o w : Hy Data}
    (in_ok : Stock j m n i) (out_ok : Sends m n p o)
    (join : Join j m n i o w) :
    ‖normalize n (charge w)
      - (normalize n (flux (o - base m n)) - normalize n (flux (i - base m n)))‖ ≺ 1
  telescope {m : ℝ} (base_ok : ∀ {n : Hy ℕ}, Huge n → Baseline m n)
    (d : Data) (ok : ∀ {n : Hy ℕ}, Huge n → Light m n (zoom (R n) d)) :
    ∃ z : Dip, ∀ {n : Hy ℕ}, Huge n →
      ‖normalize n (flux (zoom (R n) d - base m n)) - ((0, z) : Ten)‖ ≺ 1
  linear {d g h : Hy Data} {a b t : Hy ℝ}
    (g_ok : Ev (ContDiffOn ℝ ∞ g neck)) (h_ok : Ev (ContDiffOn ℝ ∞ h neck))
    (s : SmallC 2 neck (d - a • g - b • h) t) :
    ‖flux d - a • flux g - b • flux h‖ ≺ t

/-- Readout on explicit test fields. -/
class RankAPI : Prop where
  smoothA (m q) : ContDiffOn ℝ ∞ (A m q) neck
  smoothB (m r) : ContDiffOn ℝ ∞ (B m r) neck
  rank {m : ℝ} (hm : 0 < m) :
    ∃ L₀ : Mono ≃L[ℝ] Mono, ∃ L₁ : Dip ≃L[ℝ] Dip,
      (∀ r, flux (B m r) = (L₀ r, 0)) ∧
      (∀ q, (flux (A m q)).2 = L₁ q)

/-! ## Convergence in the rest topology -/

structure Seed (m : ℝ) (q : Dip) (d : Data) : Prop where
  pos : 0 < m
  valid : d.SmoothVac
  witness : Launch.SpliceWitness d
  exact : Exact m q.1 q.2 d

/-- Estimates in the topology in which we're seeking density. -/
class WeightAPI : Prop where
  incoming {j} (hj : 100 ≤ j) {m : ℝ} {d : Data} (hd : Strong j m 0 d) {n : Hy ℕ} (hn : Huge n) :
    Stock j m n (zoom (R n) d)
  close {j m d} (hd : Strong j m 0 d) {ε : ENNReal} (he : 0 < ε) :
    ∃ v, StrongOpen j v ∧ (m, 0, d) ∈ v ∧
      ∀ m' z a d', (m', 0, d') ∈ v →
        (Exact m' z a d' ∨ Spark m' z a d') →
        Close j m d ε m' d'
  -- Successful glue at a bounded parameter whose first component
  -- (mass variation and tilt) is infinitesimal gives a successful
  -- approximation by an exact Kerr end.
  harvest {j} (hj : 100 ≤ j) {v} (hv : StrongOpen j v)
    {m d} (hd : (m, 0, d) ∈ v) (hw : Launch.SpliceWitness d)
    {n : Hy ℕ} (hn : Huge n) {p : Hy Ten} (hp : ‖p‖ ≲ 1) (hp0 : ‖p.1‖ ≺ 1) {o w : Hy Data}
    (out_ok : Sends m n p o)
    (join : Join j m n (zoom (R n) d) o w)
    (zero : Ev (charge w = 0)) :
    ∃ m' q' d', (m', 0, d') ∈ v ∧ Seed m' q' d'
  -- Convergence when moving among data with exact Kerr end.
  move {j v} (hv : StrongOpen j v)
    {m q d} (hd : (m, 0, d) ∈ v) (seed : Seed m q d)
    {m' : ℕ → ℝ} {q' : ℕ → Dip} {d' : ℕ → Data}
    (hm : Tendsto m' atTop (𝓝 m)) (hq : Tendsto q' atTop (𝓝 q))
    (vac : ∀ᶠ n in atTop, (d' n).SmoothVac)
    (convergence : ∀ x, TendsCAt j atTop d' d x)
    (tail : ∃ r, ∀ᶠ n in atTop, ∀ x, r ≤ rad x →
      d' n x = rest (m' n) (q' n).1 (q' n).2 x) :
    ∀ᶠ n in atTop, (m' n, 0, d' n) ∈ v

/-! ## Further approximations -/

/-- Rounding parameters to rationals. -/
class RoundAPI : Prop where
  approximate {j v} (hv : StrongOpen j v)
    {m q d} (hd : (m, 0, d) ∈ v) (seed : Seed m q d) :
    ∃ m' q' d', (m', 0, d') ∈ v ∧ Seed m' q' d' ∧ Rational m' q'.1 q'.2

/-- Analytic approximants. -/
class SparkAPI : Prop where
  approximate {j v} (hv : StrongOpen j v)
    {m q d} (hd : (m, 0, d) ∈ v) (seed : Seed m q d)
    (rat : Rational m q.1 q.2) :
    ∃ d', (m, 0, d') ∈ v ∧ Spark m q.1 q.2 d'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed
