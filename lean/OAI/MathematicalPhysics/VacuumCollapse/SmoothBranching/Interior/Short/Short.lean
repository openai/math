module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Plant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.API

/-!
# Interior stability: short wave estimates interface

Here "short" allows logarithmic durations. The main linear ingredient is
denoted `Descent`: any unit homogeneous input, after a sufficiently long
logarithmic duration, can be injected back into the evolution (to high
precision) by a force pulse of type ≈1 and polynomial cost.

The geometrical ray tests and a few low norms must have uniform parameters.
Other tests are through a sufficient finite order and precision; all estimates
here are asymptotic in a positive parameter h.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise

open PDE

local notation "X" => V 4
local notation "Y" => V 3
local notation "Z" => V 10
local notation "M4" => Mat 4 4
local notation "D" => State Z

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Fixed control parameters. -/
structure Frame (P : Type) where
  compact : Set P
  low : ℝ
  bounds : High.Bounds
  C : ℝ
  c : ℝ
  ρ : ℝ

structure Valid (H : Hardware P) (f : Frame P) : Prop where
  compact : IsCompact f.compact
  dom : ∀ z ∈ f.compact, (z, (0 : Z)) ∈ H.W.dom
  low : 1 ≤ f.low
  margin : 0 < H.o
  period : 4 * H.o < H.T
  bounds : f.bounds.Good
  duration : 0 < f.C
  speed : 0 < f.c
  proximity : 0 < f.ρ

/-- Log scale. -/
def span (h : ℝ) := Real.log h⁻¹

variable (s : Plant P) (f : Frame P)

structure LowBase (i : ℕ) : Prop where
  compact : MapsTo (s.base i) (slab s.I) f.compact
  low : ∀ x ∈ slab s.I, jnorm 24 (s.base i) x ≤ f.low

structure PushRegular (i : ℕ) : Prop where
  regular {u} : Regular s.I u → Regular s.I (s.push i u)
  add {u v} : Regular s.I u → Regular s.I v →
    EqOn (s.push i (u+v)) (s.push i u + s.push i v) (slab s.I)
  smul {u} : Regular s.I u → ∀ c : ℝ, EqOn (s.push i (c • u)) (c • s.push i u) (slab s.I)
  tail {u} : Regular s.I u →
    ∀ x ∈ slab (Ioo (s.T-s.o) (s.T+s.o)), s.push i u x = 0

def PushBound (i k : ℕ) (C : ℝ) : Prop :=
  ∀ u, Regular s.I u → ∀ t ∈ Icc 0 s.T, ∀ δ ≥ (0:ℝ),
    (∀ x ∈ slab (Ioo s.o t), rad (sp x) ≤ 0.13039 → jnorm 1 u x ≤ δ) →
    ∀ x ∈ slab s.I, x 0 < t + 3*s.o → jnorm k (s.push i u) x ≤ C * δ

structure Coeff (i : ℕ) (h : ℝ) (M : ℕ) : Prop where
  regular : Regular s.I (s.base i)
  low : LowBase s f i
  high : ∀ k ∈ Icc 1 M, ∀ x ∈ slab s.I, jnorm k (s.base i) x ≤ (h^k)⁻¹
  push : PushRegular s i
  cost : PushBound s i 24 f.low
  cost_more : PushBound s i M h⁻¹

structure Pert (m : ℕ) (p : X → M4) (δ : ℝ) : Prop where
  regular : Regular s.I p
  symm : ∀ x ∈ slab s.I, (p x).IsSymm
  small : full s.J (m-1) p ≤ δ

/-- Absolute-time cylinder for a block. -/
def tube (a b : ℕ) : Set X :=
  High.cyl 0.131 (a*s.T) ((b+1 : ℕ)*s.T)

/-- Ray hypothesis on a reference geometry through the block. -/
def Geometry (a b : ℕ) (h η Q : ℝ) : Prop :=
  ∃ g : X → M4,
    (∀ x ∈ tube s a b, Bichar.Regular g x ∧ g x ∈ f.bounds.K ∧
      jnorm 2 g x ≤ f.bounds.B) ∧
    High.Test (tube s a b) g h f.bounds.κ f.C Q η ∧
    (∀ r ∈ Icc 0.13039 0.131, High.Out (tube s a b) g r f.c) ∧
    ∀ i ∈ Icc a b, ∀ x ∈ High.cyl 0.131 0 s.T,
      jnorm 1 (fun y => s.a i y - (g (y + tx (i*s.T) 0))⁻¹) x ≤ h ^ f.ρ

-- We use nonempty blocks [a,b]. Geometry is only needed for the
-- ramp and the high estimate.

structure SetUp (a b : ℕ) (p : ℕ → X → M4) (h : ℝ) (M : ℕ) : Prop where
  coeff : ∀ i ∈ Icc a b, Coeff s f i h M
  seam : ∀ i ∈ Ico a b, s.Join (s.base i) (s.base (i+1))
  pert : ∀ i ∈ Icc a b, Pert s s.j (p i) (h^M)
  seam_pert : ∀ i ∈ Ico a b, s.Join (p i) (p (i+1))

/-- A short force pulse. No periodization required. -/
structure Pulse (g : X → Z) : Prop where
  smooth : ContDiff ℝ ∞ g
  supp : ∀ x, g x ≠ 0 → x 0 ∈ Icc (s.o/8) (s.o/2)

def PulseBound (h : ℝ) (g : X → Z) (B N : ℕ) : Prop :=
  ∀ k ≤ N, ∀ x, jnorm k g x ≤ (h^(B+k))⁻¹

def region : Set X :=
  {x | x 0 ∈ Icc 0 s.T ∧ rad (sp x) ≤ 0.131}

def Agree (d e : D) : Prop :=
  ∀ y, rad y < 0.1304 → d.1 y = e.1 y ∧ d.2 y = e.2 y

/-- An estimate implementing injection of the state q at the output of
cycle i via a force g on that cycle. Only accuracy on the interior matters. -/
def Injects (i : ℕ) (p : X → M4) (step : D → D)
    (C δ : ℝ) (g : X → Z) (q : D) : Prop :=
  ∀ v d R, Regular s.I v → GoodState d → Agree (state v 0) d →
    Gauge.L2 (volume.restrict (region s)) (jnorm (s.j-1) (s.L i p v - g)) R →
    energy s.j (s.reset v - step d - q) ≤ C * R + δ

/-- Control of a cycle propagator. The one-cycle residual estimate
is included for convenience. -/
structure Step (i : ℕ) (p : X → M4) (step : D → D) (C : ℝ) : Prop where
  good {d} : GoodState d → GoodState (step d)
  sub {d e} : GoodState d → GoodState e → step (d-e) = step d - step e
  smul {d} : GoodState d → ∀ c : ℝ, step (c • d) = c • step d
  interior : Injects s i p step C 0 0 0
  residual {v} : Regular s.I v →
    energy s.j (s.reset v - step (state v 0)) ≤ C * s.err i s.j p v

/-- One-cycle conclusion. -/
def Single (i : ℕ) (C δ : ℝ) : Prop :=
  ∀ m ∈ Icc 10 s.j, ∀ p, Pert s m p δ →
    ∀ w, Regular s.I w →
      full s.J m w ≤ C * (energy m (state w 0) + s.err i m p w)

/-- A rule choosing one step per cycle, independent of precision
and block. -/
abbrev Rule (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  Plant P → ℕ → (X → M4) → D → D

/-- Homogeneous propagation from some seam a. -/
def orbit (step : ℕ → D → D) (a : ℕ) (d : D) : ℕ → D
  | 0 => d
  | i+1 => if a ≤ i then step i (orbit step a d i) else d

/-- Polynomial homogeneous bound on all shorter intervals, and after
an appropriate logarithmic duration, reproduction of the output as
an approximately injected pulse. -/
def Descent (a b : ℕ) (p : ℕ → X → M4) (step : ℕ → D → D) (h : ℝ)
    (E K start B N : ℕ) : Prop :=
  ∀ i ∈ Icc a b, ∀ l ∈ Icc a i, ∀ d, GoodState d → energy s.j d ≤ 1 →
    ((i-l:ℕ) : ℝ) ≤ (start+1 : ℝ) * span h →
    let y := orbit step l d (i+1)
    energy s.j y ≤ (h^B)⁻¹ ∧
    (start * span h ≤ ((i-l:ℕ) : ℝ) →
      ∃ g, Pulse s g ∧ PulseBound h g B N ∧
        Injects s i (p i) (step i) ((h^E)⁻¹) (h^K) g y)

/-- Additional conditions for excluding high-order runaway on the actual tail. -/
structure LongRange (η Q : ℝ) (h : ℕ → ℝ) (back : ℕ → ℕ) : Prop where
  scale : Tendsto h atTop (𝓝[>] 0)
  mono : ∀ᶠ i in atTop, h (i+1) ≤ h i
  plant_scale : ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in atTop, s.ε i = h i ^ n
  late : Tendsto back atTop atTop
  reach : ∀ᶠ i in atTop, (span (h i))^2 ≤ ((i - back i : ℕ) : ℝ)
  slow : ∀ᶠ i in atTop, ∀ k ∈ Icc (back i) i, h k ≤ 2 * h i
  low : ∀ᶠ i in atTop, LowBase s f i
  geometry : ∀ᶠ i in atTop, Geometry s f (back i) i (h i) η Q

/-- Parameters in a uniform statement. -/
def Model (H : Hardware P) (χ : Y → ℝ) (j : ℕ) : Prop :=
  s.toHardware = H ∧ s.χ = χ ∧ s.j = j

def Cutoff (χ : Y → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ IsPeriodic χ ∧ ∀ y, rad y < 0.1304 → χ y = 1

structure Effective (H : Hardware P) (χ : Y → ℝ) (j : ℕ) : Prop where
  short :
    ∃ (E : ℕ) (rule : Rule P), ∀ K : ℕ, ∃ start ≥ 1, ∃ B, ∀ N,
      ∃ η ∈ Ioc 0 1, ∀ Q > 0, ∃ M,
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s, Model s H χ j → ∀ a b p,
      SetUp s f a b p h M → Geometry s f a b h η Q →
      let step := fun i => rule s i (p i)
      (∀ i ∈ Icc a b, Single s i ((h^E)⁻¹) (h^M) ∧ Step s i (p i) (step i) ((h^E)⁻¹)) ∧
      Descent s a b p step h E K start B N
  high :
    ∃ η ∈ Ioc 0 1, ∀ Q > 0, ∀ s, Model s H χ j → s.Sound →
      ∀ h back, LongRange s f η Q h back → s.Higher

/-- Short-scale wave estimates. -/
class API : Prop where
  choose {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (H : Hardware P) (f : Frame P) (valid : Valid H f) :
    ∃ χ, Cutoff χ ∧ ∀ᶠ j in atTop, Effective f H χ j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short
