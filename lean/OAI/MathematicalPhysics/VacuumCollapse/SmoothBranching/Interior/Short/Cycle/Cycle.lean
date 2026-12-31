module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Plant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep

/-!
# Linear estimates on a cycle

One ingredient for `Interior.Short`. We use wave estimates on a fixed cylinder
over the spatial torus. In addition to local lower-order terms, a forcing may
depend linearly on the solution via delayed interior readings.

At the end of the cycle we reset the data by a spatial cutoff. This also
allows for a localized estimate, in terms of the initial data and forcing
restricted to a suitable footprint in the disk.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Cycle

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open scoped Extensions.Matrix

open PDE

sb_fix_matrix

local notation "X" => V 4
local notation "Y" => V 3
local notation "M" => Mat 4 4

/-- Fixed parameters. -/
structure Spec where
  T : ℝ
  o : ℝ
  δ : ℝ
  χ : Y → ℝ
  K : Set M
  B : ℝ

variable (s : Spec)

structure Valid : Prop where
  o : 0 < s.o
  period : 4 * s.o < s.T
  δ : s.δ ∈ Ioo 0 0.000001
  cutoff : ContDiff ℝ ∞ s.χ
  per : IsPeriodic s.χ
  supp : ∀ y, ‖y‖ ≤ 0.5 → 0.1304 + 2 * s.δ ≤ rad y → s.χ y = 0
  compact : IsCompact s.K
  sliced : ∀ a ∈ s.K, Sliced a⁻¹
  bound : 1 ≤ s.B

def Spec.I : Set ℝ := Ioo (-2 * s.o) (s.T + 2 * s.o)

def Spec.J : Set ℝ := Icc (-s.o) (s.T + s.o)

def Spec.radius (t : ℝ) : ℝ :=
  0.1304 - 4 * s.δ + 8 * s.δ * (t / s.T)

def Spec.core : Set X :=
  {x | x 0 ∈ Icc 0 s.T ∧ rad (sp x) ≤ s.radius (x 0)}

def Spec.foot : Set X :=
  {x | x 0 ∈ Icc 0 s.T ∧ rad (sp x) ≤ s.radius (x 0) + s.δ}

/-- Coefficients. -/
structure Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : X → M
  b : X → High.Lower E
  signal : (X → E) → X → E

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Op E)

def Op.apply (u : X → E) (x : X) : E :=
  wavePrincipal (L.a x) u x - (L.b x (u x, grad u x) + L.signal u x)

def Delay (k : ℕ) (B : ℝ) : Prop :=
  ∀ u, Regular s.I u → ∀ t ∈ Icc 0 s.T, ∀ r ≥ (0 : ℝ),
    (∀ x ∈ slab (Ioo s.o t), rad (sp x) ≤ 0.13039 → jnorm 1 u x ≤ r) →
    ∀ x ∈ slab s.I, x 0 < t + 3 * s.o → jnorm k (L.signal u) x ≤ B * r

structure Good (m : ℕ) (P : ℝ) : Prop where
  reg_a : Regular s.I L.a
  reg_b : Regular s.I L.b
  symm : ∀ x ∈ slab s.I, (L.a x).IsSymm
  compact : MapsTo L.a (slab s.J) s.K
  low_a : ∀ x ∈ slab s.J, jnorm 6 L.a x ≤ s.B
  low_b : ∀ x ∈ slab s.J, jnorm 6 L.b x ≤ s.B
  high_a : full s.J (m - 1) L.a ≤ P
  high_b : full s.J (m - 1) L.b ≤ P
  reg {u} : Regular s.I u → Regular s.I (L.signal u)
  sub {u v} : Regular s.I u → Regular s.I v →
    EqOn (L.signal (u - v)) (L.signal u - L.signal v) (slab s.I)
  smul {u} : Regular s.I u →
    ∀ c : ℝ, EqOn (L.signal (c • u)) (c • L.signal u) (slab s.I)
  delay : Delay s L 6 s.B
  delay_high : Delay s L (m - 1) P

def Out : Prop :=
  ∀ x ∈ s.core, 0 < x 0 → PastStep (fun y => (L.a y)⁻¹) s.core x

def Spec.reset (u : X → E) : State E :=
  cut s.χ (state u s.T)

/-- The equation needs to hold on the closed slab. We require an open
extension to make signal operations and spatial periodicity uniform. -/
structure Hom (u : X → E) : Prop where
  reg : Regular s.I u
  eqn : EqOn (L.apply u) 0 (slab s.J)

/-- Uniform estimates at level m. The homogeneous estimate on data
is triangular in the energy level, with a uniform bound on the diagonal. -/
structure Estimates (m : ℕ) (C loss : ℝ) : Prop where
  solve : ∀ d, GoodState d → ∃ u, Hom s L u ∧ state u 0 = d
  estimate {u} : Regular s.I u →
    full s.J m u ≤ loss * (energy m (state u 0) + full s.J (m-1) (L.apply u))
  low {u} : Hom s L u →
    energy 5 (s.reset u) ≤ C * energy 5 (state u 0)
  triangular {u} : Hom s L u → ∀ k ∈ Icc 6 m,
    energy k (s.reset u) ≤ C * energy k (state u 0) + loss * energy (k-1) (state u 0)
  interior : Out s L → ∀ u, Regular s.I u →
    (∀ y, rad y < 0.1304 → (state u 0).1 y = 0 ∧ (state u 0).2 y = 0) →
    energy m (s.reset u) ≤ loss * High.sob s.foot (m-1) (L.apply u)

class Theory : Prop where
  estimates (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Spec) (vs : Valid s) (m : ℕ) (hm : 10 ≤ m) :
    ∃ C ≥ (1 : ℝ), ∃ n : ℕ, ∀ P ≥ (2 : ℝ), ∀ L : Op E, Good s L m P →
      Estimates s L m C (P ^ n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Cycle
