module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Tempo
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Non-exception via a two-power Euler system (PRS, I.C; SB Rb6)

Low interface for continuation of the scattering test and the reflected
zero-set argument. In application:

* `U` is the space of polar metric variables, `W` derivatives excluding the
  angular TF slot, `D` a shifted derivative in that slot. `G` is continuous
  packet data in a fixed energy band (angular polynomial cutoff).
* `Input` is finite-dimensional center data plus turn data;
  `Out` is (metric, transverse packet) horizon data.
* `Stage.Y` is a **weighted** state on a short interval approaching the horizon.
  It has two copies of `G`, the transverse and tail slots.
* The real scattering map sends input to horizon data (= traces read from
  `Stage.Y`), on a real amplitude interval and `Re z ≥ 0`. For analytic
  continuation we demand stage data also on complex strips; here the
  `Y` need not have limits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Function Metric Set
open scoped Topology

open scoped FastInstances FastInstances.Normed Tempo

/-- Complex Banach space. Uses induced real scalars also (we will apply this
to spaces whose real space structure is by restriction, so this gives definitional
equality even inside `HasDerivWithinAt`). -/
structure Space where
  carrier : Type
  [n : NormedAddCommGroup carrier]
  [c : NormedSpace ℂ carrier]
  [complete : CompleteSpace carrier]

instance : CoeSort Space Type := ⟨Space.carrier⟩

attribute [instance] Space.n Space.c Space.complete

abbrev Space.of (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] : Space :=
  { carrier := E }

structure World where
  U : Space
  W : Space
  D : Space
  F : Space
  G : Space
  [fu : FiniteDimensional ℂ U]
  [fw : FiniteDimensional ℂ W]
  [fd : FiniteDimensional ℂ D]
  [ff : FiniteDimensional ℂ F]

attribute [instance] World.fu World.fw World.fd World.ff

namespace World

variable (m : World)

abbrev S := m.U × m.W × m.D
abbrev E := m.S × m.G × m.G

abbrev Input := (m.U × m.F) × m.G
abbrev Out := m.U × m.G

def look : m.E →L[ℂ] m.Out :=
  ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.fst ..)).prod
    ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..))

theorem look_apply (v : m.E) : m.look v = (v.1.1, v.2.1) := rfl

def square : m.Out →L[ℂ] m.Input :=
  ((ContinuousLinearMap.fst ..).prod 0).prod (ContinuousLinearMap.snd ..)

theorem square_apply (v : m.Out) : m.square v = ((v.1, 0), v.2) := rfl

def block (f : m.Input →L[ℂ] m.Out) : m.G →L[ℂ] m.G :=
  (ContinuousLinearMap.snd ..).comp (f.comp (ContinuousLinearMap.inr ..))

theorem block_apply (f : m.Input →L[ℂ] m.Out) (v : m.G) :
    m.block f v = (f (0, v)).2 := rfl

/-- Scalar on each slot, sharing the scalar in both trace slots. -/
def scale (a b c d : ℂ) : m.E →L[ℂ] m.E :=
  ContinuousLinearMap.prodMap
    (ContinuousLinearMap.prodMap (a • ContinuousLinearMap.id ..)
      (ContinuousLinearMap.prodMap (b • ContinuousLinearMap.id ..)
        (c • ContinuousLinearMap.id ..)))
    (ContinuousLinearMap.prodMap (a • ContinuousLinearMap.id ..)
      (d • ContinuousLinearMap.id ..))

theorem scale_apply (a b c d : ℂ) (v : m.E) :
    m.scale a b c d v =
      ((a • v.1.1, b • v.1.2.1, c • v.1.2.2), a • v.2.1, d • v.2.2) := rfl

def diag (b z : ℂ) : m.E →L[ℂ] m.E :=
  m.scale 0 0.3 (b * (1 + z) - 0.5) (b * (1 + z) + 0.1)

end World

/-- Input powers controlling horizon asymptotics. -/
def powers (b : ℂ) (x : ℝ) : ℂ × ℂ :=
  ((x : ℂ) ^ (0.01 : ℂ), (x : ℂ) ^ (b - 0.99))

/-- Bijective modulo compact. -/
def Fred {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E) : Prop :=
  ∃ B : E →L[ℂ] E, Bijective B ∧ IsCompactOperator (T - B)

variable {m : World}

/-- Local holomorphic data in `(a, z)`, also in the power bidisk variables. -/
structure Stage (m : World) where
  x₀ : ℝ
  ρ : ℝ
  B : ℂ → ℂ
  L : ℂ × ℂ → ℂ × ℂ → (m.E →L[ℂ] m.E)
  Y : ℂ × ℂ → ℝ → (m.Input →L[ℂ] m.E)

namespace Stage

variable (s : Stage m)

def coeff (p : ℂ × ℂ) (x : ℝ) : m.E →L[ℂ] m.E :=
  m.diag (s.B p.1) p.2 + s.L p (powers (s.B p.1) x)

structure Good (D Z : Set ℂ) : Prop where
  openD : IsOpen D
  openZ : IsOpen Z
  x₀_pos : 0 < s.x₀
  x₀_le : s.x₀ ≤ 1
  small : s.x₀ ^ (0.005 : ℝ) < s.ρ
  re : ∀ a ∈ D, 0.995 ≤ (s.B a).re
  diffB : DifferentiableOn ℂ s.B D
  diffL : DifferentiableOn ℂ (uncurry s.L) ((D ×ˢ Z) ×ˢ ball 0 s.ρ)
  zeroL : ∀ p ∈ D ×ˢ Z, s.L p 0 = 0
  /-- No direct coupling tail → transverse. -/
  trans : ∀ p ∈ D ×ˢ Z, ∀ q ∈ ball (0 : ℂ × ℂ) s.ρ, ∀ v : m.G,
    (s.L p q (0, 0, v)).2.1 = 0
  contY : ContinuousOn (uncurry s.Y) ((D ×ˢ Z) ×ˢ Ioc 0 s.x₀)
  diffY : ∀ x ∈ Ioc 0 s.x₀, DifferentiableOn ℂ (fun p => s.Y p x) (D ×ˢ Z)
  euler : ∀ p ∈ D ×ˢ Z, ∀ x ∈ Ioc 0 s.x₀,
    HasDerivWithinAt (s.Y p)
      ((x : ℂ)⁻¹ • (s.coeff p x).comp (s.Y p x)) (Ioc 0 s.x₀) x

structure Match (A : ℝ) (b : ℝ → ℝ)
    (W : ℝ → ℂ → (m.Input →L[ℂ] m.Out)) (D Z : Set ℂ) : Prop where
  agrees : ∀ a ∈ Icc 0 A, (a : ℂ) ∈ D → s.B a = (b a : ℂ)
  fred : ∀ a ∈ Icc 0 A, (a : ℂ) ∈ D → ∀ z ∈ Z,
    Fred (m.block (m.look.comp (s.Y (a, z) s.x₀)))
  tends : ∀ a ∈ Icc 0 A, (a : ℂ) ∈ D → ∀ z ∈ Z, 0 ≤ z.re →
    Tendsto (fun x => m.look.comp (s.Y (a, z) x)) (𝓝[>] 0) (𝓝 (W a z))

end Stage

/-- A family of local stages covering a real amplitude interval, describing
the scatterer `W` for every closed-right-half-plane frequency. -/
structure Schedule (A : ℝ) (b : ℝ → ℝ) (W : ℝ → ℂ → (m.Input →L[ℂ] m.Out)) : Prop where
  nonneg : 0 ≤ A
  one_le : ∀ a ∈ Icc 0 A, 1 ≤ b a
  stage : ∀ a ∈ Icc 0 A, ∀ R : ℝ, 0 < R →
    ∃ (D : Set ℂ) (s : Stage m), (a : ℂ) ∈ D ∧
      s.Good D (ball 0 R) ∧ s.Match A b W D (ball 0 R)

/-- Finiteness of the three kinds of right-half-plane surjectivity exceptions.
The third is a **projection**, not just a finiteness statement for each individual
frequency (the key reflected-zero-set conclusion). -/
structure Sparse (A : ℝ) (exceptional : ℝ → ℂ → Prop) : Prop where
  vertical : ∀ a ∈ Icc 0 A, Set.Finite {z | 0 ≤ z.re ∧ exceptional a z}
  horizontal : ∀ z : ℂ, 0 ≤ z.re → Set.Finite {a | a ∈ Icc 0 A ∧ exceptional a z}
  imaginary : Set.Finite {a | a ∈ Icc 0 A ∧ ∃ z : ℂ, z.re = 0 ∧ exceptional a z}

/-- A priori control in a single stage (before constructing the scatterer). -/
class EulerTheory : Prop where
  trace {m : World} {s : Stage m} {D Z : Set ℂ} {p : ℂ × ℂ} :
    s.Good D Z →
    p ∈ D ×ˢ Z →
    0.5 ≤ ((s.B p.1) * (1 + p.2)).re →
    (∃ M, ∀ x ∈ Ioc 0 s.x₀, ‖s.Y p x‖ ≤ M) ∧
      ∃ l, Tendsto (fun x => m.look.comp (s.Y p x)) (𝓝[>] 0) (𝓝 l)

/-- Non-exception theorem. -/
class ExceptionTheory : Prop where
  fred {m : World} {A : ℝ} {b : ℝ → ℝ} {W : ℝ → ℂ → (m.Input →L[ℂ] m.Out)} :
    Schedule A b W → ∀ a ∈ Icc 0 A, ∀ z : ℂ, 0 ≤ z.re →
      (Injective ((W a z).comp m.square) ↔ Surjective ((W a z).comp m.square)) ∧
        (Injective (m.block (W a z)) ↔ Surjective (m.block (W a z)))

  sparse {m : World} {A : ℝ} {b : ℝ → ℝ} {W : ℝ → ℂ → (m.Input →L[ℂ] m.Out)} :
    Schedule A b W →
    (∃ K, ∀ a ∈ Icc 0 A, ∀ z : ℂ, 0 ≤ z.re → K < ‖z‖ → Injective ((W a z).comp m.square)) →
    (∀ z : ℂ, 0 ≤ z.re → Surjective (W 0 z)) →
    Sparse A (fun a z => ¬ Surjective (W a z))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris
