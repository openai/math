module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Propagation and crossing — equation on transposed tests

In [V] I we apply propagation to an adjoint kernel. Thus we assume
an equation in the literal weak form: pair against test vectors
and operate on tests.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory

open Filter Topology

/-- Operator coefficients on tests, in spacetime dimension n+1. -/
structure TransWave (n : ℕ) (P ι : Type) [Fintype ι] where
  a : Fin (n+1) → Fin (n+1) → P × X (n+1) → ℝ
  b : Fin (n+1) → P × X (n+1) → ((ι → ℝ) →L[ℝ] (ι → ℝ))
  c : P × X (n+1) → ((ι → ℝ) →L[ℝ] (ι → ℝ))

namespace TransWave

variable {P ι : Type} [Fintype ι] {n : ℕ} (L : TransWave n P ι)

def op (p : P) (φ : X (n+1) → ι → ℝ) (x : X (n+1)) : ι → ℝ :=
  (∑ i, ∑ j, L.a i j (p, x) • pd i (pd j φ) x) +
    (∑ i, L.b i (p, x) (pd i φ x)) + L.c (p, x) (φ x)

/-- Principal symbol polynomial (no i). -/
def symb (p : P) (x ξ : X (n+1)) : ℝ :=
  ∑ i, ∑ j, L.a i j (p, x) * ξ i * ξ j

variable {κ A : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P κ]

/-- The equation `L* u = f`, on an open box (pair against test vectors; transpose
the operator onto tests). Limits in `eqn` make sense by validity. -/
structure Eqn (U : Set P) (D : Set (X (n+1))) (u f : A → 𝒲 (P × X (n+1) → ι → ℝ)) : Prop where
  U_open : IsOpen U
  D_open : IsOpen D
  field : PWOn u U D
  source : PWOn f U D
  a (i j) : COn ⊤ (L.a i j) (U ×ˢ D)
  b (i) : COn ⊤ (L.b i) (U ×ˢ D)
  c : COn ⊤ L.c (U ×ˢ D)
  eqn : ∀ p ∈ U, ∀ (k : A) (φ), Test D φ →
    wlim (∫ x, u k (p, x) ⬝ᵥ L.op p φ x) = wlim (∫ x, f k (p, x) ⬝ᵥ φ x)

end TransWave

/-! ## Crossing configuration

For [V] I4, a transposed equation as above is driven (up to smooth)
by a source concentrated
on a line, in adapted coordinates. We record the entire local configuration
in one structure. The coordinates used here are for a single crossing only.

- Physical point: `x = (s, t, p)`, last slot in the transverse plane.
  The source is on the line along `s`. We probe the field along `t` lines.
- `u`, `v`: emitter and receiver parameters; contact relation `u = μ(v)`.
  At parameter pair `(u, v)`, probe at `p = u - μ(v)`.
-/

namespace Crossing

abbrev Pt := X 4
abbrev Plane := X 2

def place (s t : ℝ) (p : Plane) : Pt := X.cons s (X.cons t p)
def ray (s : ℝ) : Pt := place s 0 0

variable {ι : Type} [Fintype ι]

abbrev Col (ι : Type) := ι → ℝ

structure Scene (ι : Type) [Fintype ι] where
  /-- Neighborhoods for receiver parameter and physical point, resp. -/
  V : Set Plane
  D : Set Pt
  /-- Operator coefficients on tests. -/
  a : Fin 4 → Fin 4 → Plane × Pt → ℝ
  b : Fin 4 → Plane × Pt → (Col ι →L[ℝ] Col ι)
  c : Plane × Pt → (Col ι →L[ℝ] Col ι)
  /-- Field. -/
  w : 𝒲 (Plane × Pt → Col ι)
  /-- Ray and smooth source coefficients. -/
  g : Plane × Pt → Col ι
  f : Plane × Pt → Col ι
  /-- Integration weight. -/
  h : Plane × Pt → Col ι
  /-- Zero-impact relation `u = μ(v)`. -/
  μ : Plane → Plane

namespace Scene

variable (S : Scene ι)

def op (v : Plane) (φ : Pt → Col ι) (x : Pt) : Col ι :=
  (∑ i, ∑ j, S.a i j (v, x) • pd i (pd j φ) x) +
    (∑ i, S.b i (v, x) (pd i φ x)) + S.c (v, x) (φ x)

/-- Hypotheses for the crossing lemma. The system has scalar principal part;
ellipticity required at transverse covectors. Wavefront hypothesis on representatives:
at covectors annihilating the `t` axis, only conormals of the source line are allowed. -/
structure Good : Prop where
  V0 : (0 : Plane) ∈ S.V
  D0 : (0 : Pt) ∈ S.D
  Vopen : IsOpen S.V
  Dopen : IsOpen S.D
  a (i j) : COn ⊤ (S.a i j) (S.V ×ˢ S.D)
  b (i) : COn ⊤ (S.b i) (S.V ×ˢ S.D)
  c : COn ⊤ S.c (S.V ×ˢ S.D)
  g : COn ⊤ S.g (S.V ×ˢ S.D)
  f : COn ⊤ S.f (S.V ×ˢ S.D)
  h : TestFamily S.V S.D S.h
  μ : COn ⊤ S.μ S.V
  μ0 : S.μ 0 = 0
  rank : Function.Bijective (fderiv ℝ S.μ 0)
  field : PWOn (fun _ : Unit => S.w) S.V S.D
  eqn : ∀ v ∈ S.V, ∀ φ, Test S.D φ →
    wlim (∫ x, S.w (v, x) ⬝ᵥ S.op v φ x) =
      (∫ x, S.f (v, x) ⬝ᵥ φ x) +
      (∫ s : ℝ, S.g (v, ray s) ⬝ᵥ φ (ray s))
  front : ∀ v ∈ S.V, ∀ x ∈ S.D, ∀ ξ : Pt, ξ 1 = 0 →
    PWF (fun _ : Unit => S.w) v x ξ → x = ray (x 0) ∧ ξ 0 = 0
  elliptic : ∀ z ∈ S.V ×ˢ S.D, ∀ ξ : Pt, ξ ≠ 0 → ξ 0 = 0 → ξ 1 = 0 →
    ∑ i, ∑ j, S.a i j z * ξ i * ξ j ≠ 0
  signal : S.g (0, 0) ⬝ᵥ S.h (0, 0) ≠ 0

/-- t-line reading at `s=0, p=u−μ(v)`, used off zero impact. -/
def reading (v u : Plane) : ℝ :=
  wlim (∫ t : ℝ, S.w (v, place 0 t (u-S.μ v)) ⬝ᵥ S.h (v, place 0 t (u-S.μ v)))

/-- Detector at receiver parameter zero and emitter parameter `u`. -/
def detect (u : Plane) : ℝ :=
  pd 0 (pd 1 (fun v => pd 0 (pd 1 (S.reading v)) u)) 0

end Scene
end Crossing

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
