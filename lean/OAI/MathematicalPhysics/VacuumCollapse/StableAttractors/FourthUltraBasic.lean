module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic

/-!
# Setting for very high frequency estimates

Shared between the short-step tile estimate and its uses
(Outer, EUltra, EXUltra).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

section
namespace Slab

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integer spatial Sobolev norm (internal, on the torus). -/
def H (n : ℕ) (u : Sp E) : ℝ := hNorm n u (Torus.cube 3)

end Slab
end

namespace Fourth.Ultra

open Slab
open scoped Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Data (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Sp E × Sp E

/-- Cauchy level n. -/
def Y (n : ℕ) (p : Data E) : ℝ := H n p.1 + H (n-1) p.2

/-- Extract the slice displacement and coordinate time derivative. -/
def data (t : ℝ) : St E →ₗ[ℝ] Data E :=
  (slice t).prod ((slice t).comp (SM.deriv 0))

def atPt (x : X 3) : Data E →ₗ[ℝ] E × E :=
  (SM.eval x).prodMap (SM.eval x)

def Vanishes (p : Data E) (s : Set (X 3)) : Prop := ∀ x ∈ s, atPt x p = 0

/-- Spatially periodic coefficients; no temporal periodicity assumed. -/
abbrev Medium (ι : Type) [Fintype ι] := St (Wave.Coeff ι)
abbrev Datum (ι : Type) [Fintype ι] := Data (ι → ℂ)
abbrev Fld (ι : Type) [Fintype ι] := St (ι → ℂ)

variable {ι : Type} [Fintype ι]

def IsWave (G : Medium ι) : Prop := ∀ y, (G y).p.Good

/-- Acceleration-normalized equation. -/
def op (G : Medium ι) (u : St (ι → E)) (y : X 4) : ι → E :=
  pds [0, 0] u y - (G y).acc u y

/-- The same data are used on every step. Propagation of the bounds
will concern points with outlet ≤ 0, and inhomogeneities and solutions
supported on the positive side of inlet. Use constants as dummies if
there is no inlet. -/
structure Setup (ι : Type) [Fintype ι] where
  base : Medium ι
  outlet : St ℝ
  inlet : St ℝ

/-- A buffer scale, large compared to motion on a step. -/
def margin (k : ℝ) : ℝ := k ^ (-0.1 : ℝ)

/-- Region (modulo periods) in which ray estimates may be needed. -/
def Zone (k : ℝ) (s : Setup ι) : Set (X 4) :=
  {y | s.outlet y ≤ margin k ∧ -margin k ≤ s.inlet y}

/-- Step grid on a (possibly hyperfinite) interval of indices. -/
structure Grid (k : ℝ) (τ : ℕ → ℝ) (i j : ℕ) : Prop where
  order : i ≤ j
  step (m : ℕ) : i ≤ m → m < j → τ (m+1) - τ m ∈ Set.Icc (1/k) (2/k)

/-- A pricing line for all paths up to fixed multiples of log k.
See `Rays` (Sixth.Tiles.Paths): growth rates for the diagonal potential
(i.e. the diagonal contribution within a block of the triangular estimate,
in log amplitude) and for frequency. Frequency may also pay a power toll.
Both have an extra unit power allowance. -/
structure Lane where
  diagonal : ℝ
  freq : ℝ
  toll : ℝ
  nonneg : 0 ≤ toll

def Lane.rate (l : Lane) (n : ℕ) := l.diagonal + n * l.freq

/-- Exponent accounting for free endpoint costs and the frequency toll. -/
def Lane.cost (l : Lane) (C : ℝ) (n : ℕ) := C * (n+1 : ℝ) + n * l.toll

section Asymptotic
variable (k : Scale)

/-- A slow cap on coefficients and all their spacetime derivatives. -/
def Quiet (δ : ℝ) (u : ℋ (St E)) : Prop :=
  ∀ (w : List (Fin 4)) (y : ℋ (X 4)),
    k.Bd (δ * (w.length + 1 : ℝ)) (pds w u y)

/-- Cost of hyperbolicity is small. -/
structure Bounds (δ : ℝ) (G : ℋ (Medium ι)) : Prop where
  wave : Ev (IsWave G)
  small (y : ℋ (X 4)) : k.Bd δ (G y).p
  gap (y : ℋ (X 4)) (ξ : ℋ (X 3)) :
    k.g.Dom (‖ξ‖^2) (k.val ^ δ * (G y).p.quad ξ)

abbrev SubHyper := Bounds (ι := ι) k 0

/-- The zone stays away from spatial cell edges. -/
def Fits (k : ℝ) (s : Setup ι) : Prop :=
  ∀ t x, X.cons t x ∈ Zone k s → ‖x‖ ≤ π → ‖x‖ ≤ π - margin k

/-- Smooth reference problem. -/
structure Mild (δ : ℝ) (s : ℋ (Setup ι)) : Prop where
  hyper : Bounds k δ s.base
  quiet : Quiet k δ s.base
  outlet : Quiet k δ s.outlet
  inlet : Quiet k δ s.inlet
  fits : Ev (Fits k.val s)

/-- Principal perturbation used in the true wave steps.
Smallness estimates only required on the time set; higher norms
need not be uniform. Hyperbolicity and lower-order agreement are global.
The exponent A is the requested smallness.
At low levels we ask for exact agreement. -/
structure Admissible (n d : ℕ) (A : ℝ) (G : ℋ (Medium ι)) (times : ℋ (Set ℝ))
    (G' : ℋ (Medium ι)) : Prop where
  wave : Ev (IsWave G')
  level : d ≤ n ∨ Ev (G' = G)
  lower : Ev (∀ y, (G' y).low = (G y).low)
  low (w : List (Fin 4)) (y : ℋ (X 4)) :
    w.length ≤ d → Ev (y 0 ∈ times) → k.Bd (-A) (pds w (G'-G : Medium ι).val y)
  high (t : ℋ ℝ) :
    Ev (t ∈ times) → k.Bd (-A) (H (n-1) (slice t (G'-G)))

/-- Smooth slice band of exponent x, with explicit prefactor. -/
def YBand (x b : ℝ) (p : ℋ (Data E)) : Prop :=
  ∀ m : ℕ, 1 ≤ m → k.Bd (b + x * m) (Y m p)

end Asymptotic

end Fourth.Ultra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
