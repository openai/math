module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroVolume
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weak representatives

Local distributions for [V] Chapters I–J are handled using smooth approximants.
Thus, e.g., differentiation of distributions is written as ordinary differentiation;
on the domain of validity it denotes the distributional derivative of the given
field. Wrangling Fourier series of test functions or charts of an LF-space is not
necessary for such computations.

`𝒲 T` is a sequence in `T` whose index is implicit, similar to the syntax for
indexing by the current object `Cur` (but an orthogonal index). For `u : 𝒲 (E → V)`,
`WAt u x` says it is smooth on a neighborhood (at each index), converging against
test functions there. Values in a finite-dimensional real vector space `V`.
Use the ordinary local operations on fields. Setoid-style API with
`WEq u v x` asserting they're valid representatives with the same weak limit
locally; no actual quotient types.

`PWAt`, `PWEq` are the analogues for smooth families of distributions, with
uniform bounds (not necessarily uniform convergence) over an additional index.

Reader's tip: implicit lambda insertion makes formulas on sequences look like
formulas on values. `u` in sequence position elaborates as the sequence itself
(or its η-expansion); `probe u φ` in sequence position applies `probe`
termwise. For example, in the RHS of `pair` below there is no literal local
variable of type `Tick` at the start; Lean inserts a lambda around
`probe u φ` because `wlim` expects a sequence. Best not nest `Tick` scopes (and
can write `@u` for a local variable to disable implicit arguments).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

open Filter Topology

/-- Index of smooth representatives. -/
class Tick where n : ℕ

scoped macro:max "𝒲 " x:term:max : term => `([Tick] → $x)

def seq {V : Type*} (x : 𝒲 V) (n : ℕ) : V := @x ⟨n⟩

/-- Limit, intended when `Converges`. -/
def wlim {V : Type*} [TopologicalSpace V] [Nonempty V] (x : 𝒲 V) :=
  limUnder atTop (seq x)

def Converges {V : Type*} [TopologicalSpace V] [Nonempty V] (x : 𝒲 V) : Prop :=
  Tendsto (seq x) atTop (𝓝 (wlim x))

variable {E V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth test supported on a compact subset of `D`. -/
structure Test (D : Set E) (φ : E → V) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  supp : tsupport φ ⊆ D

/-- Pairing with a function. Also used termwise on representatives,
with the `Tick` index implicit. -/
def probe (u : E → V) (φ : E → ℝ) : V := ∫ x, φ x • u x

/-- Pairing with the limit, intended when valid and on a test. -/
def pair (u : 𝒲 (E → V)) (φ : E → ℝ) : V := wlim (probe u φ)

/-- Valid representative: smooth and converging on all tests.
Usually on an open set; with finite-dimensional spaces and coordinate volume,
valid representatives determine distributions there. -/
structure Valid (D : Set E) (u : 𝒲 (E → V)) : Prop where
  smooth : ∀ [Tick], COn ⊤ u D
  conv {φ} : Test D φ → Converges (probe u φ)

/-- Smooth sequence with weak limit, locally at x. -/
def WAt (u : 𝒲 (E → V)) (x : E) : Prop :=
  ∃ D ∈ 𝓝 x, Valid D u

def WOn (u : 𝒲 (E → V)) (D : Set E) : Prop := ∀ x ∈ D, WAt u x

/-- Equality of the weak limits, locally. -/
structure WEq (u v : 𝒲 (E → V)) (x : E) : Prop where
  left : WAt u x
  right : WAt v x
  pair_near : ∃ D ∈ 𝓝 x, ∀ ⦃φ⦄, Test D φ → pair u φ = pair v φ

variable {P ι A : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]

/-- A section of a parameter derivative. -/
def cut (u : P × E → V) (w : List ι) (p : P) (x : E) : V :=
  pds w (fun q => u (q, x)) p

/-- Validity on a box, with probe convergence and bounds also for parameter derivatives.
Note `bounded` is uniform on `s`; on an open parameter domain, one typically has
such bounds on each compact subset. -/
structure PValid (s : Set P) (D : Set E) (u : A → 𝒲 (P × E → V)) : Prop where
  smooth (a : A) [Tick] : COn ⊤ (u a) (s ×ˢ D)
  conv (a : A) {p : P} (hp : p ∈ s) (w : List ι) {φ} :
    Test D φ → Converges (probe (cut (u a) w p) φ)
  bounded (w : List ι) {φ} (h : Test D φ) :
    ∃ C, ∀ (a : A) [Tick], ∀ p ∈ s, ‖probe (cut (u a) w p) φ‖ ≤ C

/-- Locally valid smooth family of distributions with uniform bounds. -/
def PWAt (u : A → 𝒲 (P × E → V)) (p : P) (x : E) : Prop :=
  ∃ s ∈ 𝓝 p, ∃ D ∈ 𝓝 x, PValid s D u

/-- Equality of smooth families of distributions, locally. -/
structure PWEq (u v : A → 𝒲 (P × E → V)) (p : P) (x : E) : Prop where
  left : PWAt u p x
  right : PWAt v p x
  eq_near : ∀ᶠ z in 𝓝 (p, x), ∀ a, WEq (fun y => u a (z.1, y)) (fun y => v a (z.1, y)) z.2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
