module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Painting pulses

Used for the geometric optics construction in ADp. For any order `r`, we can
make short pulses that look like the pure degree `r` monomial near zero.
Continuing to sufficiently high orders lets us use *qualitative*
convergence through required orders for the approximation errors.

`render` produces packets from amplitude data. In the symbolic calculus
we don't have to follow packets globally; we can use `PaintAt`, describing
a packet locally, in terms of its finite expansions modulo tails.

Importantly, changes of the expansion coefficients need only preserve their
germs (individually). This makes it possible to use solutions of transport
equations with uncontrolled growth or domain sizes as the order increases.
At each fixed finite order the errors converge on a neighborhood; thus,
working over compact sets, we can pass back to stability in actual norms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

section
variable {ι : Type} {X E : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Tending to zero through a neighborhood. -/
def Faint (m : ℕ) (l : Filter ι) (u : ι → X → E) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, TendsCAt m l u 0 y

/-- Convergence through a neighborhood. -/
def Rises (m : ℕ) (l : Filter ι) (u : ι → X → E) (v : X → E) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, TendsCAt m l u v y

lemma faint_iff {m : ℕ} {l : Filter ι} {u : ι → X → E} {x} :
    Faint m l u x ↔ Rises m l u 0 x := Iff.rfl

end

/-- Truncation depth, width parameter. -/
abbrev Step := ℕ × ℝ

def pulseFilter : Filter Step :=
  atTop.curry (𝓝[>] 0)

def pulse (r j : ℕ) (i : Step) : ℝ → ℝ :=
  let χ : ContDiffBump (0 : ℝ) := default
  let k := r + i.1
  iteratedDeriv (i.1 - j) (fun t => χ (t / i.2) * (t ^ k / k.factorial))

section
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def through (r : ℕ) (φ : V n → ℝ) (a : ℕ → V n → E) (m : ℕ) (i : Step) (x : V n) : E :=
  ∑ j ∈ Finset.range (m+1), pulse r j i (φ x) • a j x

/-- A packet obtained from amplitude data. -/
def render (r : ℕ) (φ : V n → ℝ) (a : ℕ → V n → E) (i : Step) : V n → E :=
  through r φ a i.1 i

structure PaintAt (d r : ℕ) (φ : V n → ℝ) (a : ℕ → V n → E) (u : Step → V n → E)
    (x : V n) : Prop where
  cd : ContDiffAt ℝ d φ x
  amp : ∀ j, ContDiffAt ℝ d (a j) x
  through : ∀ m, m ≤ d → Faint m pulseFilter (u - Record.through r φ a m) x

lemma PaintAt.of_le {d m r : ℕ} {φ : V n → ℝ} {a : ℕ → V n → E} {u x}
    (h : PaintAt d r φ a u x) (le : m ≤ d) : PaintAt m r φ a u x :=
  have l : (m : ℕ∞ω) ≤ d := by exact_mod_cast le
  ⟨h.cd.of_le l, fun j => (h.amp j).of_le l, fun k b => h.through k (b.trans le)⟩
end

/-- Smoothness and linearity in fibers, without bundling (to keep types simple). -/
structure FiberLinearAt (d : ℕ) {n : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V n → E → F) (x : V n) : Prop where
  cd : ∀ z, ContDiffAt ℝ d (Function.uncurry L) (x, z)
  linear : ∀ᶠ y in 𝓝 x, IsLinearMap ℝ (L y)

namespace Paint

/-- A variable coefficient operator. -/
abbrev Rule (n : ℕ) (E F : Type) :=
  V n → E × (Fin n → E) → F

variable {n : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def op (L : Rule n E F) (u : V n → E) (x : V n) : F :=
  L x (u x, fun i => pd i u x)

def topPart (L : Rule n E F) (φ : V n → ℝ) (a : V n → E) (x : V n) : F :=
  L x (0, fun i => pd i φ x • a x)

end Paint

open Paint
class PaintAPI : Prop where
  renders {d n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (r : ℕ) {φ : V n → ℝ} {a : ℕ → V n → E}
      (hφ : ContDiff ℝ d φ) (ha : ∀ j, ContDiff ℝ d (a j)) :
    (∀ i, ContDiff ℝ d (render r φ a i)) ∧
      ∀ x, PaintAt d r φ a (render r φ a) x

  congr {n d r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {φ ψ : V n → ℝ} {a b : ℕ → V n → E} {u v x}
      (h : PaintAt d r φ a u x) (hφ : ψ =ᶠ[𝓝 x] φ)
      (hb : ∀ j, b j =ᶠ[𝓝 x] a j) (hv : Faint d pulseFilter (v - u) x) :
    PaintAt d r ψ b v x

  post {n d r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {L : V n → E → F} {φ : V n → ℝ} {a u x}
      (h : PaintAt d r φ a u x) (hL : FiberLinearAt d L x) :
    PaintAt d r φ (fun j y => L y (a j y)) (fun i y => L y (u i y)) x

  comp {m n d r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a : ℕ → V n → E} {φ u} {f : V m → V n} {x}
      (h : PaintAt d r φ a u (f x)) (hf : ContDiffAt ℝ d f x) :
    PaintAt d r (φ ∘ f) (fun j => a j ∘ f) (fun i => u i ∘ f) x

  add {n d r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a b : ℕ → V n → E} {φ u v x}
      (h : PaintAt d r φ a u x) (h' : PaintAt d r φ b v x) :
    PaintAt d r φ (a + b) (u + v) x

  sub {n d r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a b : ℕ → V n → E} {φ u v x}
      (h : PaintAt d r φ a u x) (h' : PaintAt d r φ b v x) :
    PaintAt d r φ (a - b) (u - v) x

  prod {n d r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {a : ℕ → V n → E} {b : ℕ → V n → F} {φ u v x}
      (h : PaintAt d r φ a u x) (h' : PaintAt d r φ b v x) :
    PaintAt d r φ (fun j y => (a j y, b j y)) (fun i y => (u i y, v i y)) x

  away {n d r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a : ℕ → V n → E} {φ u x}
      (h : PaintAt d r φ a u x) (hne : φ x ≠ 0) :
    Faint d pulseFilter u x

  faint {n d r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a : ℕ → V n → E} {φ u x}
      (h : PaintAt d r φ a u x) (hz : ∀ j, j ≤ d → a j =ᶠ[𝓝 x] 0) :
    Faint d pulseFilter u x

  /-- Apply a first-order operator, when its principal symbol at the phase
  normal annihilates the leading coefficient as a germ. -/
  operate {n d r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {L : Rule n E F} {a : ℕ → V n → E} {φ u x}
      (h : PaintAt (d+1) r φ a u x) (hL : FiberLinearAt d L x)
      (hz : topPart L φ (a 0) =ᶠ[𝓝 x] 0) :
    PaintAt d r φ (fun j => op L (a j) + topPart L φ (a (j+1)))
      (fun i => op L (u i)) x

  /-- Reading any derivatives at a point of the front has a limit, and
  the leading slot depends just on the leading amplitude there. -/
  leading {n d r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a : ℕ → V n → E} {φ u x}
      (h : PaintAt d r φ a u x) (hz : φ x = 0) {k : ℕ} (l : Fin k → Fin n) (le : k ≤ d) :
    ∃ v, Tendsto (fun i => pds (List.ofFn l) (u i) x) pulseFilter (𝓝 v) ∧
      (k < r → v = 0) ∧
      (k = r → v = (∏ i, pd (l i) φ x) • a 0 x)

namespace PaintAt
export PaintAPI (congr post comp add sub prod away faint operate leading)
end PaintAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
