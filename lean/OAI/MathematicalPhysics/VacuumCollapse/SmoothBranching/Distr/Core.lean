module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Analysis.Complex.Exponential

/-!
# Distributions as weakly converging sequences

Core definitions. We use sequences of smooth functions, no quotient:
equalities are always tested, or sometimes established even on representatives!
This gives an easy differential-operator calculus. For restriction and more general
pullback there is also a representative-level theorem, via wavefront set bounds
uniform on the chosen representatives.

A sequence is indexed by naturals using an auto-inserted index, à la `Ultra`
(but with ordinary convergence). Write `u : Sq (E → F)`; e.g. `Weak (fderiv ℝ u) x`.
Use real finite-dimensional normed spaces, with a fixed Haar volume on the domain for
testing. Where we need bounds on parameter families, use both indices:
`u : Hy (Sq (E → F))`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Ultra
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-- Indexing our sequences. No global instance! -/
class RIdx where
  /-- Underlying natural. -/
  index : ℕ
deriving Inhabited

/-- Convergence at infinity for sequences. -/
def tail : Filter RIdx := atTop.map RIdx.mk

/-- Sequences with auto-inserted index. -/
abbrev Sq (α : Sort*) := [RIdx] → α

/-- Sequence converges to a limit. -/
def Conv {α : Type*} [TopologicalSpace α] (s : Sq α) (z : α) : Prop :=
  Tendsto @s tail (𝓝 z)

/-- Limit if exists. -/
def sqlim {α : Type*} [TopologicalSpace α] [Nonempty α] (s : Sq α) : α :=
  limUnder tail @s

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth *near* x (stronger than `ContDiffAt ℝ ∞`). -/
def Sm (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

/-- Test function. -/
structure Test (a : E → F) (s : Set E) : Prop where
  cd : ContDiff ℝ ∞ a
  compact : HasCompactSupport a
  support : tsupport a ⊆ s

variable [MeasureSpace E]

/-- Test pairing, with smooth function. -/
def eval (f : E → F) (a : E → F →L[ℝ] G) : G :=
  ∫ x, a x (f x)

/-- Test pairing (if limit exists). -/
def pair (u : Sq (E → F)) (a : E → F →L[ℝ] G) : G :=
  sqlim (eval u a)

/-- Smooth representatives. -/
def Reps (u : Sq (E → F)) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ [RIdx], ContDiffAt ℝ ∞ u y

/-- Weak convergence locally at x (our representation of a distribution). -/
structure Weak (u : Sq (E → F)) (x : E) : Prop where
  reps : Reps u x
  localConv : ∃ s ∈ 𝓝 x, ∀ a : E → F →L[ℝ] ℝ, Test a s → ∃ z, Conv (eval u a) z

/-- Difference tends to zero weakly (and is smooth). -/
structure Same (x : E) (u v : Sq (E → F)) : Prop where
  reps_sub : Reps (u - v) x
  localConv : ∃ s ∈ 𝓝 x, ∀ a : E → F →L[ℝ] ℝ, Test a s → Conv (eval (u - v) a) 0

scoped notation:50 u:51 " =ᵈ[" x "] " v:51 => Same x u v

/-- Matches a smooth function near x. Implies `Weak`. -/
def Smooth (u : Sq (E → F)) (x : E) : Prop :=
  ∃ f : E → F, Sm f x ∧ u =ᵈ[x] f

/-- Value, meaningful at smooth points. -/
def value (u : Sq (E → F)) (x : E) : F :=
  (Classical.epsilon fun f => Sm f x ∧ u =ᵈ[x] f) x

/-- Norm bound on test functional (unbundled) in terms of jet norm. -/
def TestBound (L : (E → F) → G) (s : Set E) (k : ℕ) (C : ℝ) : Prop :=
  ∀ ⦃a⦄, Test a s → ∀ ⦃r : ℝ⦄, (∀ x, jnorm k a x ≤ r) → ‖L a‖ ≤ C * r

/-- Continuity of test functional, used for realization. -/
structure ContinuousTest (L : (E → F) → G) (s : Set E) : Prop where
  add : ∀ ⦃a b⦄, Test a s → Test b s → L (a + b) = L a + L b
  smul : ∀ ⦃a⦄, Test a s → ∀ c : ℝ, L (c • a) = c • L a
  bound : ∀ x ∈ s, ∃ t ∈ 𝓝 x, ∃ k C, TestBound L t k C

/-- Realize test functional by our representation (if possible). -/
def realize (L : (E → F →L[ℝ] ℝ) → ℝ) (s : Set E) : Sq (E → F) :=
  @Classical.epsilon (Sq (E → F)) _ (fun u => (∀ x ∈ s, Weak u x) ∧
    ∀ a, Test a s → pair u a = L a)

variable {I : Type} [Fintype I]

/-- Pairing via dot product. -/
def dotPair (u : Sq (E → I → ℝ)) (a : E → I → ℝ) : ℝ :=
  sqlim (∫ x, a x ⬝ᵥ u x)

/-- As `realize`, for the dot-product pairing. -/
def dotRealize (L : (E → I → ℝ) → ℝ) (s : Set E) : Sq (E → I → ℝ) :=
  @Classical.epsilon (Sq (E → I → ℝ)) _ (fun u => (∀ x ∈ s, Weak u x) ∧
    ∀ a, Test a s → dotPair u a = L a)

/-! ## Bounded families -/

/-- Locally smooth (eventually on some fixed neighborhood). -/
def HSm (u : Hy (E → F)) (x : E) : Prop :=
  ∃ s ∈ 𝓝 x, Ev (∀ y ∈ s, Sm u y)

/-- Locally smooth with bounded jets. -/
structure CB (b : Budget) (f : Hy (E → F)) (x : E) (r : Hy ℝ) : Prop where
  hsm : HSm f x
  localBound : ∃ s ∈ 𝓝 x, ∀ y : Hy E, Ev (y ∈ s) → ∀ k, jnorm k f y ≲[b] r

/-- Locally smooth family converging smoothly. -/
structure CNear (f : Hy (E → F)) (f₀ : E → F) (x : E) : Prop where
  hsm : HSm f x
  localTends : ∀ᶠ y in 𝓝 x, TendsCAt ∞ uf @f f₀ y

/-- Bounded tests with support in a fixed compact subset. -/
structure BTest (a : Hy (E → F)) (s : Set E) : Prop where
  support : ∃ K : Set E, IsCompact K ∧ K ⊆ s ∧ Ev (Test a K)
  bound : ∀ x : Hy E, ∀ k, jnorm k a x ≲ 1

def HReps (u : Hy (Sq (E → F))) (x : E) : Prop :=
  ∃ s ∈ 𝓝 x, Ev (∀ y ∈ s, Reps u y)

def HWeak (u : Hy (Sq (E → F))) (x : E) : Prop :=
  ∃ s ∈ 𝓝 x, Ev (∀ y ∈ s, Weak u y)

def HSame (x : E) (u v : Hy (Sq (E → F))) : Prop :=
  ∃ s ∈ 𝓝 x, Ev (∀ y ∈ s, u =ᵈ[y] v)

/-- Local distributional bound (in standard finite order, for *limit* pairings).
With base budget this amounts to asking for `HWeak` and an order-r bound upon pairing
with `BTest` tests. -/
structure DB (b : Budget) (u : Hy (Sq (E → F))) (x : E) (r : Hy ℝ) : Prop where
  hweak : HWeak u x
  localBound : ∃ s ∈ 𝓝 x, ∃ k, ∃ C : Hy ℝ, C ≲[b] r ∧
    Ev (TestBound (pair (G := ℝ) u) s k C)

/-- Negligible difference in a strong sense. For example, for a polynomial budget
this is preserved by multiplying by coefficients of polynomial growth. -/
def DNear (b : Budget) (x : E) (u v : Hy (Sq (E → F))) : Prop :=
  ∃ r : Hy ℝ, r ≺[b] 1 ∧ DB b (u - v) x r

scoped notation:50 u:51 " ≈ᵈ[" b ", " x "] " v:51 => DNear b x u v

/-! ## Wavefront -/

/-- Negative frequency. -/
def osc (t : ℝ) : ℂ := Complex.exp (-(t : ℂ) * Complex.I)

/-- Regular covector bound on a given neighborhood, for test functional. -/
def Decay (L : Hy ((E → F →L[ℝ] ℂ) → ℂ)) (s : Set E) (v : Set (E →L[ℝ] ℝ)) : Prop :=
  ∀ ⦃a : Hy (E → F →L[ℝ] ℂ)⦄, BTest a s → ∀ ⦃n : Hy ℝ⦄, Near atTop n →
    ∀ ⦃η : Hy (E →L[ℝ] ℝ)⦄, Ev (η ∈ v) → ∀ k : ℕ,
      ‖L (fun y => osc (n * η y) • a y)‖ * n ^ k ≲ 1

/-- Regular covector, using the limit pairing. Also requires local distributional
boundedness. This is real WF even if target is complex, in particular symmetric. -/
structure HClean (u : Hy (Sq (E → F))) (x : E) (ξ : E →L[ℝ] ℝ) : Prop where
  db : DB .base u x 1
  ne : ξ ≠ 0
  localDecay : ∃ s ∈ 𝓝 x, ∃ v ∈ 𝓝 ξ, Decay (pair u) s v

/-- Regular covector (single distribution). Real WF, symmetric. -/
def Clean (u : Sq (E → F)) (x : E) (ξ : E →L[ℝ] ℝ) : Prop :=
  HClean u x ξ

/-- Regular covector uniformly on representatives, or "clean reps". -/
structure RF (u : Sq (E → F)) (x : E) (ξ : E →L[ℝ] ℝ) : Prop where
  weak : Weak u x
  ne : ξ ≠ 0
  localDecay : ∃ s ∈ 𝓝 x, ∃ v ∈ 𝓝 ξ, ∀ n : Hy RIdx, Decay (eval (@u n)) s v

/-- Improve representative to be `RF` wherever clean. -/
def reg (u : Sq (E → F)) : Sq (E → F) :=
  @Classical.epsilon (Sq (E → F)) _ (fun v =>
    (∀ [RIdx], ContDiff ℝ ∞ v) ∧ (∀ x, Weak u x → v =ᵈ[x] u) ∧
     ∀ x ξ, Clean u x ξ → RF v x ξ)

attribute [irreducible] value reg realize dotRealize

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
