module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepProblem
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.SolveSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StrongNear

/-!
# AP Goursat theorem

See `Problem` for admissibility. Given a reference solution, perturb
its incoming data and solve on the entire box, with strong convergence.
The convergence is joint in any auxiliary parameters indexing a compact
family of problems. We require small margins: solvability, admissibility
and strong convergence are all through some neighborhood of the box
(equations only in the quadrant); width of margin need not be specified.
The order of differentiability used up is controlled solely in terms of
the requested output order.

Domains must be bounded by a spacelike graph to the future; the other
future boundary is a constant-v face and does not require strict outflow.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Problem

/-- Weak top outflow (also for uniqueness). -/
def Out (P : Problem) (B : Box) (s : Pt → State) : Prop :=
  ∀ p ∈ B.set, p.w = B.top p.v → deriv B.top p.v ≤ (s p).speed p.w (P.l p)

/-- Spacelike boundaries for solvability. -/
structure Fenced (P : Problem) (B : Box) (s : Pt → State) : Prop where
  top : ∀ p ∈ B.set, p.w = B.top p.v → deriv B.top p.v < (s p).speed p.w (P.l p)
  bot : B.bot ≠ 0 → ∀ p ∈ B.set, p.w = B.bot p.v →
    deriv B.bot p.v < (s p).speed p.w (P.l p)

variable {Y ι : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Converges (n : ℕ) (z : Filter ι) (K : Set Y) (B : Box)
    (P : ι → Y → Problem) (R : Y → Problem) : Prop where
  e : StrongNear n z (fun i y => (P i y).e) (fun y => (R y).e) K
  l : StrongNear n z (fun i y => (P i y.1).l y.2)
    (fun y => (R y.1).l y.2) (K ×ˢ B.set)
  left : StrongNear n z (fun i y => (P i y.1).left y.2)
    (fun y => (R y.1).left y.2) (K ×ˢ B.axis)
  bot : StrongNear n z (fun i y => (P i y.1).bot y.2)
    (fun y => (R y.1).bot y.2) (K ×ˢ B.base)

/-- The reference solution and regularity with margin. -/
structure Reference (n : ℕ) (K : Set Y) (B : Box) (R : Y → Problem)
    (s : Y → Pt → State) : Prop where
  cd : ∀ x ∈ K ×ˢ B.set, ContDiffAt ℝ n (Function.uncurry s) x
  fence : ∀ y ∈ K, (R y).Fenced B (s y)
  margin : ∃ δ > 0, ∀ᶠ y in 𝓝ˢ K,
    (R y).Works n (B.grow δ) δ ∧
    (R y).Solves n (B.grow δ) (s y) ∧
    (B.bot ≠ 0 → (R y).bot = s y)

abbrev CanSolve (k n : ℕ) : Prop :=
  ∀ {Y ι : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K : Set Y} (_ : IsCompact K) {B : Box} (_ : B.Good)
    {z : Filter ι} {P : ι → Y → Problem} {R : Y → Problem} {s : Y → Pt → State}
    (_ : Reference n K B R s)
    (_ : Converges n z K B P R)
    (_ : ∃ δ > 0, ∀ᶠ y in z ×ˢ 𝓝ˢ K, (P y.1 y.2).Works n (B.grow δ) δ),
  ∃ u : ι → Y → Pt → State,
    StrongNear k z (fun i => Function.uncurry (u i)) (Function.uncurry s) (K ×ˢ B.set) ∧
    ∃ δ > 0, ∀ᶠ y in z ×ˢ 𝓝ˢ K, (P y.1 y.2).Solves k (B.grow δ) (u y.1 y.2)

/-! ## Thin existence and smooth persistence -/

/-- For thin existence, only regularity of the data near the bottom is needed. -/
structure ThinRegular {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (K : Set Y) (B : Box) (P : Y → Problem) : Prop where
  e : ∀ y ∈ K, ContDiffAt ℝ n (fun x => (P x).e) y
  l : ∀ y ∈ K ×ˢ B.set, ContDiffAt ℝ n (fun x => (P x.1).l x.2) y
  left : ∀ y ∈ K ×ˢ B.axis, ContDiffAt ℝ n (fun x => (P x.1).left x.2) y
  bot : ∀ y ∈ K ×ˢ B.base, ContDiffAt ℝ n (fun x => (P x.1).bot x.2) y

/-- Thin existence without reference solution. The input box B has zero
width and bottom at scri. One can bound the output width above as desired. -/
abbrev CanThin (k n : ℕ) : Prop :=
  ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K : Set Y} (_ : IsCompact K)
    {B : Box} (_ : B.lo < B.hi) (_ : B.bot = 0) (_ : B.top = 0)
    {P : Y → Problem} (_ : ThinRegular n K B P)
    (_ : ∃ δ > 0, ∀ᶠ y in 𝓝ˢ K, (P y).Works n (B.grow δ) δ)
    {ε : ℝ} (_ : 0 < ε),
  ∃ (f : ℝ → ℝ) (s : Y → Pt → State),
    let T := { B with top := f }
    T.Good ∧
    (∀ v ∈ Icc B.lo B.hi, f v < ε) ∧
    (∀ y ∈ K ×ˢ T.set, ContDiffAt ℝ k (Function.uncurry s) y) ∧
    (∀ y ∈ K, (P y).Fenced T (s y)) ∧
    ∃ δ > 0, ∀ᶠ y in 𝓝ˢ K, (P y).Solves k (T.grow δ) (s y)

structure Smooth (P : Problem) (B : Box) : Prop where
  l : ∀ p ∈ B.set, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ P.l q
  left : ∀ p ∈ B.axis, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ P.left q
  bot : ∀ p ∈ B.base, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ P.bot q

/-- Smooth persistence for the two-null-faces problem.
A new extension off the quadrant may be necessary. -/
abbrev CanSmooth (n : ℕ) : Prop :=
  ∀ {B : Box} (_ : B.Good) (_ : B.bot = 0) {P : Problem} (_ : P.Smooth B)
    {s : Pt → State} (_ : P.Fenced B s)
    (_ : ∃ δ > 0, P.Works ∞ (B.grow δ) δ ∧ P.Solves n (B.grow δ) s),
  ∃ t : Pt → State,
    (∀ p ∈ B.set, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ t q) ∧
    ∃ δ > 0, P.Solves ∞ (B.grow δ) t ∧ EqOn t s (B.grow δ).set

end Problem

class GoursatAPI : Prop where
  exists_order : ∀ k, ∃ n, k + 2 ≤ n ∧ Problem.CanSolve k n
  unique {B : Box} {P : Problem} {s t : Pt → State} :
    B.Good →
    (∀ p ∈ B.set, ContDiffAt ℝ 2 P.l p) →
    P.Out B s → P.Solves 2 B s → P.Solves 2 B t →
    EqOn s t B.set
  thin : ∀ k, ∃ n, k + 2 ≤ n ∧ Problem.CanThin k n
  smooth : ∃ n, 2 ≤ n ∧ Problem.CanSmooth n

namespace GoursatAPI

variable [GoursatAPI]

/-- Sufficient order for finite regularity AP evolution. -/
def need (k : ℕ) : ℕ := (exists_order k).choose

lemma le_need (k : ℕ) : k + 2 ≤ need k := (exists_order k).choose_spec.1

theorem solve {k : ℕ} : Problem.CanSolve k (need k) := (exists_order k).choose_spec.2

end GoursatAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
