module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

open Filter Set
open scoped Topology Asymptotics

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

namespace Watson

/-- Sectorial holomorphy with exponentially accurate disk approximants.
The sector includes the origin (where holomorphy is not required). -/
def Approx (m : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ℂ → E) (f : ℝ → ℂ → E) : Prop :=
  2 ≤ m ∧ ∃ α : ℝ, Real.pi / (2 * m) < α ∧ α < Real.pi ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), |z.arg| < α → AnalyticAt ℂ p z) ∧
    ∃ c > 0, ∃ b > 0, ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z : ℂ, ‖z‖ ≤ c * r →
      AnalyticAt ℂ (f r) z ∧ ‖f r z‖ ≤ C ∧
      (|z.arg| < α → ‖p z - f r z‖ ≤ Real.exp (-b / r^m))

/-- A path of index `m` (in terms of disk estimates as in Lemma Wqa). -/
def Path (m : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℂ → E) : Prop :=
  ∃ f, Approx m p f

end Watson

/-- Right germ at `(0,x)`, with the boundary included. -/
abbrev qaNhds {E : Type} [TopologicalSpace E] (x : E) : Filter (ℝ × E) :=
  𝓝[{p | 0 ≤ p.1}] ((0 : ℝ), x)

/-- Sectorial quasianalyticity in the first variable, locally at the boundary.
The positive integer `m ≥ 2` is the index (`3` to start with; becomes `m*k`
upon ramification of order `k`). Like `AnalyticAt` depends only on the germ,
here the right germ including the boundary. -/
def QA (m : ℕ) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × E → F) (x : E) : Prop :=
  ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B) (_ : CompleteSpace B)
    (p : ℂ → B) (g : B × E → F),
    Watson.Path m p ∧ AnalyticAt ℝ g (p 0, x) ∧
    f =ᶠ[qaNhds x] fun t => g (p t.1, t.2)

/-- Calculus and uniqueness for the quasianalytic class. -/
class QALaws : Prop where
  index {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} {x : E} : QA m f x → 2 ≤ m
  congr {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × E → F} {x : E} :
    QA m f x → f =ᶠ[qaNhds x] g → QA m g x
  eventually {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ × E → F} {x : E} : QA m f x → ∀ᶠ y in 𝓝 x, QA m f y
  continuousWithinAt {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} {x : E} :
    QA m f x → ContinuousWithinAt f {p | 0 ≤ p.1} (0, x)
  analyticAt {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} {x : E} :
    QA m f x → AnalyticAt ℝ (fun y => f (0, y)) x
  analytic_pos {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ × E → F} {x : E} :
    QA m f x → ∀ᶠ p in 𝓝 ((0 : ℝ), x), 0 < p.1 → AnalyticAt ℝ f p
  of_analyticAt {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} {x : E} :
    2 ≤ m → AnalyticAt ℝ f (0, x) → QA m f x
  prodMk {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × E → F} {g : ℝ × E → G} {x : E} :
    QA m f x → QA m g x → QA m (fun t => (f t, g t)) x
  comp {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × E → F} {g : ℝ × F → G} {x : E} :
    QA m g (f (0, x)) → QA m f x → QA m (fun t => g (t.1, f t)) x
  analytic_comp {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × E → F} {g : F → G} {x : E} :
    QA m f x → AnalyticAt ℝ g (f (0, x)) → QA m (fun t => g (f t)) x
  fderiv {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ × E → F} {x : E} :
    QA m f x → QA m (fun t => fderiv ℝ (fun y => f (t.1, y)) t.2) x
  divide {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ × E → F} {x : E} :
    QA m f x → ∃ g : ℝ × E → F, QA m g x ∧
      ∀ᶠ t in qaNhds x, f t - f (0, t.2) = t.1 • g t
  ramify {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} {a : ℝ × E → ℝ} {x : E} {l : ℕ} :
    QA m f x → 0 < l → QA (m*l) a x → 0 < a (0, x) →
    QA (m*l) (fun t => f (t.1 ^ l * a t, t.2)) x
  implicit {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    {f : ℝ × (E × F) → G} {g : ℝ × E → F} {x : E} :
    QA m f (x, g (0, x)) →
    Function.Bijective (_root_.fderiv ℝ (fun y => f (0, x, y)) (g (0, x))) →
    ContinuousWithinAt g {p | 0 ≤ p.1} (0, x) →
    (∀ᶠ t in qaNhds x, f (t.1, t.2, g t) = 0) → QA m g x
  unique_line {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ × E → F} {x : E} :
    QA m f x → (∀ n : ℕ, (fun t => f (t, x)) =O[𝓝[>] (0 : ℝ)] fun t => t^n) →
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), f (t, x) = 0
  unique {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ × E → F} {x : E} :
    QA m f x →
    (∀ᶠ y in 𝓝 x, ∀ n : ℕ, (fun t => f (t, y)) =O[𝓝[>] (0 : ℝ)] fun t => t^n) →
    f =ᶠ[qaNhds x] 0

namespace QA
export QALaws (index congr eventually continuousWithinAt analyticAt analytic_pos
  of_analyticAt prodMk comp analytic_comp fderiv divide ramify implicit unique_line unique)
end QA

end OAI.MathematicalPhysics.NewtonianGravity.Two
