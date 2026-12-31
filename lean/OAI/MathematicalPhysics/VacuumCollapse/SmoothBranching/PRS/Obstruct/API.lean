module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Obstruct.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManKillingDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Point obstruction: quantitative exclusion and archive criterion

For use in the rectangle construction.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Obstruct

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

abbrev Symbol := V 4 →L[ℝ] V 4 →L[ℝ] V 4

/-- Radius used for the local test, small compared with the
inverse bound on Christoffel symbols. -/
def radius (k : ℕ) : ℝ := 1 / (10 ^ 4 * (k + 1 : ℝ))

/-- Quantitative chart about a regular point. Besides a bound on
the connection symbols and their first derivatives, we ask for
a width bound: projection by `q` is coercive at the null cone. -/
structure Test (k : ℕ) (h : V 4 → Mat 4 4) (C : V 4 → Symbol) (q : V 4 →L[ℝ] ℝ) : Prop where
  metric (y : V 4) : ‖y‖ < 2 * radius k → Coord.IsMetricAt 2 h y
  symbol (y : V 4) : ‖y‖ < 2 * radius k → ∀ u v, C y u v = Coord.christApply h y u v
  small (y : V 4) : ‖y‖ < 2 * radius k → ‖C y‖ ≤ k
  diff (y : V 4) : ‖y‖ < 2 * radius k → DifferentiableAt ℝ C y
  lip (y z : V 4) : ‖y‖ < 2 * radius k → ‖z‖ < 2 * radius k →
    ‖C y - C z‖ ≤ k * ‖y - z‖
  bound_q : ‖q‖ ≤ k
  width (y : V 4) : ‖y‖ < 2 * radius k →
    ∀ v : V 4, ‖v‖ ^ 2 ≤ k * (q v ^ 2 + |bil (h y) v v|)

/-- Not pullback from any of these charts through level `n`. -/
def Blind (n : ℕ) (g : V 4 → Mat 4 4) (U : Set (V 4)) : Prop :=
  ∀ k ≤ n, ¬ ∃ h C q, ∃ F : V 4 → V 4, Test k h C q ∧
    ∀ y ∈ U, ‖F y‖ ≤ radius k ∧ ContDiffAt ℝ 2 F y ∧ g y = Coord.pullback F h y

lemma Blind.mono {m n : ℕ} {U V : Set (SmoothBranching.V 4)} {g} (hle : m ≤ n) (hsub : U ⊆ V)
    (h : Blind n g U) : Blind m g V := by
  rintro k hk ⟨h', C, q, F, ht, hf⟩
  exact h k (hk.trans hle) ⟨h', C, q, F, ht, fun y hy => hf y (hsub hy)⟩

class API : Prop where
  /-- Criterion for archiving a quantitative exclusion. -/
  archive {ι : Type} {l : Filter ι} (n : ℕ)
    {x : V 4} {r : ℝ} (hr : 0 < r) {g : V 4 → Mat 4 4}
    (good : ∀ y ∈ Metric.ball x r, ContDiffAt ℝ 2 g y ∧ Lorentz (g y))
    (nok : Coord.NoKilling g (Metric.ball x r))
    {c : ι → ℝ} (hc : Tendsto c l (𝓝[≠] 0)) {G : ι → V 4 → Mat 4 4}
    (h : ∀ y ∈ Metric.ball x r, TendsCAt 1 l (fun i z => G i (c i • z)) g y) :
    ∀ᶠ i in l, Blind n (G i) ((fun y => c i • y) '' Metric.ball x r)
  no_removable {g : V 4 → Mat 4 4}
    (blind : ∀ n : ℕ, ∀ U ∈ 𝓝[≠] (0 : V 4), Blind n g U) : ¬ Removable g

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Obstruct
