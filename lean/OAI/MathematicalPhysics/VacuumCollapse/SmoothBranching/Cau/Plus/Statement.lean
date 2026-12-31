module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Recognition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyFarStrong

/-!
# Further causal results

Alongside `Causal.Conclusion`: the additional recognition, end and
obstruction statements of §3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus

set_option autoImplicit false
@[expose] public section

open Set Filter
open scoped ContDiff Topology
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {N X : Mfd 4}

/-! ## Crossings -/

/-- All launches sufficiently distant in **position** cross the full horizon. -/
def Distant (g : Lor N) (M : Set N) (σ : V 3 → N) (P : Set N) : Prop :=
  ∃ R, ∀ l : Initial, R < ‖l.1‖ → l ∈ g.crossings P M (P ∩ frontier M) σ

/-! ## Curvature in every exit diamond -/

/-- A test for large positive curvature readings. Use any continuous
positively homogeneous test, positive somewhere, on the complex pair
`(K,P)` (Kretschmann, Pontryagin). In particular:

* `K`, `-K`, `|K|`.
* Any nonzero real-linear functional.
* Magnitude weighted by a continuous nonzero bump on any given open arc of
  the unit circle. -/
structure Test (f : ℂ → ℝ) : Prop where
  continuous : Continuous f
  smul (r : ℝ) (z : ℂ) : 0 < r → f (r • z) = r * f z
  pos : ∃ z, 0 < f z

/-- Large positive tail, infinite integral (of positive part), and divergence
of every `L^{2,q}` integral for its square root (`q` finite). -/
structure Divergence (μ : Measure (V 4)) (k : V 4 → ℝ) : Prop where
  lower : ∃ c > (0 : ℝ≥0∞), ∀ᶠ t : ℝ in atTop,
    c ≤ ENNReal.ofReal t * μ {u | t < k u}
  integral : (∫⁻ u, ENNReal.ofReal (k u) ∂μ) = ⊤
  lorentz (q : ℝ) (hq : 0 < q) :
    (∫⁻ t : ℝ in Ioi 0,
      (ENNReal.ofReal (t ^ 2) * μ {u | t ^ 2 < k u}) ^ (q / 2) / ENNReal.ofReal t) = ⊤

def volumeIn (g : Lor N) (e : OpenPartialHomeomorph N (V 4)) (S : Set N) : Measure (V 4) :=
  (volume.withDensity (fun u => ENNReal.ofReal (√|((g.inChart e).mat u).det|))).restrict (e '' S)

def diamond (G : Lor X) (i : N → X) (M : Set N) (x : N) (z : X) : Set N :=
  {p ∈ M | G.Chron univ (i x) (i p) ∧ G.Chron univ (i p) z}

/-- In every continuous extension take

* any new `z` chronologically reachable from the image;
* `x` in the causal past in `M` of either emitter, including on it.

The chronological diamond from `x` to `z` has large curvature in its interior
part, `diamond`. We require divergence **already** in the part further restricted
to a single connected chart piece of `M`. Thus all integrals are simply in
coordinates (including volume density); also, orientation for the curvature pair
is specified just on the chart. Reversing orientation only conjugates the pair,
already covered by testing with all `f` as above. -/
def Diamonds (g : Lor N) (M : Set N) (a : Bool → ℝ) (γ : Bool → ℝ → Tangent N) : Prop :=
  ∃ e, IsChart N 3 e ∧
  ∃ S, IsConnected S ∧ IsClosed S ∧ S ⊆ e.source ∩ M ∧
  ∀ {X : Mfd 4} {G : Lor X} {i : N → X}, Extension g M G i →
  ∀ z ∈ G.chronFuture univ (i '' M) \ i '' M,
  ∀ b, ∀ t ∈ Ioo (a b) 0, ∀ x, g.Causal M x (γ b t).base →
    G.Chron univ (i x) z ∧ ¬ IsCompact (closure (i '' diamond G i M x z)) ∧
    ∀ f, Test f →
      Divergence (volumeIn g e (S ∩ diamond G i M x z)) (f ∘ g.curvaturePair e ∘ e.symm)

/-! ## Further details of the Last Generator Theorem -/

/-- Divergence tends to zero (In1.1), on the extended sky. Write in
charts with Hessian of the defining function. We also record the
existence of adapted hemi-charts at the full atlas regularity. -/
def WaveZero (h : Lor N) (P D : Set N) (Ω : N → ℝ) : Prop :=
  ∀ x ∈ D \ P, ∃ e, IsChart N 3 e ∧ x ∈ e.source ∧
    (∀ᶠ z in 𝓝 x, (z ∈ D ↔ 0 ≤ e z 0) ∧ (z ∈ P ↔ 0 < e z 0)) ∧
    let K := (h.inChart e).mat
    Tendsto (fun z => ((K (e z))⁻¹ * Coord.hessian K (Ω ∘ e.symm) (e z)).trace)
      (𝓝[P] x) (𝓝 0)

/-- Even the full Hessian tends to zero. Used with the stronger regularity,
where this also specifies the boundary value by continuity. -/
def HessZero (h : Lor N) (P D : Set N) (Ω : N → ℝ) : Prop :=
  ∀ x ∈ D \ P, ∃ e, IsChart N 3 e ∧ x ∈ e.source ∧
    Tendsto (fun z => Coord.hessian (h.inChart e).mat (Ω ∘ e.symm) (e z))
      (𝓝[P] x) (𝓝 0)

/-- Remaining exhaustion conclusions for continuous extensions (Gb6).
The future exit assertion combines access with recognition (all points
along any timelike approach are interior). No extension restores global
hyperbolicity (for an actual extension the image is not closed since
the target is connected and the image a proper nonempty open). Only
observers crossing in P can have endpoints. -/
def Exhaustion (g : Lor N) (M : Set N) (σ : V 3 → N) (P : Set N) : Prop :=
  ∀ {X : Mfd 4} {G : Lor X} {i : N → X}, Extension g M G i →
    closure (i '' M) ⊆ G.chronFuture univ (i '' M) ∧
    (G.GH univ → IsClosed (i '' M)) ∧
    ∀ l x, Tendsto (i ∘ g.pos M (g.launch σ l)) (upperEnd (g.life M (g.launch σ l))) (𝓝 x) →
      l ∈ g.crossings P M (P ∩ frontier M) σ

/-! ## Package -/

/-- Additional conclusions (A and C). -/
structure Further (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P : Set N) (h : Lor N) (B : Set N) (F : Sky N) : Prop where
  distant : Distant g M σ P
  recognized : Recognized g M P
  canonical : Canonical g h M B F
  affine : AffineTest g M B F
  /-- No timelike future completeness, without normalizing speed or launching
  on the Cauchy surface. Thus the only complete causal geodesics are null,
  going to the finished sky by `Exhausts` (converse for geodesics ending there:
  `EndCoverage.edge`). -/
  finite : ∀ p, p.base ∈ M → g.IsCausal p → g.normSq p ≠ 0 → BddAbove (g.life M p)
  /-- Use at D of `CausalFacts.sky` (D already determined by P and F). -/
  vanishes : ∀ D, F.Frame g h P D →
    WaveZero h P D F.Ω ∧ (Sky.Strong h P D → HessZero h P D F.Ω)

/-- Additional conclusions, Theorem A. -/
structure FurtherA (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P : Set N) (h : Lor N) (B : Set N) (F : Sky N) (a : Bool → ℝ)
    (γ : Bool → ℝ → Tangent N) : Prop extends Further g M σ P h B F where
  diamonds : Diamonds g M a γ
  exhaustion : Exhaustion g M σ P
  /-- Includes absolute-value growth. -/
  peak : ∀ i, ∀ B : ℝ, ∃ᶠ s in 𝓝[<] 0, B < s ^ 2 * g.kretsch (γ i s).base

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus
