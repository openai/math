module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Stability interface for local experiments

This interface isolates what the transversality argument needs from the solution
operator on the common chart. The `Controls` are smooth Cauchy inputs on the slice
(before directed correction), and `Tracking` describes the output metric along with a
stability statement to first order against approximate solutions. Compare An2–An3;
for simultaneous marker distinction we can work with this condition in place of
full differentiable dependence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

set_option autoImplicit false

@[expose] public section

open Filter Set
open scoped ContDiff Topology

/-- A neighborhood of zero in a closed linear space of smooth fields. -/
structure Controls (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Allowed : (V 3 → E) → Prop
  Small : (V 3 → E) → Prop
  small_zero : Small 0
  allowed {x} : Small x → Allowed x
  smooth {x} : Allowed x → ContDiff ℝ ∞ x
  add_allowed {x y} : Allowed x → Allowed y → Allowed (x + y)
  smul_allowed {x} (t : ℝ) : Allowed x → Allowed (t • x)
  closed {ι : Type} {l : Filter ι} [l.NeBot] {u : ι → V 3 → E} {x} :
    (∀ᶠ i in l, Allowed (u i)) → TendsCOn ∞ l u x univ → Allowed x
  eventually_small {ι : Type} {l : Filter ι} {u : ι → V 3 → E} :
    (∀ᶠ i in l, Allowed (u i)) → TendsCOn ∞ l u 0 univ →
    ∀ᶠ i in l, Small (u i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/--
Output and stability. `g` is the solution field, `R` computes equation residuals, `D` reads
initial data, and `dD` linearizes the latter on perturbations in a common test region `K`.

The last field compares a solution at control `v` to an approximate solution `f`, perturbed
from a solution at control `u`. Everything may vary along a filter. If the change in residual is
`o(t)` and the change in data is `v - u + o(t)`, all smoothly on compacta, then the error `g v - f`
is itself `o(t)`. It suffices to have this when `f` changes `g u` by a multiple of a test perturbation.
-/
structure Controls.Tracking (C : Controls E) (Ω : Set (V 4)) (G B : Type)
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup B] [NormedSpace ℝ B] where
  g : (V 3 → E) → V 4 → G
  R : (V 4 → G) → V 4 → B
  D : (V 4 → G) → V 3 → E
  dD : (V 4 → G) → (V 4 → G) → V 3 → E
  Test : Set (V 4) → (V 4 → G) → Prop
  continuous_g {ι : Type} {l : Filter ι} {u : ι → V 3 → E} {x} :
    C.Small x → (∀ᶠ i in l, C.Small (u i)) → TendsCOn ∞ l u x univ →
    TendsCOn ∞ l (fun i => g (u i)) (g x) Ω
  dD_allowed {x K h} : C.Small x → Test K h → C.Allowed (dD (g x) h)
  dD_slope {ι : Type} {l : Filter ι} {u : ι → V 3 → E} {x} {t : ι → ℝ} {K h} :
    C.Small x → (∀ᶠ i in l, C.Small (u i)) → TendsCOn ∞ l u x univ →
    Tendsto t l (𝓝 0) → (∀ᶠ i in l, t i ≠ 0) → Test K h →
    TendsCOn ∞ l (fun i => (t i)⁻¹ • (D (g (u i) + t i • h) - D (g (u i))))
      (dD (g x) h) univ
  track {ι : Type} {l : Filter ι} {u v : ι → V 3 → E} {x} {t : ι → ℝ}
      {K} {f : ι → V 4 → G} :
    C.Small x → (∀ᶠ i in l, C.Small (u i)) → TendsCOn ∞ l u x univ →
    (∀ᶠ i in l, C.Small (v i)) → TendsCOn ∞ l v x univ →
    Tendsto t l (𝓝 0) → (∀ᶠ i in l, t i ≠ 0) →
    (∀ᶠ i in l, ∃ h, Test K h ∧ f i = g (u i) + t i • h) →
    TendsCOn ∞ l f (g x) Ω →
    TendsCOn ∞ l (fun i => (t i)⁻¹ • (R (f i) - R (g (u i)))) 0 Ω →
    TendsCOn ∞ l (fun i => (t i)⁻¹ • (D (f i) - D (g (u i)) - (v i - u i))) 0 univ →
    TendsCOn ∞ l (fun i => (t i)⁻¹ • (g (v i) - f i)) 0 Ω

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
