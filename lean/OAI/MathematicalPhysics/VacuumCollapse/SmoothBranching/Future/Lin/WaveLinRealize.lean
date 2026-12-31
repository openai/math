module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.WaveLin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceLambda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Realization contract for reduced Einstein linearization

The geometric optics construction takes as input four compatible linear differential operators.
Here we specify how they realize the first variation of the reduced-and-gauge residual. To
plug directly into nonlinear stability, this is expressed as convergence of difference
quotients, also allowing varying base metrics as needed in the transversality argument.

Related to manuscript An2–An3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Lin

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Filter Set Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

sb_fix_matrix

open PDE

def residual (Λ : ℝ) (σ : V 4 → Ein.Settings) (g : V 4 → Mat 4 4) (x : V 4) :=
  (Ein.FΛ Λ σ g x, Ein.C σ g x)

def Pack.Secant (P : Pack) (I : Set ℝ) (K : Set (V 4)) (Λ : ℝ)
    (σ : V 4 → Ein.Settings) (g : V 4 → Mat 4 4) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {t : ι → ℝ} {ĝ} {h : V 4 → Mat 4 4},
    TendsCOn ∞ l ĝ g (slab I) → Tendsto t l (𝓝 0) → (∀ᶠ i in l, t i ≠ 0) →
    S I K h → (∀ x ∈ slab I, (h x).IsSymm) →
    TendsCOn ∞ l
      (fun i => (t i)⁻¹ • (residual Λ σ (ĝ i + t i • h) - residual Λ σ (ĝ i)))
      (fun x => (P.L.wave g⁻¹ h x, P.G.act h x)) (slab I)

class Realize : Prop where
  realize {I K Λ σ} {g : V 4 → Mat 4 4}
    (hI : IsOpen I)
    (hσ : S I univ σ)
    (hg : S I univ g)
    (hs : ∀ x ∈ slab I, (g x).IsSymm)
    (hd : ∀ x ∈ slab I, (g x).det ≠ 0)
    (hvan : ∀ x ∈ slab I, x ∈ K → ∀ᶠ y in 𝓝 x, Ein.FΛ Λ σ g y = 0 ∧ Ein.C σ g y = 0) :
    ∃ P : Pack, P.Good I K g ∧ P.Secant I K Λ σ g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Lin
