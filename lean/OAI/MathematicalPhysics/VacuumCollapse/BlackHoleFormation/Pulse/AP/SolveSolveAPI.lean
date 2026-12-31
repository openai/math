module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Box.SolveShape
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSystem
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StrongNear

/-!
# Symmetric hyperbolic Goursat on a box

A perturbation theorem from prepared data. The preparant (an extension
of the data) must solve to high order along the incoming faces.
The faces can be characteristic with nonconstant rank. We get solutions
with high-order convergence, jointly in passive parameters.
For positivity we need a common strict time and the incoming sign
conditions; no conditions specific to the other faces. Thus this is
existence, not a combined well-posedness theorem; see e.g.
`Law.Sound.unique_box` for uniqueness with accompanying outflow conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Function (uncurry)

namespace Law

variable {P E Y ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Nonnegative principal form on the inward conormals. -/
structure Incoming (S : Law P E) (B : Box) (p : Pt) (z : P × E) : Prop where
  front : p ∈ B.front → ∀ v, 0 ≤ S.H (S.A 0 z v) v
  bottom : p ∈ B.bottom → ∀ v, 0 ≤ S.H (S.graph (deriv B.bot p.v) z v) v

/-- Input through neighborhoods of the box.

`a` are parameter fields entering the law; `h` are preparants;
`g` are the desired residuals (often zero). Subscript 0 denotes
reference fields.

Qualitatively:
* High order convergence to the references on a neighborhood of
  K × box, where K is a compact set of passive parameters.
* Reference is exact on the quadrant there.
* Near each point there is eventual high-order matching of the prescribed
  residual on the two incoming quadrant faces.
* Global spin compatibility for perturbations; sign conditions
  for the preparants on the incoming faces, strict common time at
  the reference.

If `flag`, preserve smoothness (joint input smoothness, individual
output smoothness).
-/
structure Prepared (S : Law P E) (R : ℂ → E →L[ℝ] E)
    (B : Box) (K : Set Y) (n : ℕ) (flag : Prop) (l : Filter ι)
    (a₀ : Y → Pt → P) (h₀ g₀ : Y → Pt → E)
    (a : ι → Y → Pt → P) (h g : ι → Y → Pt → E) : Prop where
  conv_a : StrongNear (n + 1) l (fun i => uncurry (a i)) (uncurry a₀) (K ×ˢ B.set)
  conv_h : StrongNear (n + 1) l (fun i => uncurry (h i)) (uncurry h₀) (K ×ˢ B.set)
  conv_g : StrongNear n l (fun i => uncurry (g i)) (uncurry g₀) (K ×ˢ B.set)
  timely : ∃ d, ∀ x ∈ K ×ˢ B.set, S.Timely d (uncurry a₀ x, uncurry h₀ x)
  exact₀ : ∀ x ∈ K ×ˢ B.set, ∀ᶠ y in 𝓝 x, y.2 ∈ B.quadrant →
    S.resid (a₀ y.1) (h₀ y.1) y.2 = g₀ y.1 y.2
  spin : ∀ᶠ y in l ×ˢ 𝓝ˢ K,
    S.Descends R (a y.1 y.2) ∧ Covaries R (h y.1 y.2) ∧ Covaries R (g y.1 y.2)
  incoming : ∀ x ∈ K ×ˢ B.set, ∀ᶠ z in l ×ˢ 𝓝 x,
    S.Incoming B z.2.2 (uncurry (a z.1) z.2, uncurry (h z.1) z.2)
  prepared : ∀ x ∈ K ×ˢ B.set, ∀ᶠ z in l ×ˢ 𝓝 x,
    z.2.2 ∈ B.front ∪ B.bottom → ∀ j, j ≤ n ∨ flag →
    iteratedFDeriv ℝ j
      (fun y : Y × Pt => S.resid (a z.1 y.1) (h z.1 y.1) y.2 - g z.1 y.1 y.2) z.2 = 0
  smooth : flag → ∀ x ∈ K ×ˢ B.set, ∀ᶠ z in l ×ˢ 𝓝 x,
    ContDiffAt ℝ ∞ (uncurry (a z.1)) z.2 ∧
    ContDiffAt ℝ ∞ (uncurry (h z.1)) z.2 ∧
    ContDiffAt ℝ ∞ (uncurry (g z.1)) z.2

end Law

class SolveAPI : Prop where
  /-- Perturbed solutions as exact extensions: solving on the quadrant
  side and retaining the preparant on the other side (including the faces),
  through a uniform collar. Convergence with derivative loss on a
  neighborhood of K × box. -/
  goursat {P E Y ι : Type}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      {S : Law P E} {R : ℂ → E →L[ℝ] E}
      {B : Box} {K : Set Y} {k : ℕ} {flag : Prop} {l : Filter ι}
      {a₀ : Y → Pt → P} {h₀ g₀ : Y → Pt → E}
      {a : ι → Y → Pt → P} {h g : ι → Y → Pt → E} :
    S.Sound → SpinAction R → B.Tidy → IsCompact K →
    S.Prepared R B K (k + 40) flag l a₀ h₀ g₀ a h g →
    ∃ u : ι → Y → Pt → E,
      StrongNear k l (fun i => uncurry (u i)) (uncurry h₀) (K ×ˢ B.set) ∧
      ∃ δ > 0, ∀ᶠ y in l ×ˢ 𝓝ˢ K,
        Covaries R (u y.1 y.2) ∧ ∀ p ∈ (B.fatten δ).set,
          ContDiffAt ℝ k (u y.1 y.2) p ∧
          (flag → ContDiffAt ℝ ∞ (u y.1 y.2) p) ∧
          (a y.1 y.2 p, u y.1 y.2 p) ∈ S.dom ∧
          (p ∈ B.quadrant → S.resid (a y.1 y.2) (u y.1 y.2) p = g y.1 y.2 p) ∧
          (p ∈ B.behind → u y.1 y.2 p = h y.1 y.2 p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
