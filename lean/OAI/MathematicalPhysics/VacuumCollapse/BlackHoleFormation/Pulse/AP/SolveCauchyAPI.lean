module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Box.SolveShape
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSystem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymLocal

/-! # Smooth Cauchy problem for AP systems -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Function SmoothBranching.PDE

public class CauchyAPI : Prop where
  /-- Perturbations of a solution near the shell, with time function
  `w-d*v`. Here `h` serves as an extension of the Cauchy data; its
  limit must be an exact solution. We get smooth solutions through a
  slightly larger shell. The domain needs no outflow property (this
  is existence, not uniqueness). -/
  cauchy {P E ι : Type}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {S : Law P E} {R : ℂ → E →L[ℝ] E} {B : Box} {d : ℝ} {l : Filter ι}
      {a₀ : Pt → P} {h₀ : Pt → E} {a : ι → Pt → P} {h : ι → Pt → E} :
    S.Sound → SpinAction R → B.Tidy →
    (∀ p ∈ B.set, StrongAt True 31 l a a₀ p) →
    (∀ p ∈ B.set, StrongAt True 32 l h h₀ p) →
    (∀ p ∈ B.set, S.Timely d (a₀ p, h₀ p)) →
    (∀ p ∈ B.set, ∀ᶠ q in 𝓝 p, S.resid a₀ h₀ q = 0) →
    (∀ᶠ i in l, S.Descends R (a i) ∧ Covaries R (h i)) →
    ∀ t : ℝ, ∃ u : ι → Pt → E,
      (∀ p ∈ B.set, Tendsto (uncurry u) (l ×ˢ 𝓝 p) (𝓝 (h₀ p))) ∧
      ∃ δ > 0, ∀ᶠ i in l, Covaries R (u i) ∧ ∀ p ∈ (B.fatten δ).set,
        ContDiffAt ℝ ∞ (a i) p ∧ ContDiffAt ℝ ∞ (u i) p ∧
        (a i p, u i p) ∈ S.dom ∧ S.resid (a i) (u i) p = 0 ∧
        (p.w - d * p.v = t → u i p = h i p)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
