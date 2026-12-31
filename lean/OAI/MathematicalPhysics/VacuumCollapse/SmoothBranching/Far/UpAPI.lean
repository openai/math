module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Profile

/-!
# Through the tail relative to a linear solution

CLK W5. Given an actual solution in the far strip, and decay beyond
a linear profile on a gate, recover the decay with conormal gains to
the very end of the strip.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open scoped ContDiff Topology

namespace Profile

variable {ι : Type} [Fintype ι] (P : Profile ι)

/-- Residual with point value and derivatives supplied separately. -/
def residual (Y : ℝ) (x : ι → ℝ) (dx : Fin 4 → ι → ℝ) : ι → ℝ :=
  fun i =>
    (-2 * Y) * dx 0 i +
      (if P.incoming i then
        2 * (dx 1 i + ∑ a, x (P.bIx a) * dx a.succ.succ i)
       else 0) -
      (η Y ^ 8 * (∑ a, ∑ j, P.A a x i j * dx a.succ.succ j)
        + P.src (η Y) x i)

/-- Linear equation at a solution. -/
def Lin (U L : V 4 → ι → ℝ) (z : V 4) : Prop :=
  HasDerivAt
    (fun s : ℝ => P.residual (z 0) (U z + s • L z)
      (fun i => pd i U z + s • pd i L z)) 0 0

/-- Gate-to-wedge precision theorem at coefficient bound C. -/
def Reach (C G : ℝ) : Prop :=
  ∀ {m : ℕ}, 12 ≤ m → ∀ {G' T : ℝ}, G < G' → ∀ X U L : V 4 → ι → ℝ,
    (∀ z : V 4, 0 < z 0 → z 0 < G' → z 1 < T → ‖sp (sp z)‖ < 8 →
      ContDiffAt ℝ (↑(m+12 : ℕ)) U z ∧ ContDiffAt ℝ (↑(m+12 : ℕ)) L z ∧
      P.At U z ∧ P.Lin U L z ∧
      ∀ i, cnorm (m+12) (fun y => U y i) z ≤ C * η (z 0) ^ P.r i ∧
        cnorm (m+12) (fun y => L y i) z ≤ Real.exp (7 * z 1 / 8) * η (z 0) ^ P.tier i) →
    (∀ z : V 4, 0 < z 0 → z 0 ≤ G → z 1 < T → ‖sp (sp z)‖ < 8 →
      ContDiffAt ℝ 1 X z ∧ ∀ᶠ y in 𝓝 z, P.At X y) →
    (∀ ε > 0, ∃ b : ℝ, ∀ z : V 4, z 0 = G → z 1 < b → ‖sp (sp z)‖ < 8 →
      ContDiffAt ℝ (↑(m+12 : ℕ)) X z ∧
      ∀ i, cnorm (m+12) (fun y => X y i - U y i - L y i) z ≤ ε * wt true (z 1)) →
    ∃ C' b : ℝ, ∀ z : V 4, 0 < z 0 → z 0 ≤ G → z 1 < b → ‖sp (sp z)‖ < 6 →
      ContDiffAt ℝ m X z ∧
      ∀ i, cnorm m (fun y => X y i - U y i - L y i) z ≤
        C' * wt true (z 1) * η (z 0) ^ P.tier i

end Profile

class UpAPI : Prop where
  reach {ι : Type} [Fintype ι] (P : Profile ι) (hp : P.Good true)
    (C : ℝ) : ∀ᶠ G in 𝓝[>] 0, P.Reach C G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
