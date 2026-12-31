module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Canyon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreRobustAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWorkshopShop

/-!
# The low-level chamber propagation estimate at axes (PRS III.G1)

Canyon variant of `Stab.Laser.RobustAPI`; also gives the weighted gains.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix

open Set WJ Ground Ultra Stab Stab.Laser
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

/-- One-period forced evolution controlled at the level of the energy and
weighted local energy norms. The source includes any delay terms; here we
consider just a differential operator. -/
def MorCell (P : ℝ) (R : V 4 → ℝ) (L : Ground (LC I ℝ)) (C : ℝ) : Prop :=
  ∀ (u : Ground (I → ℝ)), u.Class 2 (Icc 0 P) → u.Per (Icc 0 P) →
    ∀ d : ℝ, Phase.gauge 1 (u.pair 0) d →
      dn (cell P) R (wc L.uncurry u.uncurry) ≤ d →
      Wave 1 (Icc 0 P) u (C*d) ∧ zn (cell P) R u.uncurry ≤ C*d

theorem MorCell.mono {P : ℝ} {R : V 4 → ℝ} {L : Ground (LC I ℝ)} {C C' : ℝ}
    (h : MorCell P R L C) (le : C ≤ C') : MorCell P R L C' := by
  intro u hu hp d hi hd
  obtain ⟨w, z⟩ := h u hu hp d hi hd
  have g := mul_le_mul_of_nonneg_right le (Phase.gauge_valid.nonneg hi)
  exact ⟨Wave_valid.mono w g, z.trans g⟩

class CliffAPI : Prop where
  low : ∀ {I : Type} [Fintype I] [DecidableEq I] {P : ℝ} {K : Hy ℝ}
    {R : Hy (V 4 → ℝ)} {L₀ : Ground (LC I ℝ)} {L : Hy (Ground (LC I ℝ))},
    1 ≤ P → Huge 0 K → Ev (Weight P R) →
    Core.Regular 1 P L₀.uncurry → Ev (Core.Regular 100000 P L.uncurry) →
    Across 0 K R L₀ L →
    Core.Priced .base P L.uncurry ∧ (L - L₀) ≺₀g[WS 0 0 (Icc 0 P)] 1 ∧
    (He.Regular P (Core.medium L₀.uncurry) →
      He.NearWave P (Core.medium L₀.uncurry) (Core.onePeriod P L.uncurry)) ∧
    ∃ C : Hy ℝ, C ≲[Budget.subpow 0 K] 1 ∧ Ev (1 ≤ C ∧ MorCell P R L C)

  traces (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : ℝ}, 0 < P → ∀ (u : Ground E) (d : ℝ),
      (ContinuousOn u.uncurry (cell P) → WS 0 0 (Icc 0 P) u d →
        dn (cell P) 1 u.uncurry ≤ C*√P*d) ∧
      (Wave 1 (Icc 0 P) u d → zn (cell P) 1 u.uncurry ≤ C*√P*d ∧
        xn (cell P) 1 (j1 u.uncurry) ≤ C*√P*d)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
