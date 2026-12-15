module

public import OAI.NumberTheory.Beal.Calibration.MarkerBounds
import OAI.NumberTheory.Beal.Rate.Tactic

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.State

open WindowPrice Spectral
open Real NumberField Filter

variable {K : Type} [Field K] [NumberField K] (s : Input K)

theorem eventually_old_fee :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε → ε ≤ 1 →
        S.κ * S.oldMarks.fee / S.denom ≤ g.r (-10000000) := by
  filter_upwards [Rate.big_n (Fintype.card (Letter s.m)),
    Rate.big_r (OAI.NumberTheory.ABC.logRootDiscriminant K), Rate.big_r (theta s.band)] with
    g hcard hdisc htheta q A _ _ S ε hr hε
  refine hr.fee_old_le.trans ?_
  rates [S.h_nonneg, hr.h_le]

theorem eventually_fee [IsGalois ℚ K] :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε → ε ≤ 1 →
        S.κ * S.marks.fee / S.denom ≤
          4 * Module.finrank ℚ K * s.band.width *
            (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)) +
            g.r (-9000000) := by
  filter_upwards [eventually_old_fee s, Rate.big_n (Module.finrank ℚ K),
    Rate.small s.band.pos, Rate.big_r (OAI.NumberTheory.ABC.logRootDiscriminant K), Rate.big_r (theta s.band)] with
    g hold hrank hlo hdisc htheta q A _ _ S ε hr hε
  rw [marks, map_add, mul_add, add_div]
  refine (add_le_add (hold S hr hε) hr.fee_new_le).trans ?_
  have err : g.r (-10000000) +
      Module.finrank ℚ K *
        (2 * ((S.P.angle.leaf s.band).width - 2 * s.band.width) *
          (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) ≤
      g.r (-9000000) := by
    rates [S.P.angle.leaf_width_sub s.band, hr.eta, hr.avg_width_le]
  linear_combination err

end OAI.NumberTheory.Beal.Calibration.State
