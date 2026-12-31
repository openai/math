module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.ContactEdgeTheorem
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.ContactChartPanel
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Bound

/-!
# Slit coordinates (end of §20)
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level

namespace Shoot

variable [Backdrop] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    {m : Shoot L} {e : ℕ → Bool → Sector m.μ} {U : UFrame ℕ} [U.CI] {E : Engine m.site}

/-- In a realized (conditioned) engine one has the slit charts of §20:
by this theorem together with
`Engine.contains_iff` + `ChartInput.threshold`,
`ChartInput.lower`, `ceilings`, `ChartInput.nil_index`,
`Play.null_kernel`, `panel_grid`, `panel_le`, `panel_contains_iff`.
-/
theorem Realized.chart (r : m.Realized e U E) : E.ChartInput where
  standard F := by
    rw [Site.toll,m.fee_vol,Profile.fiber_self]; rfl
  high {F _ _ _ _} hs ht ha hy clear :=
    r.bound (E.shutter_slit (((Engine.chartPool L.K).base 0).catalog Bool) false true F)
      (by decide) (w := Engine.twin hs ht) ha hy clear

end Shoot
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
