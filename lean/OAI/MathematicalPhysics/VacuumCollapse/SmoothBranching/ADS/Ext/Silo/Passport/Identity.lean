module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportRegistry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Credible
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Film-year credentials

For invoking the transition packet. These checks need not wait
even for the nomination: the film is worked out using geometry
secured from the start.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false

public section
noncomputable section

open Ultra ZoomCalc Stage Desk Calendar

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [AlmanacTables]

theorem credible [Zoom] [Desk] [Calendar] {i t v}
    (h : Edition i t v) (hf : t.vintage.Fresh) :
    t.filmIssue.Credible := by
  have le : t.slip.annulusFee ≤ t.filmIssue.cost := by
    change _ ≤ t.slip.x / (t.slip.page.v 245 : ℝ)^90
    eprice [t.slip.pos]
  refine
    { page := h.date.page
      x := ?_
      link := hf.ann
      regular := hf.regular.mono le
      mz := hf.mz_reads
      mz_int := hf.mz_int
      mz_one := (zero_add (1:K)) ▸ IntK.zero.add_one_le hf.mz_int hf.mz_pos
      mz_price := hf.mz.mono (neg_le_neg le) }
  change Ev (t.print.year.X = stepR (-t.slip.x))
  filter_upwards [h.year, year_X i] with j p q
  rw [p,h.slip]
  exact q

attribute [local instance] Scenario.calendar

variable [Forecast.Ready] [T.Glide.Early] [Script] [FrontTheory] [T.Glide.Safe]
variable [Zoom] [Desk] [Compact] [Scenario]

theorem credible_now : nowTicket.filmIssue.Credible :=
  credible FrontTheory.now fresh_now

theorem credible_next : nextTicket.filmIssue.Credible :=
  credible FrontTheory.next fresh_next

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
