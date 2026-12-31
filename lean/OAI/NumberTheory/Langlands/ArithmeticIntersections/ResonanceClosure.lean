module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResonanceAPI
import OAI.NumberTheory.Langlands.AR.ARBill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.ArithBill
import OAI.NumberTheory.Langlands.AR.Maps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# ResonanceTheory
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

private theorem epi_cost {R : Arith} {Y Y' : R.Bundle} (hY : Y.Neutral) (hY' : Y'.Neutral)
    {g : Mor Y.obj Y'.obj} (hg : g.Epic) (v : Y'.Cut) :
    Y.d ((Y.map Y' g).pull v) = Y'.d v := by
  apply le_antisymm
  · refine iSup₂_le fun U h => ?_
    have hp := Y'.deg_le_d_fiber (g.push U)
    rw [Y.fiber_push, h, (Y.epic_map Y' hg).push_pull, R.deg_push] at hp
    exact le_trans (EReal.coe_le_coe_iff.mpr
      (le_sub_iff_add_le.mpr (add_le_of_nonpos_right (hY.obj.nonpos _)))) hp
  · refine iSup₂_le fun V h => ?_
    have hp := Y.deg_le_d_fiber (g.pull V)
    rwa [Y.fiber_pull, h, R.deg_pull_of_epic hg,
      (hY.obj.deg_ker_range hY'.obj g).1, zero_add] at hp

public theorem resonanceTheory : ResonanceTheory where
  clear h hS _ _ ip _ hv := by
    obtain ⟨f,rfl⟩ := ip
    rw [Arith.Bundle.Clear, (h.costs hv).2, hS.d_ker, mul_zero]
  project {R} _ _ {K A w S} _ _ _ _ _ h hS hs hY hY' _ _ hp hq ip iq ker := by
    obtain ⟨f,rfl⟩ := ip
    obtain ⟨g,hg,rfl⟩ := iq
    refine ⟨h.costs.project _ (hS.d_pull hp) (epi_cost hY hY' hg), fun v => ?_⟩
    exact (h.bills v).project _
      (S.project_bill v hp (fun t => (hS.strict f).epic hp v 0 t))
      ((A.spec v).project_bill hg hq)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
