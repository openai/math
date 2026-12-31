module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Extraction
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Extract.Pickoff
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart.Constant

/-!
# Extracting raw calibration wiring

Stitch port columns with disjoint supports. A activates slots whose tag falls
in the working set; B uses signed combinations of two elementary slots
so the squared contributions cancel. Shift by the residual trace (psd by
contraction) and apply sector semistability.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
open Extract Entangle

public theorem ExtractionAPI.proved : ExtractionAPI where
  wire {C _ _ _ α I σ _ _ _ _ _ X κ c ε M P sc b} hreg hfeed := by
    obtain ⟨h,rfl,ht,hp⟩ := hfeed.pick
    refine ⟨h.wire, h.rat, hp.cal, ?_⟩
    intro m D s hn hr
    have price i : P.slope i (fullTrace h.sc - rawTrace h.wire) = c := by
      rw [map_sub, hp.trace, hfeed.price, sub_zero]
    rw [sub_le_comm]
    apply le_trans (le_of_eq _) (hreg.sectors.readout_constant hreg.semi
      (h.difference ht) price D hr hn)
    simp only [FlagChain.readout, Chart.d, map_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
