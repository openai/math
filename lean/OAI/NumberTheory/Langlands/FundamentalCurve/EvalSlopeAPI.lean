module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotMeet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel

/-! # Slot kernel slope via kernel theorem -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Renewal

public theorem EvalSlopeAPI.proof : EvalSlopeAPI := by
  let := SetupPricesAPI.proof
  let := KernelAPI.proved
  let := HaveTapeSource.proved
  constructor
  intro G _ _ _ _ _ L R P t l m h w f hf hc hw
  let := h.ambient
  have rat := hf.kernel_rat h.label h.tape hw
  have ex : ExactA ((t.T w).sat (l.kernel w f)).incl (l.eval w f) := by
    rw [← h.prices.slots.valid.eval_ker hf hw]
    exact (l.eval w f).exact_ker
  rw [KernelBelow.iff_dPlus rat.subbundle _ (Sb.incl_monic _) ex,
    Arith.Bundle.dPlus_eq_profit, ← Degree.capacity_top, ← rat.capacity_eq]
  exact (h.toPhase.source_good.regular.slope hc hw).le

end OAI.NumberTheory.Langlands.FundamentalCurve
