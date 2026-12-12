module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitCircuit
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Gain
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Diagonal
import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Successor
import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Carry

/-!
# The geometric construction from the digit theorem

Choose a common lane count and induct on the precision. The terms for the
hypothetical read at successive depths telescope.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Filter Primes

/-- Assemble digit circuits to achieve arbitrarily large gain. -/
public theorem unboundedGain_of_digitCircuits [ReadKnowledge]
    {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
    {sa : ScaleParams} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
    (hdigit : HasDigitCircuits Q sa H J) :
    UnboundedGain Q sa H J := by
  obtain ⟨D, hd⟩ := hdigit
  apply unboundedGain_of_full_precision D
  filter_upwards [hd, eventually_fits Q D] with s hs fit r hr
  -- Common lane count; there are finitely many digits.
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr fun d => hs d _ hr.aperture_profile)).exists
  refine ⟨n, ⟨hn.ne'⟩, ?_⟩
  suffices ∀ j, s.m ≤ j → j ≤ s.N → Attainable Q s H J D r n j from this _ s.m_le_N le_rfl
  intro j hlo
  induction j, hlo using Nat.le_induction with
  | base => exact fun _ => attainable_initial fit hr
  | succ j hlo ih =>
    intro hj
    obtain ⟨_, _, _, _, _, _, _, _, _, digit⟩ := h ⟨j, hlo, hj⟩
    exact (ih (Nat.le_of_lt hj)).step fit hr digit

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
