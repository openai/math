module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Make.Envelope
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Make.Slice
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CallLower
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law

/-!
# Realization theorem

Envelope gives a strict metric realization, generically generated, with all
bundles as slices (`Realization.via_envelope`). This implies trimmed and
dense. Assuming the input has the upper tensor law, apply to slices to
obtain the upper law in the realization. Combine with the unconditional
lower call bound.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open Sheet

theorem realizationService [SimulationTheory] [AbelTheory] [FreeReplacement]
    [Envelope.Available] : RealizationTheory where
  realize hp := by
    obtain ⟨W, strict, metric, free, R, g, sp⟩ := Realization.via_envelope hp
    refine ⟨W, strict, metric, R.dense sp hp, R.trimmed g, free, ?_, R, g, sp⟩
    exact fun hu => ⟨fun hx hy =>
      SLaw.call_ext fun t => (R.upper sp hu hx hy t).antisymm (Coh.call_lower hx hy t)⟩

end OAI.NumberTheory.BSD.RADCOM.Carpet
