module

public import OAI.Analysis.AsymptoticField.Integer

/-!
# Spectral restrictions

Definitions. See `FrequencyBand` for the results.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField
variable [Scale]

structure ChordBand (U : AddSubmonoid 𝓡) (f : 𝓡 → 𝓒) : Prop where
  ni : NearlyInternal f
  periodic : Function.Periodic f 1
  tail {k : 𝓡} : k ∈ cInt → k ∉ U → pcf 1 f k = 0

/-- Real-valued version. -/
abbrev ChordBandR (U : AddSubmonoid 𝓡) (f : 𝓡 → 𝓡) :=
  ChordBand U (fun x => (f x : 𝓒))

/-- Just the standard frequencies. -/
def standardFreq : AddSubmonoid 𝓡 where
  carrier := {k | ∃ m : ℤ, k = m}
  zero_mem' := ⟨0, Int.cast_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, (Int.cast_add ..).symm⟩

/-- Only standard frequencies (e.g., probe angle in paper III). -/
abbrev StdBand (f : 𝓡 → 𝓒) := ChordBand standardFreq f

/-- Real-valued version. -/
abbrev StdBandR (f : 𝓡 → 𝓡) := StdBand (fun x => (f x : 𝓒))

end AsymptoticField

end

end OAI.Analysis
