module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MatchStatement

/-!
# Error in the regular harmonic coefficient

The regular coefficient differs from its prescribed value by the sum
of the slow and fast returns. The slow return is controlled at every
time and the fast return on the collar. In the ultrametric norm, their
sum satisfies the same bound as each return. This controls the error
throughout the collar, including times when the request is nonzero.
-/

public section

namespace OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Match

open Analysis.AsymptoticField Analysis.AsymptoticField.SeparatedParameters
open Analysis.Harmonic.SolidHarmonic Analysis.NormEstimates
open scoped FastNormed FastCol FastVJet

variable [Scale] [Params] {d : ℕ} {y : Trial d}

/-- Bound the deviation from the request pointwise on the collar. -/
theorem Trial.OK.norm_regular_sub_request_le (h : y.OK)
    {regular requested : Col (VJet d)} {s : 𝓡} (hs : s ∈ Slot.collar)
    (he : regular = requested + y.slow.ret s + y.fast.ret s) :
    ‖regular - requested‖ ≤ retAmp := by
  rw [he, add_assoc, add_sub_cancel_left]
  exact um_add (h.slow.ret.norm trivial) (h.fast.ret.norm hs)

end OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Match
