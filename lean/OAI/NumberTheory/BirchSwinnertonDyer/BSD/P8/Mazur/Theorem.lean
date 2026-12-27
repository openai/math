module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Mazur.Mazur
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.MakeRig
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Ratios
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta.Cubic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Plan.Prediction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Survey.Challenge

/-!
# The cyclotomic main conjecture at good primes

Ordinary (any p) and signed supersingular (odd p).
The precise claims at good primes are the fields of `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Mazur.Theorem`.

* `release` supplies an elliptic curve, a survey giving in particular a frame
  and the log-lattice basin, and the key log-lattice calculations.
* `challenge` supplies the Selmer main conjecture for the whole family of
  suitable local measures, from Kato lengths and reciprocity.
* Solve that challenge, in two ways depending on ordinarity.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
open Comparator.Kato

public theorem main : BSDSpec.Mazur.Theorem := by
  refine ⟨hasModels, ?_⟩
  intro W _ minimal p good odd
  obtain ⟨E,s,limit,earned,exact_logs⟩ := release W minimal p good
  have challenge := s.challenge
  refine ⟨placesQ, E.cofShape, inferInstance, inferInstance,
    s.r.F, dial p, s.logPoints, j p, eta p,
    ?_, ?_, ?_⟩
  · exact {
      algebraicity := s.r.ratios
      agree := (warp p).compat
      zet := dial_coe_ζ p
      limit := limit
      branch := Comparator.Kato.branch p
      eval := fun _ _ _ h => tests_of_fits h }
  · exact ordinary challenge earned
  · exact fun dvd => Plan.signed (odd dvd) dvd (Delta.bound p W good) challenge (exact_logs dvd)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
