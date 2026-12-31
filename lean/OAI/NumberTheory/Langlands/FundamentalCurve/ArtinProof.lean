module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
public import OAI.NumberTheory.Langlands.ArtinWitness
public import OAI.NumberTheory.Langlands.ArtinLaw
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.PNT.Primes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

/-!
# Proof that scalar and Artin are levels

These are levels a posteriori from the priced tapes from the previous
paper and finite-field separators.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Base

public theorem artinLevelAPI_of [Tape.Label.ArtinAPI] [HaveArtinLabel]
    [HaveHorizonFrob] [Arith.HaveGroupingKit] : ArtinLevelAPI where
  level B _ F := by
    obtain ⟨t, l, h⟩ := HaveArtinLabel.exists_tape B F
    exact h.phase.isLevel h.full
  retained_cofinite B F := by
    change ((ramPrimes F)ᶜ)ᶜ.Finite
    rw [compl_compl]
    exact HaveHorizonFrob.finite F
  res B _ _ _ h _ hp e := B.res_artin h hp e

public theorem scalarLevelAPI_of [HaveArtinLabel] [PNT.PrimeTheorem] :
    ScalarLevelAPI where
  level B _ := by
    obtain ⟨t, _, h⟩ := HaveArtinLabel.exists_tape B ⊥
    have hp := (h.tape.trivial_phase Unit).isLevel h.full
    rw [h.uses] at hp
    exact hp

end OAI.NumberTheory.Langlands.FundamentalCurve
