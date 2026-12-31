module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Test
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Activation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.JointClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.DivisionClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.SponsorClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.HiltClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DendriteClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CeramicClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CindersClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Nowcast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-!
# Closure: joint solver at two heights

Compare the multiplier lifting problem in Paper 5,
`wedge:lift`. Here we're aiming to pay for denominator inversion
at the higher level, and usability of the equation at the lower,
via bare clearance.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications

theorem twinSolver : TwinSolver := by
  have := agenSummons
  have := sponsorSummons
  have := hilt
  have := divisionKit
  have := PIT.openWater
  have := PIT.harborCore
  have := PIT.dendrite
  have := ceramicSummons
  have := cindersSummons
  refine ⟨fun sep σ pay k _ _ hi lo n u =>
    twinSolverCore sep σ pay k hi lo n u (Arena.jointAPI ..) ?_⟩
  intro D ι _ _ a run
  exact (Arena.nowcast (AgenSummons.manor run)
    (CeramicSummons.vitrified σ run)
    (CindersSummons.greve sep σ run)).1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
