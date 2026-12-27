module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Size
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Circle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.FromBinary

/-!
# The first degree zero

The Gaussian case of binary interpolation matches its potential to
a classical Dirichlet series; degree zero follows.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

open Common

public theorem degree_gm_zero_at (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) :
    B.degree (GS.Gm ℚ) = 0 := by
  exact P6.Interpolation.degree_of_circle B (P6.Split.here true hs)
    (P6.Split.rose_realizes B hs)

public theorem degree_gm_zero (B : Basin) : B.degree (GS.Gm ℚ) = 0 := by
  obtain ⟨S,hs⟩ := eventually_guarded.exists
  exact B.degree_gm_zero_at S hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
