module

public import OAI.NumberTheory.Langlands.Arch.DecayIntegral.Integral
import OAI.NumberTheory.Langlands.Arch.Estimate
import OAI.NumberTheory.Langlands.MGL.IwasawaWeightClosure

/-!
# Absolute convergence of Rankin–Selberg integrals from decay (closure)
-/

public section

namespace OAI.NumberTheory.Langlands.Arch

theorem decayIntegral : DecayIntegral :=
  @decayIntegral_of_weight MGL.iwasawaWeightIntegrable

end OAI.NumberTheory.Langlands.Arch
