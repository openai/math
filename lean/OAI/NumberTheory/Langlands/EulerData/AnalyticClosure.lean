module

public import OAI.NumberTheory.Langlands.EulerData.StripAPI

import OAI.NumberTheory.Langlands.EulerData.Continuation
import OAI.Analysis.Langlands.HadamardClosure

/-!
# Spectral analytic theorems

See also `Eta` for the parallel determinant and eta results.
-/

public section

namespace OAI.NumberTheory.Langlands.EulerData

open Analysis.Langlands

theorem stripAnalytic : StripAnalyticTheorem :=
  @stripAnalytic_of_hadamard hadamard

theorem spectralAnalytic : SpectralAnalyticTheorem :=
  stripAnalytic.critical

end OAI.NumberTheory.Langlands.EulerData
