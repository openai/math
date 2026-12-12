module

public import OAI.NumberTheory.Transcendence.Geo.RET.Spec
import OAI.NumberTheory.Transcendence.Curves.Cover.Descent
import OAI.NumberTheory.Transcendence.Curves.Localization.Trace
import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
import OAI.NumberTheory.Transcendence.Geo.RET.Proof
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity

/-!
The construction of `FiniteRET` follows the earlier formalization of the
Riemann existence theorem.
-/

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence Curves Analytic

public lemma ret : FiniteRET :=
  letI := Bipartite.assemblyStepFreeLine
  letI := Cover.RET.assemblyStep Kernel.SeparatorClaim.assemblyStep
  letI := Connectivity.assemblyStep
  FiniteRET.assemblyStep

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
