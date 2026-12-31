module

public import OAI.NumberTheory.Langlands.Calibration.BP
public import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.Calibration.BP.BPProof
import OAI.NumberTheory.Langlands.Law.CoreClosure

/-! # Bipartite test implies probe: closure -/

public section

namespace OAI.NumberTheory.Langlands.Calibration

variable {C : TriCat.{0}} {P : Price C} {p : ℝ}
variable {A : Ac.{0}} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
variable {S : ActionA C.ac A}

theorem BP.probe (h : BP S (P.r p)) : Probe S (P.r p) :=
  BP.probe_of_bp h

theorem Lit.bp (lit : Lit S P) : bpDir S P ≤ dir S P :=
  BP.bpDir_subsumed lit

end OAI.NumberTheory.Langlands.Calibration
