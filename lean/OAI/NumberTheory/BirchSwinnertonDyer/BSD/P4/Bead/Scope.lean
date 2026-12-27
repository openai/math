module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Alpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Psi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.ScopeImpl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

/-- Scalar sector action agrees on integer functions with the
action from Betti expansion in precision. -/
public theorem theta_int {C : Context} (B : Bead C)
    (φ : LocallyConstant ArchSector ℤ) {τ} (h : τ = 1 ∨ τ = 2) :
    B.theta (φ.map fun x : ℤ => (x : ℂ)) τ = B.scope φ τ := by
  exact ScopeImpl.theta_int B φ h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
