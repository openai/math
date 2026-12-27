module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PsiImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Psi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Psi

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

variable {C : Context} (B : Bead C)

lemma psi_access (V i τ) : B.psi V i τ = PsiImpl.psi B V i τ := by
  rfl

lemma psiInv_access (V i τ) : B.psiInv V i τ = PsiImpl.psiInv B V i τ := by
  rfl

lemma scope_access (φ τ) : B.scope φ τ = PsiImpl.scope B φ τ := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
