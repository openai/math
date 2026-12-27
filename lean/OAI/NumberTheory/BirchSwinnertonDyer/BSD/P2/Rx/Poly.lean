module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RxDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx
variable (P Q : Rx)

def contact : ℝ := P.mu * Q.nu + P.nu * Q.mu - P.seam.cross Q.seam

lemma contact_comm : P.contact Q = Q.contact P := by
  rw [contact, contact, Profile.cross_comm]
  ring

def predLen (a b : ℝ) : ℝ := (a - P.mu) * (b - P.nu) - P.seam.energy

def B (D : Pole × Pole) : ℝ := P.predLen D.1.width D.2.width

/-- The rectangle widths strictly exceed both masses. -/
def Wide (D : Pole × Pole) : Prop := P.mu < D.1.width ∧ P.nu < D.2.width

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx
