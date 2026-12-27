module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Ticket

/-!
# The two seed supplies
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
open P2 Log Short Germ

variable {R : Realization} [R.World]
    {M : ModelPlan} {n : ℕ∞} {α I : Type} {b : Budget α} {S : Drapery R}
    (C : Catalog R M n) (j : Job R M n b I S)

abbrev unary (i) := Wrd.ins j.a () (j.c i)

def baton : Baton j.unary :=
  ⟨fun _ => j.δ, BoxMat.const _, fun _ => j.avail _ _, fun _ => j.commute⟩

/-- At the bump, tickets supported on either spare. -/
def Backing : Prop :=
  ∀ {B}, B = j.bump.Y ∨ B = j.bump.Z →
    ∀ (p : Boot C b.bump B j.bump.unary),
      ∀ {h s m l}, Range (-j.g) j.g j.bump.c h s m l →
        Nonempty (SeedTicket S p j.bump.baton (iheft () h) s m l)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
