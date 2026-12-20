module

public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Event
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Spool

/-!
# Single-line renewal statement

We can renew all phase RFs in the system simultaneously, from
any vertical input (interval sequence). Each slot is spooled:
pre-assigned a `Spool` (independent of vertical input) on which one
can thread any vertical input. This is key for putting the pencil
structure on renewed slots; one can work slotwise, pencil proofs
not needing the internal structure of the family.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Filter

variable {W D : Coh} [W.Here] [D.Here] {S : GoodSet} {G : QGroup}
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}

def Ability (L : Ultra U (fun _ => W) D) (i : W.Map D) (Φ : CoreAction W G)
    (old : PhaseRF W S G → Prop) (new : PhaseRF D S G → Prop) : Prop :=
  ∀ (c : ι → ℝ), Tendsto c U atTop →
    ∃ spool : PhaseRF W S G → Box → Profile G → ℝ → Spool L,
    (∀ F B P w, old F → P ≤ B.profile → F.Test P →
      (spool F B P w).Valid Φ c (i.c.ob (F.PS B P w)) F.fam.ρ P) ∧
    ∀ s n j t, LineInput Φ c s n j t →
    ∃ renew, Event i old new j.tgt t renew ∧
    (∀ F B P w, old F → P ≤ B.profile → F.Test P →
      ∃ (x : L.BLink), Layer i j.tgt t F (renew F) B P w x.tgt ∧
        ∃ u, (spool F B P w).Thread s n j.g u x)

end OAI.NumberTheory.BSD.RADCOM.Renew
