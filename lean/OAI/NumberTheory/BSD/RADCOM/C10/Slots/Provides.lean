module
public import OAI.NumberTheory.BSD.RADCOM.KB
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Ready
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.RunOK
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Seated
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ExtLaw

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag
open scoped Quaternion

variable [UPTheory] {W V : Coh} [W.Here] [V.Here] [V.Linear KB] {G : QGroup}

/-- Common final environment for slots. -/
def Kit.ProvidesSlots (s : Kit) [s.N.Linear KB] (F : W.Strong V) (ρ : CoreAction W G) :
    Prop :=
  ∃ (ι : Type 1) (U : Ultrafilter ι) (_ : FreeUl U)
    (D : Coh) (_ : D.Here) (_ : D.Linear KB)
    (L : Joint U V D) (_ : Shifted L) (_ : L.Linear KB)
    (N : Rig F L ρ)
    (Φ : s.N.Map D.G) (_ : Φ.Total) (_ : Φ.PP) (_ : Φ.Sym)
    (_ : Φ.LengthPreserving) (_ : Φ.Linear KB)
    (ext : Φ.Link → Pack F L),
    ExtLaw ext ∧
    ∀ g : Root s, ∃ (S : Slots Φ) (e : SlotEval g Φ) (r : Realize G F L ℍ),
      S.Law ∧ e.Natural S ∧ e.RunOK S ∧ S.Seated ext r ∧ r.Ready N

end OAI.NumberTheory.BSD.RADCOM.C10
