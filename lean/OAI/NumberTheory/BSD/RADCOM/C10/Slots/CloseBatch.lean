module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Provides
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Batch
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs

/-!
# Closing cursor quadratures to slots

Input one `Batch` per finite slot program in one joint system:
arithmetic realization with respect to quadratures of arbitrarily
fine mesh (and a uniform replay ticket per comparison). Extend to
a cofinal portfolio, take arithmetic UL and flatten, invoke recovery
and spectator theorems.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag

class CloseBatches : Prop where
  close [UPTheory]
    {W V D : Coh} [W.Here] [V.Here] [D.Here] [V.Linear KB] [D.Linear KB]
    {κ : Type} {U : Ultrafilter κ} [FreeUl U]
    {F : W.Strong V} [F.Here] {L : Joint U V D} [Shifted L] [L.Linear KB]
    {G : QGroup} {ρ : CoreAction W G} [ρ.Optimal] {N : Rig F L ρ}
    {s : Kit} [s.N.Linear KB] [s.Law] [s.CostLimit] [s.Recovery]
    {Φ : s.N.Map D.G} [Φ.Total] [Φ.PP] [Φ.Sym] [Φ.LengthPreserving] [Φ.Linear KB]
    {ext : Φ.Link → Pack F L} (he : ExtLaw ext)
    (h : ∀ (Ω : Samples) (g : Prog s Ω), Nonempty (Batch ext N g)) :
    s.ProvidesSlots F ρ

end OAI.NumberTheory.BSD.RADCOM.C10
