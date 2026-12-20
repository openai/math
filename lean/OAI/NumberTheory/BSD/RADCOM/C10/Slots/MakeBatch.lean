module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Batch
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Lens
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs

/-! Cursor quadratures from a lens by cells and stacks. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag

class MakeBatch : Prop where
  make [UPTheory]
    {W V D : Coh} [W.Here] [V.Here] [D.Here]
    {κ : Type} {U : Ultrafilter κ} [FreeUl U]
    {F : W.Strong V} [F.Here] {L : Joint U V D} [Shifted L]
    {G : QGroup} {ρ : CoreAction W G} [ρ.Optimal] {N : Rig F L ρ}
    {s : Kit} [s.Law]
    {Φ : s.N.Map D.G} [Φ.Total] [Φ.PP] [Φ.Sym] [Φ.LengthPreserving]
    {ext : Φ.Link → Pack F L}
    (lens : Lens ext N) (Ω : Samples) (g : Prog s Ω) :
    Nonempty (Batch ext N g)

end OAI.NumberTheory.BSD.RADCOM.C10
