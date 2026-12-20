module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Collage
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Law

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

class HasCollages : Prop where
  exists_collage {s : Kit} [s.AtomLaw] [s.PPLaw]
      {Ω : Samples} {g : Prog s Ω} {ι : Type} [Fintype ι]
      {A : Islands g ι} :
    A.Good → ∃ D : Collage A, D.Natural

end OAI.NumberTheory.BSD.RADCOM.C10
