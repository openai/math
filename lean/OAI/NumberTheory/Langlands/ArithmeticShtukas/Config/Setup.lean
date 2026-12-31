module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
public import OAI.NumberTheory.Langlands.FieldSetup

/-!
# Scanner field data for P5
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

variable {F : Type} [Field F] [NumberField F]

abbrev setup (g : Config F) : _root_.OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup F where
  n := g.n
  conductor := g.b
  hn := g.hn
  hb := g.hb
  split := g.split
  emb_nonempty := g.emb_nonempty
  Leg := g.d.Leg
  aux := panel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
