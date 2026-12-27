module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Norms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.System

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2

variable (F : Type) [Field F] [NumberField F] [BSD.Places F]

/-- All finite places with normalized weights. -/
noncomputable abbrev places : H2.Places :=
  ⟨FPlace F, H.wf, H.wf_pos⟩

lemma weight_places (v : FPlace F) : (places F).weight v = H.wf v := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
