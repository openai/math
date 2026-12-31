module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.Excursion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Palettes
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ring

/-!
# Rigging at an excursion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion

open LatticeModifications Tori FieldSetup Scope

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {s : Stage g.d.N} {I : Type}

abbrev rig (e : Excursion g K s I) (l : g.setup.Scope e.d.p) (x : I → s.Packet → Idele g.E) :=
  g.stageRig l s x (fun _ => e.n ∘ s.pack)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion
