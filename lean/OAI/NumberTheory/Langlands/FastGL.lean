module

public import OAI.NumberTheory.Langlands.MGL.AdelicBasic
public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace

/-!
# Optional shortcuts for topology instances on adelic GL
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FastGL

open _root_.MeasureTheory Filter Topology
open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

scoped instance : T2Space G := inferInstance
scoped instance : SecondCountableTopology G := inferInstance
scoped instance : IsTopologicalGroup G := inferInstance
scoped instance : LocallyCompactSpace G := inferInstance
scoped instance : SigmaCompactSpace G := inferInstance
scoped instance : BorelSpace G := inferInstance

end OAI.NumberTheory.Langlands.FastGL
