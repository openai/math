module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Has
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Defs
public import OAI.NumberTheory.BSD.RADCOM.C02.SepMetric

/-!
# Through-condition for productive stages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil G

variable {P : Type} {ν : P → ℝ}

/-- Through-condition for the production of the entropy host from samples.
Activity marks the places where specialization of graphs is guaranteed. -/
structure Productive (K : Type) [Field K] (v : P → K → ℝ)
    (active : P → Prop) (D₀ : ℕ → ℕ) (S : Stage ν) : Prop where
  windows : S.Windows
  sep : Sep.StageSep D₀ S
  graph : Graph.Has K v active S

end OAI.NumberTheory.BSD.RADCOM.C02
