module

public import OAI.NumberTheory.Langlands.BlochKato.Tone
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Data.EReal.Inv
public import Mathlib.Tactic.Measurability
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Local phase readings

Paper 9: data reporting phasewise solar interactions with thermal references,
and solar distances.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open MeasureTheory EN Lab

/-- Readings on `Ω`. Versions: for each choice of states, jointly for all real
or tone parameters. -/
structure Eye (X : Geo finiteKit) (Ω : Type) where
  /-- Solar interaction with a tone. -/
  J : {A : Lab finiteKit} → State X A → Tone A → Ω → ℝ
  /-- Solar distance at time `s`: distance between the solar images of the two
  states **each dilated by `s`**. -/
  δ : {A : Lab finiteKit} → State X A → State X A → ℝ → Ω → ℝ

variable {X : Geo finiteKit} {Ω : Type}

/-- Minimal properties for energy laws. Only `J` is used here. -/
structure Eye.Basic [MeasurableSpace Ω] (e : Eye X Ω) (μ : Measure Ω) : Prop where
  meas {A} (x : State X A) (f : Ω → Tone A) : AEMeasurable f μ →
    AEMeasurable (fun ω => e.J x (f ω) ω) μ
  zero_left {A} (t : Tone A) (ω) : e.J 0 t ω = 0
  zero_right {A} (x : State X A) (ω) : e.J x 0 ω = 0
  lip {A} (x y : State X A) : ∀ᵐ ω ∂μ, ∀ t : Tone A, t.Good →
    |e.J x t ω - e.J y t ω| ≤ dist x y * dist (t.state X) 0

end OAI.NumberTheory.Langlands.BlochKato
