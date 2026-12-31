module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.Sector
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Valid

/-! # Physical system requirements -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.System

open Arith Selection Meters

variable {B : Base} [HaveSun] [Full B.R] {T : Script finiteKit}

/-- Physical system validity. Joint tests are a separate property.
The line connection in every `D.states w p` is required via `line`;
arithmetic specialization of generic anchors == geometry anchor.
`sample` and `shot` require the payloads to be regular states.
Thus the script acts geometrically as well as arithmetically. -/
structure Valid (D : System B T) (r : Lab finiteKit → ℝ) : Prop where
  fired (w) : (D.run w).Fired Set.univ r w
  correct (w) : (D.run w).Correct Set.univ r w
  level (w) : (D.run w).Level w
  coherent : D.Coherent
  states (w p) : (D.states w p).Valid
  paste (w p) : (D.states w p).Paste
  line (w p A t) : ((D.run w).casting p).anchor A t = (D.states w p).rep.line A t
  sample (w p) (i : T.samples.Name p) : (D.states w p).Regular ((D.run w).sample i)
  shot (w p i h) : (D.states w p).Regular (((D.run w).casting p).shot i h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.System

