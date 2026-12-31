module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Mirror
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Invoiced.Invoice
public import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PairAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationEarly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Width

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Arith

theorem priced [HaveSun] [Fire]
    {B : Base} [B.Valid] {o : OrdFrame} {T C} {N : Sky o.kit B.R}
    [N.Good] [N.Mirror] (P : Plate N T C) (G : GLift N) [G.Good] :
    P.machine.Full ∧ P.machine.Invoiced := by
  let := pairAPI
  let := widthTheory
  exact (PairAPI.offer G P).upgrade

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
