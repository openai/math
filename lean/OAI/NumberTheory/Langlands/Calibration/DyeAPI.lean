module

public import OAI.NumberTheory.Langlands.Calibration.Color
public import OAI.NumberTheory.Langlands.Performance
public import OAI.NumberTheory.Langlands.Price.Factor

/-! Uniform colors for incomplete lit prices with measured performance. -/

public section

namespace OAI.NumberTheory.Langlands.Calibration

open DG

class DyeAPI (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop where
  dyed {C : DGCat.{0}} [Stable C] (e : Performance C A) {P : Price C.triCat} :
    Regular e.action →
    (∀ a, P.Factor P (fun x => e.action x a) (len A a)) →
    Lit e.action P → Dyed e.action P

end OAI.NumberTheory.Langlands.Calibration
