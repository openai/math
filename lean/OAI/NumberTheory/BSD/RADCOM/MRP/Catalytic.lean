module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

/-!
# Catalysis by tensor amplification

We isolate a property used in record projection: one can match two equal-rank arrows
after tensoring by some common auxiliary factor (catalyst). This will hold in free
rank ultraproducts under a rank density hypothesis.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

class Catalytic (C : Sheet) [C.Tensor] [C.Length] : Prop where
  match_equal (a b : C.Arr) (h : len a = len b) :
    ∃ W : C.Ob, 0 < W.rk ∧
      ∃ f, (f :ₒ a.tgt * W ⟶ b.src * W) ∧
        len (b * W.id ⊚ f ⊚ a * W.id) = len a * W.rk

end OAI.NumberTheory.BSD.RADCOM.Sheet
