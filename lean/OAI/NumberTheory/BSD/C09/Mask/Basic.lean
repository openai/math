module

public import OAI.NumberTheory.BSD.C09.Mask.Portion
public import OAI.NumberTheory.BSD.C08.KernelDefs
public import OAI.NumberTheory.BSD.C03.Maps

public section

namespace OAI.NumberTheory.BSD.C09

open HeckeWeil.AR
open scoped NNReal

variable {A : AC} {G : PhaseGroup}

structure Tickets (T : Kernel A G) where
  mask (w : ℝ) (p : Portion) : (T.tape w).Cut
  clear (w p) : (T.tape w).Clear (mask w p)
  length (w p) : len (mask w p) = max (w - p.len) 0
  inside (w) {p q : Portion} : p.Inside q → mask w q ≤ mask w p
  glue (w) (a b c : ℝ≥0) :
    mask w ⟨a,b+c⟩ = mask w ⟨a,b⟩ ⊓ mask w ⟨a+b,c⟩
  empty (w a) : mask w ⟨a,0⟩ = ⊤

end OAI.NumberTheory.BSD.C09
