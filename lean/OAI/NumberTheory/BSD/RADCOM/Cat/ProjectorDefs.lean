module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs

/-! Projectors (idempotents), complements and signs. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
variable {C : Sheet}

structure Proj (p : C.Arr) (X : C.Ob) : Prop extends p.On X X where
  idem : p ⊚ p = p

structure ProjOn (p : C.Arr) (X : C.Ob) (U : C.Cut) : Prop extends p.Proj X where
  im : p.im = U

def rest (p : C.Arr) : C.Arr := p.src.id - p
def sign (p : C.Arr) : C.Arr := p.src.id - (p + p)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
