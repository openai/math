module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock
public import OAI.NumberTheory.Langlands.Walsh.Walsh

/-!
# Controlled gates

Reversible gates on two registers that leave the first (center) unchanged.
For pure wires.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable {I : Type} {c : Clock I}

/-- Controlled permutation on a pair of pure wires. -/
structure Control (C X : PureWire c) where
  run : (i : I) → C.idx i → Equiv.Perm (X.idx i)

namespace Control

variable {C D X Y : PureWire c}

def perm (g : Control C X) (i : I) : Equiv.Perm ((C.tensor X).idx i) where
  toFun u := (u.1, g.run i u.1 u.2)
  invFun u := (u.1, (g.run i u.1).symm u.2)
  left_inv _ := Prod.ext rfl (Equiv.symm_apply_apply ..)
  right_inv _ := Prod.ext rfl (Equiv.apply_symm_apply ..)

def both (g : Control C X) (h : Control C Y) : Control C (X.tensor Y) where
  run i u := (g.run i u).prodCongr (h.run i u)

def tensor (g : Control C X) (h : Control D Y) : Control (C.tensor D) (X.tensor Y) where
  run i u := (g.run i u.1).prodCongr (h.run i u.2)

/-- Controlled XOR. -/
def add (c : Clock I) : Control c.bit c.bit where
  run _ := Walsh.shift

end Control

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
