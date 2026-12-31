module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Pert

/-!
# Macro mass symbols

Order-zero operators on metrics with real even left symbol
and symmetric-tensor output. Will insert them into the linear equation.

The field operations of [V] D can conveniently be treated as linear
maps on all inputs (especially for polynomial dependence); we ask
that the quantization formula be obeyed only on packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Mass

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stat

abbrev Index := Fin 4 × Fin 4

abbrev Box := Index → Index → PDO.Symb 4 ℝ

def entry (m : Box) (i j : Index) : PDO.Symb 4 :=
  fun z => m i j z

def op (m : Box) (u : Met) : Met :=
  fun x a b => ∑ j, DSS.op (entry m (a, b) j) (fun y => u y j.1 j.2) x

variable [Run]
attribute [local instance] Run.curr

structure Good (m : ℋ Box) : Prop where
  real (i j : Index) : Ev (DSS.realSym (entry m i j))
  echo (i j : Index) : Ev (DSS.echoSym per (entry m i j))
  bounds (i j : Index) : (DSS.standard N.g).S 0 1 (entry m i j)
  symm : Ev (∀ (i : Index), m i.swap = m i)

def Represents (m : ℋ Box) (M : ℋ MOp) : Prop :=
  ∀ ⦃a b : ℝ⦄ ⦃u : ℋ Met⦄, Packet a b u → Ev (M u = op m u)

structure Family (m : ℋ (X 4 → Box)) (M : ℋ (X 4 → MOp)) : Prop where
  cont : Ev (∀ i j x, x ≠ 0 → ∀ ξ, ContinuousOn (fun v => m v i j (x, ξ)) cube)
  good {v : ℋ (X 4)} : Ev (v ∈ cube) → Good (m v)
  rep {v : ℋ (X 4)} : Ev (v ∈ cube) → Represents (m v) (M v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Mass
