module

public import OAI.NumberTheory.BSD.C10.Match.StatsSeat
public import OAI.NumberTheory.BSD.C10.Top.Play

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness ShaFiniteness.Stage

variable {N M : Stage} [N.Tensor] [M.Tensor] [M.Full]
variable {c : Carrier N M} {D : N.Obj}

structure Audit (π : c.Profile) (pair : Span (c.cube (.of Bool) D)) (tiny : ℝ)
    (P : Patch) (a ε : ℝ) : Prop where
  ha : 0 < a
  ready : P.Ready a ε
  stats {I R B : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype R] [DecidableEq R]
      [Fintype B] [DecidableEq B] [Nonempty B]
      {E} (d : Layout D E R B I) :
    d.Stats π pair tiny P.q a ε
  dual {I R B : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype R] [DecidableEq R]
      [Fintype B] [DecidableEq B] [Nonempty B]
      {X : M.Obj} {s : c.Seat (.of I) X} (d : Layout D s.coeff R B I) {D' V} :
    s.sub.frame = d.interval c pair →
    d.Center tiny P.q a s.q →
    s.Agrees π D' V →
    BoxField a D' V →
    DualVariation a D' V (d.raw tiny P a s.q)

end OAI.NumberTheory.BSD.C10
