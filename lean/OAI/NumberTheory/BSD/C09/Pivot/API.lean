module
public import OAI.NumberTheory.BSD.C09.Spread.Defs

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Numerics

class Pivot (N : Numerics) : Prop where
  V_repeat (N) {ι κ : Type} [Fintype ι] [Fintype κ]
      (P : WGraph ι) (D : QHerm (ι ⊕ κ)) :
    N.V (P.join 0)
        (D.submatrix (Sum.map id (Prod.fst : κ × Fin N.a → κ))) =
      (N.a.factorial : ℝ) ^ Fintype.card κ * N.mixedV P D

export Pivot (V_repeat)

end OAI.NumberTheory.BSD.C09.Numerics
