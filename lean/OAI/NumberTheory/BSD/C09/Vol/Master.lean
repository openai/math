module

public import OAI.NumberTheory.BSD.C09.Vol.Basic
public import OAI.NumberTheory.BSD.C09.Center.API
public import OAI.NumberTheory.BSD.C09.Derivative.API
public import OAI.NumberTheory.BSD.C09.Rigid.API
public import OAI.NumberTheory.BSD.C09.Spread.Defs

/-! # Central multiplicity: numerical interface -/

@[expose] public section
namespace OAI.NumberTheory.BSD.C09.Numerics

/-- All numerical laws needed downstream. -/
class Master (N : Numerics) : Prop extends
    Basic N, Centered N, Varies N, Rigid N, Spread N where
  V_repeatMaster (N) {ι κ : Type} [Fintype ι] [Fintype κ]
      (P : WGraph ι) (D : QHerm (ι ⊕ κ)) :
    N.V (P.join 0) (D.submatrix (Sum.map id (Prod.fst : κ × Fin N.a → κ))) =
      (N.a.factorial : ℝ) ^ Fintype.card κ * N.mixedV P D

export Master (V_repeatMaster)

end OAI.NumberTheory.BSD.C09.Numerics
