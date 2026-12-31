module

public import OAI.NumberTheory.Langlands.ED.Framed.FrameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits

/-! # Product law when coefficient algebra has many units -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED.Framed

open FundamentalCurve

variable [Division]

class FlatProductLaw : Prop where
  exists_splits {k : Type} [Field k] [Algebra K0 k]
      {d e : Type} [Fintype d] [Fintype e] {R : Type} [CommRing R] [Algebra k R]
      (h : Trop.ManyUnits k R)
      (x : Framed k d R) (y : Framed k e R) :
    ∃ p : Framed k (d ⊕ e) R, p.Splits x y

end OAI.NumberTheory.Langlands.ED.Framed
