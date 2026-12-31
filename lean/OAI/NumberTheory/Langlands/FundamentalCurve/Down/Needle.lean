module

public import OAI.NumberTheory.Langlands.ED.Code.Matching
public import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-! Axis signatures via theta ratios. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Code Torsion
open scoped Ac

variable [Division] [TorsionData] [Phases] {d e : Type} [Fintype d] [Fintype e]

variable {C : Ac} {X : C}

/-- Signature along one row, with embedding into ambient. -/
structure Needle (A : Diagram d C) (u : Mor (A 0) X) (p : d → P)
    (F : P → Mor X X) : Prop where
  denominator : (A.act 0 (0 + Width.sq p) (thetaAlong p 0)).IsIso
  ratio (t) : ratio A p t 0 ≫ₐ u = u ≫ₐ F t

open scoped Classical in
/-- Signature along basic rows. -/
def Beacon (A : Diagram d C) (u : Mor (A 0) X) (F : d → P → Mor X X) : Prop :=
  ∀ i, Needle A u (Pi.single i 1) (F i)

/-- Base of row substitution. -/
def rowBase (A : Diagram e C) (M : Matrix d e P) :
    IsoA ((A.subst M) 0) (A 0) :=
  .ofEq (congrArg A (Width.zero_pull M))

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
