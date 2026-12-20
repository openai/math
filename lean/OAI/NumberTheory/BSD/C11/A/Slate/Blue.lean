module

public import OAI.NumberTheory.BSD.C11.A.Slate.LawSpec
public import OAI.NumberTheory.BSD.C11.B.BonusEI
public import OAI.NumberTheory.BSD.C11.Script.Warps

/-!
# Finite stage slate properties
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness QHerm

variable {G : Stage} [G.Tensor] [G.Full] [G.TensorFlat] [G.TensorVol]
variable {X : G.Obj} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The properties maintained under grouping of Letters. -/
structure Slate.Blue (S : Slate X ι) (β : Set.Ioc (0:ℝ) 1) : Prop where
  law_spec : S.LawSpec β
  warps : S.Warps
  vol : X.vol = 1
  top (w s) : ((S.col w).d s).d ⊤ = 0
  bonus (w s) : ((S.col w).d s).BonusEI β (S.euler w s)
  closed (w s) : ((S.col w).d s).Closed
  e_split (w : Word X ι) (x y : QCol w.axis) :
    S.e w (rankOne x) (rankOne y) =
      ∑ i, S.e (.one ..) (rankOne (w.localize x i)) (rankOne (w.localize y i))

/-- Closure of the property under grouping, for Slates used. -/
def Store.Issued (F : Store G) (β : Set.Ioc (0:ℝ) 1) : Prop :=
  ∀ {X : G.Obj} {ι : Type} [Fintype ι] [DecidableEq ι] (S : Slate X ι),
    S.Blue β → F.has S → ∀ w, F.has (S.group w)

end OAI.NumberTheory.BSD.C11
