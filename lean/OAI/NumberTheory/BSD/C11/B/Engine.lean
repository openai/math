module

public import OAI.NumberTheory.BSD.C11.B.SlopeTheorem
public import OAI.NumberTheory.BSD.C11.B.BonusEI
public import OAI.NumberTheory.BSD.C11.B.Growth

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11
open HeckeWeil.AR

class QEngine : Prop where
  stairs {ι : Type} [Fintype ι] {L : Type 1} [RankLat L]
      {β : Set.Ioc (0:ℝ) 1} {D : QDegree ι L} {e : Biform ι} :
    D.Closed → (D.real β).Finite → (∀ X Y, e X Y = e Y X) →
    D.Stairs β.val e → D.BonusEI β e
  pays {ι : Type} [Fintype ι] {L : Type 1} [RankLat L]
      {β : Set.Ioc (0:ℝ) 1} {D : QDegree ι L} {e : Biform ι} :
    D.Closed → D.BonusEI β e → D.Pays e

end OAI.NumberTheory.BSD.C11
