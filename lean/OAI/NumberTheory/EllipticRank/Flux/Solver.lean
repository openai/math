module
public import OAI.NumberTheory.EllipticRank.XTR.Input
public import OAI.NumberTheory.EllipticRank.XTR.Output

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux
open OAI.NumberTheory.RankCircuits NSA HX XTR

/-- Black box to XTR: `NoPort` on a normalized stone, equipped with a lift
  to a recipient, yields output for that recipient. -/
def Solver : Prop :=
  ∀ {G H : Scale} {κ : Sig G} {κ' : Sig H} {C : HX G κ} {E : HX H κ'}
    {O : C.Obj} {P : Recipient E}, NoPort O → Equipped O P → Output P
