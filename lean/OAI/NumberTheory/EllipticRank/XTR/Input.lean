module
public import OAI.NumberTheory.EllipticRank.XTR.BaseSpec
public import OAI.NumberTheory.EllipticRank.SAM.Port

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq HX
open OAI.NumberTheory.EllipticRank.SAM (Clock Port)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ}

/-- Failed expansion on a compiled object. -/
def NoPort (O : C.Obj) : Prop :=
  O.dim = 1 ∧ (Hom.id O + Hom.id O).Injective ∧
  ∃ c : Clock G,
    ledgerD.Mod c.q ∧ (ledgerD.v ≼ₐ[(c.q : ℝˢ)] 1) ∧ ¬ Port c O

-- Joint hypothesis to XTR: NoPort O, Equipped O P.

end OAI.NumberTheory.RankCircuits.XTR
