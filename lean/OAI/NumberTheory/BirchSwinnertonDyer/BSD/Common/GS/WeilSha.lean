module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ShaImpl

/-!
# Tate–Shafarevich groups and Weil restriction
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

variable (K : Type) [Field K] [NumberField K] [Places K]
variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
variable (X : GS L) [X.FiniteType]

lemma exists_resSha :
    ∃ e : (X.res K).Sha ≃+ X.Sha, ∀ x, (e x).val =
      (X.resEval K).onGalPts.H1 ((X.res K).galResH1 (GalAbs.lift K L) x.val) := by
  exact exists_resSha_impl _ X

/-- Evaluation gives an isomorphism on Tate–Shafarevich groups. -/
noncomputable def resSha : (X.res K).Sha ≃+ X.Sha :=
  (X.exists_resSha K).choose

lemma resSha_apply (x) :
    (X.resSha K x).val = (X.resEval K).onGalPts.H1 ((X.res K).galResH1 (GalAbs.lift K L) x.val) :=
  (X.exists_resSha K).choose_spec x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
