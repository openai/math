module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver

/-!
# Conjugation of the evaluation morphism
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open CategoryTheory

variable {K L T : Type} [CommRing K] [CommRing L] [Algebra K L] [CommRing T]
    (Y : GS K) [HasRes K (Y.bc (algebraMap K L))]

lemma resEval_bcMap {f : K →+* T} (i : L →+* T) (h : i.comp (algebraMap K L) = f) :
    ((Y.bc (algebraMap K L)).resEval K).bcMap i h = Y.resBCoord f i h := by
  subst f
  exact (Y.resBCoord_eq i).symm

lemma resEval_mapOver [Algebra K T] (i : L →ₐ[K] T) :
    ((Y.bc (algebraMap K L)).resEval K).mapOver i =
      Y.resBCoord _ _ i.comp_algebraMap :=
  Y.resEval_bcMap i.toRingHom i.comp_algebraMap

lemma resEval_gal (g : L ≃ₐ[K] L) :
    ((Y.bc (algebraMap K L)).resEval K).mapOver g.toAlgHom =
      (Y.resLabel L g).baseChange L ≫ (Y.bc (algebraMap K L)).resEval K :=
  (Y.resEval_mapOver g.toAlgHom).trans (Y.resLabel_resEval g).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
