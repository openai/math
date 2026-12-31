module

public import OAI.NumberTheory.Langlands.AG.FTSep
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# API for separated finite type schemes
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k]
variable {X Y Z W : Space k} {f : X ⟶ Y}

lemma FTSep.of_base [FTSep Y] (hf : FiniteType f) (hs : Separated f) : FTSep X where
  toQcSepScheme := .of_base hf.representable hf.quasiCompact hs
  ft := hf.comp (FTSep.finiteType Y)

lemma FiniteType.of_ftSep [FTSep X] [QcSepScheme Y] (f : X ⟶ Y) : FiniteType f :=
  .of_comp (FTSep.finiteType X) (AG.representable (toPt Y)) (QcSepScheme.sep Y).quasiSeparated

lemma Proper.ftSep [FTSep Y] (hf : Proper f) : FTSep X :=
  .of_base hf.finiteType hf.separated

lemma ClosedImm.ftSep [FTSep Y] (hf : ClosedImm f) : FTSep X :=
  hf.finiteMap.proper.ftSep

lemma IsChart.ftSep [FTSep X] {A : CommAlgCat.{0} k} {x : X A} (hx : IsChart x) :
    FTSep (Spec A) :=
  .of_base ⟨OpenImm.locally hx _, quasiCompact _⟩ (separated (ofPoint x))

instance : FTSep (pt k) where
  ft := FiniteType.of_isIso (𝟙 _)

lemma FTSep.of_pullback {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [FTSep X] [FTSep Y] [QcSepScheme Z] (sq : IsPullback a b f g) :
    FTSep W :=
  .of_base ((FiniteType.of_ftSep f).base sq) ((AG.separated f).base sq)

instance [FTSep X] [FTSep Y] [QcSepScheme Z] (f : X ⟶ Z) (g : Y ⟶ Z) :
    FTSep (pb f g) :=
  .of_pullback (pb.isPullback ..)

instance [FTSep X] [FTSep Y] : FTSep (X ×ₛ Y) :=
  .of_pullback (prod.isPullback ..)

end OAI.NumberTheory.Langlands.AG
