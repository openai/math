module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic
public import OAI.NumberTheory.Langlands.AG.QC.TensorFunctor
import OAI.NumberTheory.Langlands.AG.QC.Line.Eval

/-!
# Tensoring with a line is an equivalence
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

variable {k : Type} [CommRing k] {X : Space k}

instance Line.tensorRight_isEquivalence (L : Line X) : (tensorRight L.sheaf).IsEquivalence :=
  Functor.IsEquivalence.mk' (tensorRight L.dual.sheaf)
    (tensorRightComp _ _ ≪≫
      tensorRightIso (tensorComm _ _ ≪≫ L.evalIso) ≪≫ tensorRightUnit X).symm
    (tensorRightComp _ _ ≪≫ tensorRightIso L.evalIso ≪≫ tensorRightUnit X)

instance Line.tensorLeft_isEquivalence (L : Line X) : (tensorLeft L.sheaf).IsEquivalence :=
  Functor.isEquivalence_of_iso (tensorLeftIsoRight L.sheaf).symm

lemma IsLine.tensorRight_isEquivalence {M : QC X} (h : M.IsLine) :
    (tensorRight M).IsEquivalence :=
  Line.tensorRight_isEquivalence ⟨M, h⟩

lemma IsLine.tensorLeft_isEquivalence {M : QC X} (h : M.IsLine) :
    (tensorLeft M).IsEquivalence :=
  Line.tensorLeft_isEquivalence ⟨M, h⟩

end QC

end OAI.NumberTheory.Langlands.AG
