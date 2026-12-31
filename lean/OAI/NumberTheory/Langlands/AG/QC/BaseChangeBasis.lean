module

public import OAI.NumberTheory.Langlands.AG.BaseChangeSecs
public import OAI.NumberTheory.Langlands.AG.PushScheme
public import OAI.NumberTheory.Langlands.AG.MorphismsBaseChange
import OAI.NumberTheory.Langlands.IsBCBasis

/-!
# Base-changing a basis of global sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

open _root_.CategoryTheory Module

variable {k l : Type} [CommRing k] [CommRing l] {X : Space k} [QcSepScheme X]

lemma exists_basis_baseChange {σ : k →+* l} (h : σ.Flat) {M : QC X} {ι : Type}
    (b : Basis ι k M.Sec) :
    ∃ b' : Basis ι l ((baseChange σ).obj M).Sec, ∀ i, b' i = (b i).baseChange σ := by
  obtain ⟨P⟩ := shortPresentation_of_qcqs ((isQuasiCompact_iff X).mpr QcSepScheme.compact)
    (QcSepScheme.sep X).quasiSeparated
  refine ⟨((isBC_baseChangeSecs σ h P M).basis (b.map (secsEquiv M).symm)).map
    (secsEquiv _), fun i => ?_⟩
  rw [Basis.map_apply, IsBC.basis_apply, Basis.map_apply, secsEquiv_baseChange,
    LinearEquiv.apply_symm_apply]

end OAI.NumberTheory.Langlands.AG.QC
