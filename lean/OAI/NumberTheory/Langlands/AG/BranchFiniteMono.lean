module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.AG.MorphismsFpqc
import Mathlib.Algebra.Algebra.Epi

/-!
# Finite monomorphisms are closed immersions
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k}

open scoped TensorProduct

lemma finiteMonoClosed
    {f : X ⟶ Y} (hf : FiniteMap f) (m : Mono f) : ClosedImm f := by
  refine ⟨hf.affine, ?_⟩
  intro A B φ i j sq
  let := φ.hom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun _ => (φ.hom.commutes _).symm
  have : Module.Finite A B := hf.ring sq
  change Function.Surjective (algebraMap A B)
  rw [← Algebra.isEpi_iff_surjective_algebraMap_of_finite, Algebra.isEpi_iff_forall_one_tmul_eq]
  let T := B ⊗[A] B
  have eq (l r : B →ₐ[A] T) : l = r := by
    have e : CommAlgCat.ofHom (l.restrictScalars k) = CommAlgCat.ofHom (r.restrictScalars k) :=
      (Space.mono_iff_injective _).mp (BaseStable.base (P := Mono) m sq) _ (ConcreteCategory.hom_ext _ _
        (fun a => (l.commutes a).trans (r.commutes a).symm))
    exact AlgHom.ext (ConcreteCategory.congr_hom e)
  exact DFunLike.congr_fun (eq Algebra.TensorProduct.includeRight Algebra.TensorProduct.includeLeft)

end OAI.NumberTheory.Langlands.AG
