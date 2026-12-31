module

public import OAI.NumberTheory.Langlands.LocalBasis
public import OAI.NumberTheory.Langlands.AG.QC.Free
public import OAI.NumberTheory.Langlands.AG.QC.Surjective
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.QC.Move
import OAI.NumberTheory.Langlands.AG.SpaceNear

/-!
# Local triviality and free covers
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

open Space

variable {k : Type} [CommRing k] {X : Space k} {A B : CommAlgCat.{0} k}
  {E : QC X} {ι : Type} {n : ℕ}

lemma free_of_basis {x : X A} (b : Module.Basis ι A (E.obj x)) :
    Nonempty ((QC.pull (ofPoint x)).obj E ≅ free (Spec A) ι) :=
  ⟨(specEv A).preimageIso (((E.moveEquiv (X.map_id x)).trans b.repr).toModuleIso)⟩

lemma free_baseChange {x : X A} (h : Nonempty ((QC.pull (ofPoint x)).obj E ≅ free (Spec A) ι))
    (φ : A ⟶ B) :
    Nonempty ((QC.pull (ofPoint (X.map φ x))).obj E ≅ free (Spec B) ι) := by
  rw [ofPoint_map]
  exact ⟨(QC.pull (Spec.map φ)).mapIso h.some⟩

lemma IsBundle.local_free (h : E.IsBundle) (x : X A) :
    ZLocal A (fun {B} φ =>
      ∃ n, Nonempty ((QC.pull (ofPoint (X.map φ x))).obj E ≅ free (Spec B) (Fin n))) := by
  intro p
  obtain ⟨s,hs,⟨b⟩⟩ := h.basis_away x p
  apply Near.of_away hs
  intro B ψ
  rw [X.map_comp]
  exact ⟨_, free_baseChange (free_of_basis b) ψ⟩

lemma HasRank.local_free (h : E.HasRank n) (x : X A) :
    ZLocal A (fun {B} φ =>
      Nonempty ((QC.pull (ofPoint (X.map φ x))).obj E ≅ free (Spec B) (Fin n))) := by
  intro p
  obtain ⟨s,hs,⟨b⟩⟩ := h.basis_away x p
  apply Near.of_away hs
  intro B ψ
  rw [X.map_comp]
  exact free_baseChange (free_of_basis b) ψ

variable {M : QC (Spec A)}

private lemma free_quotient_of
    (q : (ι →₀ A) →ₗ[A] M.obj (𝟙 A)) (hq : Function.Surjective q) :
    ∃ f : free (Spec A) ι ⟶ M, Surjective f := by
  refine ⟨specHom q, ?_⟩
  intro B x m
  change m ∈ LinearMap.range ((specHom (M := free (Spec A) ι) q).appL x)
  induction m using (M.specMap_isBC x).inductionOn with
  | mem m =>
    obtain ⟨v,rfl⟩ := hq m
    exact ⟨_, specHom_specMap (M := free (Spec A) ι) (N := M) q x v⟩
  | add _ _ h h' => exact Submodule.add_mem _ h h'
  | smul _ _ h => exact Submodule.smul_mem _ _ h

lemma free_quotient (M : QC (Spec A)) :
    ∃ (ι : Type) (q : free (Spec A) ι ⟶ M), Surjective q := by
  refine ⟨M.obj (𝟙 A), free_quotient_of (Finsupp.linearCombination A id) ?_⟩
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination,
    Set.range_id, Submodule.span_univ]

lemma finite_free_quotient (h : M.IsFinite) :
    ∃ (n : ℕ) (q : free (Spec A) (Fin n) ⟶ M), Surjective q := by
  have := h (𝟙 A)
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := A) (M := M.obj (𝟙 A))
  refine ⟨n, free_quotient_of (Finsupp.linearCombination A v) ?_⟩
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, hv]

end QC
end OAI.NumberTheory.Langlands.AG
