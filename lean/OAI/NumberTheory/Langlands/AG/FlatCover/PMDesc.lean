module

public import OAI.NumberTheory.Langlands.AG.BundleDesc
public import OAI.NumberTheory.Langlands.Span

/-!
# Flat descent of finite projective dimension
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open TensorProduct

namespace FlatCover
variable {k : Type} [CommRing k] {A : CommAlgCat.{0} k} (d : FlatCover A)
variable {M : Type} [AddCommGroup M] [Module A M]
variable {N : d.I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module (d.B i) (N i)]
variable {f : ∀ i, M →ₛₗ[((d.f i).hom : A →+* d.B i)] N i}
variable (hf : ∀ i, IsBC (f i))
include hf

lemma finiteProjective_desc (h : ∀ i, FiniteProjective (d.B i) (N i)) : FiniteProjective A M := by
  have := d.flat_desc hf (fun i => by cases h i; infer_instance)
  have := d.finitePresentation_desc hf (fun i =>
    (PerfLength.zero_iff.mpr (h i)).finitePresentation)
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

lemma perfLength_desc {n : ℕ} (h : ∀ i, PerfLength (d.B i) n (N i)) : PerfLength A n M := by
  let inst (i) := (d.f i).hom.toRingHom.toAlgebra
  have flats (i) : Module.Flat A (d.B i) := RingHom.flat_algebraMap_iff.mp (d.flat i)
  refine PerfLength.descend (S := fun i => d.B i)
    (fun P _ _ => d.finiteProjective_desc fun i => isBC_extendSL A (d.B i) P)
    (fun P _ _ => d.finite_desc fun i => isBC_extendSL A (d.B i) P)
    (fun i => (h i).congr (IsBC.fromTensor (hf i)).symm)

end FlatCover
end OAI.NumberTheory.Langlands.AG
