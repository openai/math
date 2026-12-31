module

public import OAI.NumberTheory.Langlands.AG.QC.TensorExact
public import OAI.NumberTheory.Langlands.FiniteDesc
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.IsBCExact
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Descent of flatness, finite presentation, bundle and rank conditions
-/

open CategoryTheory TensorProduct
namespace OAI.NumberTheory.Langlands.AG
variable {k : Type} [CommRing k] {A : CommAlgCat.{0} k}

namespace FlatCover

variable (d : FlatCover A)
variable {M : Type} [AddCommGroup M] [Module A M]
variable {N : d.I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module (d.B i) (N i)]
variable {f : ∀ i, M →ₛₗ[((d.f i).hom : A →+* d.B i)] N i}
variable (hf : ∀ i, IsBC (f i))
include hf

public lemma flat_desc (h : ∀ i, Module.Flat (d.B i) (N i)) : Module.Flat A M := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro P Q _ _ _ _ g hg
  refine (injective_iff_map_eq_zero _).mpr fun x hx => (eq_zero_of_near (A := A)) fun p => ?_
  obtain ⟨i, q, rfl⟩ := d.cover p
  let := (d.f i).hom.toRingHom.toAlgebra
  have : Module.Flat A (d.B i) := RingHom.flat_algebraMap_iff.mp (d.flat i)
  have := h i
  have : Module.Flat (d.B i) (d.B i ⊗[A] M) :=
    .of_linearEquiv (IsBC.fromTensor (R := A) (S := d.B i) (hf i))
  have := Module.Flat.trans A (d.B i) (d.B i ⊗[A] M)
  refine (isBC_extendSL A (d.B i) _).nearZero (d.flat i) (.of_eq_zero q ?_)
  apply (TensorProduct.assoc A _ _ P).symm.injective
  apply Module.Flat.lTensor_preserves_injective_linearMap g hg
  rw [map_zero, map_zero, LinearMap.lTensor_tensor]
  simp [extendSL_apply, hx]

public lemma finitePresentation_desc (h : ∀ i, Module.FinitePresentation (d.B i) (N i)) :
    Module.FinitePresentation A M := by
  suffices ∀ {P : Type} [AddCommGroup P] [Module A P] [Module.FinitePresentation A P]
      (g : P →ₗ[A] M), Function.Surjective g → Module.FinitePresentation A M by
    have fin := d.finite_desc hf (fun i => by have := h i; infer_instance)
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' A M
    exact this g hg
  intro P _ _ _ g hg
  let inst (i) := (d.f i).hom.toRingHom.toAlgebra
  let j (i) := g.baseChange (d.B i)
  have e (i) (x) : extendSL A (d.B i) M (g x) = j i (extendSL A (d.B i) _ x) := by
    simp [extendSL_apply, j]
  let u (i) : g.ker →ₛₗ[(d.f i).hom.toRingHom] (j i).ker :=
    (extendSL A (d.B i) _).restrict fun x (hx : g x = 0) =>
      LinearMap.mem_ker.mpr (by rw [← e, hx, map_zero])
  have hu (i) : IsBC (u i) :=
    (isBC_extendSL A (d.B i) _).of_left_exact (isBC_extendSL A (d.B i) M)
      (d.flat i) g.exact_subtype_ker_map g.ker.subtype_injective
      (j i).exact_subtype_ker_map (j i).ker.subtype_injective (fun _ => rfl) (e i)
  refine Module.finitePresentation_of_surjective g hg
    (Module.Finite.iff_fg.mp (d.finite_desc hu ?_))
  intro i
  have := h i
  have := Module.FinitePresentation.of_equiv
    (IsBC.fromTensor (R := A) (S := d.B i) (hf i)).symm
  exact Module.Finite.iff_fg.mpr
    (Module.FinitePresentation.fg_ker (j i) (LinearMap.baseChange_surjective _ hg))

end FlatCover

open Space QC

namespace FpqcJoint
variable {ι : Type*} {X : Space k} {Y : ι → Space k} {f : ∀ i, Y i ⟶ X}
variable (h : FpqcJoint f) {M : QC X}
include h

public lemma isFlat (hf : ∀ i, ((pull (f i)).obj M).IsFlat) : M.IsFlat := by
  intro A x
  obtain ⟨d, hd⟩ := (h x).exists_cover
  apply d.flat_desc (fun i => M.isBC (d.f i) (x := x) rfl)
  intro i
  obtain ⟨j, y, e⟩ := hd i
  rw [← e]
  exact hf j y

public lemma isFP (hf : ∀ i, ((pull (f i)).obj M).IsFP) : M.IsFP := by
  intro A x
  obtain ⟨d, hd⟩ := (h x).exists_cover
  apply d.finitePresentation_desc (fun i => M.isBC (d.f i) (x := x) rfl)
  intro i
  obtain ⟨j, y, e⟩ := hd i
  rw [← e]
  exact hf j y

public lemma isBundle (hf : ∀ i, ((pull (f i)).obj M).IsBundle) : M.IsBundle := by
  intro A x
  have := h.isFlat (fun i => (hf i).isFlat) x
  have := h.isFP (fun i => (hf i).isFP) x
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

public lemma hasRank {n : ℕ} (hf : ∀ i, ((pull (f i)).obj M).HasRank n) :
    M.HasRank n := by
  rw [(h.isBundle (fun i => (hf i).isBundle)).hasRank_iff]
  intro x
  obtain ⟨i, y, rfl⟩ := h.pt x
  rw [← fiberRank_pull]
  exact (hf i).fiberRank y

end FpqcJoint

namespace QC

variable {X : Space k} [IsScheme X] {M : QC X}

public lemma isFlat_of_chart
    (h : ∀ ⦃A⦄ (x : X A), IsChart x → Module.Flat A (M.obj x)) :
    M.IsFlat := by
  apply Chart.joint.fpqc.isFlat
  intro c B φ
  let := φ.hom.toRingHom.toAlgebra
  have := h _ c.isChart
  exact Module.Flat.of_linearEquiv
    (IsBC.fromTensor (S := B) (M.isBC φ rfl)).symm

public lemma isFP_of_chart
    (h : ∀ ⦃A⦄ (x : X A), IsChart x → Module.FinitePresentation A (M.obj x)) :
    M.IsFP := by
  apply Chart.joint.fpqc.isFP
  intro c B φ
  let := φ.hom.toRingHom.toAlgebra
  have := h _ c.isChart
  exact Module.FinitePresentation.of_equiv
    (IsBC.fromTensor (S := B) (M.isBC φ rfl))

public lemma isBundle_of_chart
    (h : ∀ ⦃A⦄ (x : X A), IsChart x → FiniteProjective A (M.obj x)) :
    M.IsBundle := by
  apply Chart.joint.fpqc.isBundle
  intro c B φ
  exact (h _ c.isChart).baseChange (M.isBC φ rfl)

public lemma hasRank_of_chart {n : ℕ}
    (h : ∀ ⦃A⦄ (x : X A), IsChart x → Langlands.HasRank A (M.obj x) n) :
    M.HasRank n := by
  apply Chart.joint.fpqc.hasRank
  intro c B φ
  exact (h _ c.isChart).baseChange (M.isBC φ rfl)

end QC

end OAI.NumberTheory.Langlands.AG
