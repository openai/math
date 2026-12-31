module

public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.Partition
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Finite sheet lemma
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

set_option autoImplicit false
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}

namespace OpenPartition

variable {I : Type*} [Finite I] {s : I → (Spec A ⟶ X)} [Zariski X]

lemma sheeted (h : OpenPartition s) (f : X ⟶ Spec A) (hf : ∀ i, s i ≫ f = 𝟙 _) :
    FiniteMap f ∧ Etale f := by
  suffices FiniteMap f by
    refine ⟨this, Locally.of_local this.affine.representable (fun p => ?_)⟩
    obtain ⟨i,hi⟩ := h.cover p
    exact ⟨_,_, h.openImm i, hi, by rw [hf]; exact (OpenImm.of_isIso _).etale⟩

  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin I
  let B := fun _ : Fin n => A
  let r : A ⟶ piAlg B := CommAlgCat.ofHom (AlgHom.pi fun _ => AlgHom.id ..)
  have hr : FiniteMap (Spec.map r) :=
    (finiteMap_spec _).mpr (RingHom.finite_algebraMap (A := A) (B := Fin n → A) |>.mpr
      inferInstance)

  have hn : OpenPartition (fun i => s (e.symm i)) := {
    openImm _ := h.openImm _
    cover x := by obtain ⟨i,hi⟩ := h.cover x; exact ⟨e i, by simpa⟩
    uniq eq := e.symm.injective (h.uniq eq) }
  obtain ⟨a,ha⟩ := hn.iso (specPi B)
  have k : f = a.hom ≫ Spec.map r := hn.joint.hom_ext (fun i => by
    rw [hf, ← Category.assoc, ha]
    rfl)
  rw [k]
  exact (FiniteMap.of_isIso _).comp hr

end OpenPartition
end OAI.NumberTheory.Langlands.AG
