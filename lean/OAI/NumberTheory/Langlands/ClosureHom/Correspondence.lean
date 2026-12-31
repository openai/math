module

public import OAI.NumberTheory.Langlands.ClosureHom.Factor
public import OAI.NumberTheory.Langlands.RingHom.Explicit
public import Mathlib.GroupTheory.Index
import OAI.NumberTheory.Langlands.RingHom.IsGalois.GalRestrict
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Finite Galois correspondence for closure maps

For a finite `ClosureHom` of perfect fields:
* index of the range on absolute Galois groups = degree;
* cosets identify with embeddings;
* normality detects Galois.

Every open subgroup occurs. See `Factor` for the criterion for one map to
factor through another.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ClosureHom

open Langlands

variable {K L : Type} [Field K] [Field L] (f : ClosureHom K L) (hf : f.base.Finite)

section Cosets

lemma mk_range_eq {σ τ : AbsGal K} :
    (σ : AbsGal K ⧸ f.range) = τ ↔ ∀ x, σ (f.emb hf x) = τ (f.emb hf x) := by
  rw [QuotientGroup.eq, f.mem_range_iff hf]
  refine forall_congr' fun x => ?_
  change σ.symm (τ _) = _ ↔ _
  rw [AlgEquiv.symm_apply_eq]
  exact eq_comm

/-- Embeddings of `L` over `K`. -/
abbrev Embeddings := {i : L →+* AlgClosure K // ∀ x, i (f.base x) = algebraMap K _ x}

variable [PerfectField K]

lemma exists_cosetEmbEquiv : ∃ e : (AbsGal K ⧸ f.range) ≃ f.Embeddings,
    ∀ (σ : AbsGal K) (x : L), (e σ).1 x = σ (f.emb hf x) := by
  let raw (σ : AbsGal K) : f.Embeddings := ⟨σ.toAlgHom.toRingHom.comp (f.emb hf), by
    intro x; change σ (f.emb hf (f.base x)) = _; rw [emb_base, σ.commutes]⟩
  have hraw (σ τ : AbsGal K) :
      raw σ = raw τ ↔ (σ : AbsGal K ⧸ f.range) = τ := by
    rw [f.mk_range_eq hf]
    exact ⟨fun h x => congrArg (fun i => i.1 x) h, fun h => Subtype.ext (RingHom.ext h)⟩
  let e : (AbsGal K ⧸ f.range) → f.Embeddings :=
    Quotient.lift raw fun _ _ h => (hraw _ _).mpr (Quotient.sound h)
  have he : Function.Bijective e := by
    constructor
    · intro σ τ
      induction σ, τ using Quotient.inductionOn₂ with
      | _ σ τ => exact (hraw σ τ).mp
    · intro i
      have hg : (algebraMap K (AlgClosure K)).IsGalois :=
        (RingHom.isGalois_algebraMap _ _).mpr inferInstance
      obtain ⟨s, hs⟩ := hg.exists_post f.base (f.emb hf) i.1
        (RingHom.ext (f.emb_base hf)) (RingHom.ext i.property)
      exact ⟨↑(RingHom.galEquiv _ _ s : AbsGal K), Subtype.ext (RingHom.ext hs)⟩
  exact ⟨Equiv.ofBijective e he, fun _ _ => rfl⟩

/-- Cosets of the image correspond to embeddings via the chosen realization. -/
def cosetEmbEquiv (hf : f.base.Finite) : (AbsGal K ⧸ f.range) ≃ f.Embeddings :=
  (f.exists_cosetEmbEquiv hf).choose

lemma cosetEmbEquiv_apply (σ : AbsGal K) (x) :
    (f.cosetEmbEquiv hf σ).1 x = σ (f.emb hf x) :=
  (f.exists_cosetEmbEquiv hf).choose_spec ..

include hf in
lemma index_range : f.range.index = f.base.degree := by
  let := f.base.toAlgebra
  have : Module.Finite K L := hf
  let e : f.Embeddings ≃ (L →ₐ[K] AlgClosure K) := {
    toFun i := { i.1 with commutes' := i.2 }
    invFun i := ⟨i.toRingHom, i.commutes⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact (Nat.card_congr ((f.cosetEmbEquiv hf).trans e)).trans
    (AlgHom.natCard_of_splits K L (AlgClosure K) (fun _ => IsAlgClosed.splits _))

end Cosets

variable [PerfectField K]

include hf in
lemma normal_range_iff : f.range.Normal ↔ f.base.IsGalois := by
  rw [← f.fixingSubgroup_image hf, InfiniteGalois.normal_iff_isGalois]
  let := f.base.toAlgebra
  change _ ↔ IsGalois K L
  exact ⟨fun _ => IsGalois.of_algEquiv (f.imageEquiv hf).symm,
    fun _ => IsGalois.of_algEquiv (f.imageEquiv hf)⟩

lemma exists_range (U : OpenSubgroup (AbsGal K)) :
    ∃ (L : Type) (_ : Field L) (f : ClosureHom K L), f.base.Finite ∧ f.range = U := by
  let E := IntermediateField.fixedField U.toSubgroup
  have he : E.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, U.isClosed⟩
  have : FiniteDimensional K E := by
    rw [← InfiniteGalois.isOpen_iff_finite, he]
    exact U.isOpen
  let g := ofEmb (algebraMap K E) E.val.toRingHom E.val.commutes
  have hg : g.base.Finite := by
    change (algebraMap K E).Finite
    exact RingHom.finite_algebraMap.mpr inferInstance
  refine ⟨E, inferInstance, g, hg, ?_⟩
  have hgem : g.emb hg = E.val.toRingHom := ofEmb_emb ..
  apply Subgroup.ext
  intro σ
  rw [g.mem_range_iff hg, ← he, E.mem_fixingSubgroup_iff, hgem]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h _ x.property⟩

end OAI.NumberTheory.Langlands.ClosureHom
