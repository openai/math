module

public import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import Mathlib.FieldTheory.Normal.Closure

/-!
# Splitting an extension by base change
-/

public section

namespace OAI.NumberTheory.Langlands.ClosureHom

open Langlands

variable {K L M : Type} [Field K] [Field L] [Field M] [PerfectField K]

/-- If base change to `M` splits the extension (as witnessed by an
exhaustive family of embeddings), there are compatible coset representatives
for the image of `galMap`, with conjugations given by the family. -/
theorem exists_split_reps
    (f : ClosureHom K L) (g : ClosureHom K M) (hf : f.base.Finite)
    {ι : Type*} (t : ι → ClosureHom L M)
    (ht : ∀ i, (t i).base.comp f.base = g.base)
    (hi : Function.Injective (fun i => (t i).base))
    (hc : Nat.card ι = f.base.degree) :
    ∃ r : ι → AbsGal K,
      Function.Bijective (fun i => (r i : AbsGal K ⧸ f.range)) ∧
      (∀ i x, g.galMap x * r i = r i * f.galMap ((t i).galMap x)) ∧
      (∀ i, g.comp (auto (r i)) = (t i).comp f) := by
  choose r hr using fun i => g.exists_auto ((t i).comp f) (ht i).symm
  refine ⟨r, ?_, ?_, hr⟩
  · have : f.range.FiniteIndex :=
      Subgroup.finiteIndex_of_finite_quotient (H := (f.openRange hf).toSubgroup)
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, hc.trans (f.index_range hf).symm⟩
    intro i j h
    apply hi
    ext x
    apply (algebraMap M (AlgClosure M)).injective
    have h' : (g.comp (auto (r i))).bar (f.emb hf x) = (g.comp (auto (r j))).bar (f.emb hf x) :=
      congrArg g.bar ((f.mk_range_eq hf).mp h x)
    simpa only [hr, comp_bar, RingHom.comp_apply, bar_emb, commutes] using h'
  · intro i x
    rw [← comp_galMap_apply, ← hr, comp_galMap_apply, auto_galMap_apply]
    group

/-- A finite splitting field, with the family of embeddings
indexed by extensions into the ambient algebraically closed field. -/
theorem exists_splitting
    (f : ClosureHom K L) (hf : f.base.Finite)
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] :
    let I := {σ : L →+* Ω // σ.comp f.base = algebraMap K Ω}
    ∃ (M : IntermediateField K Ω) (t : I → ClosureHom L M),
      FiniteDimensional K M ∧
      (∀ i, (t i).base.comp f.base = algebraMap K M) ∧
      Function.Injective (fun i => (t i).base) ∧
      Nat.card I = f.base.degree ∧
      Finite I ∧ Nonempty I ∧
      (∀ i, (algebraMap M Ω).comp (t i).base = i.1) := by
  intro I
  let := f.base.toAlgebra
  have : FiniteDimensional K L := hf
  let e : I ≃ (L →ₐ[K] Ω) := {
    toFun i := { i.1 with commutes' := fun x => RingHom.ext_iff.mp i.2 x }
    invFun σ := ⟨σ.toRingHom, RingHom.ext σ.commutes⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  let M := IntermediateField.normalClosure K L Ω
  let t (i : I) : L →ₐ[K] M :=
    (e i).codRestrict _ fun x => (e i).fieldRange_le_normalClosure ⟨x,rfl⟩
  refine ⟨M, fun i => of (t i).toRingHom, inferInstance, fun i => RingHom.ext (t i).commutes,
    ?_, ?_, Finite.of_equiv _ e.symm, ⟨e.symm IsAlgClosed.lift⟩, fun _ => rfl⟩
  · intro i j h
    exact Subtype.ext (congrArg ((algebraMap M Ω).comp ·) h)
  · exact (Nat.card_congr e).trans
      (AlgHom.natCard_of_splits K L Ω (fun _ => IsAlgClosed.splits _))

end OAI.NumberTheory.Langlands.ClosureHom
