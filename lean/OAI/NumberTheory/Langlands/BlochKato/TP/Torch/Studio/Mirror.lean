module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Raw
import OAI.NumberTheory.Langlands.GField.Restrict
import Mathlib.RingTheory.Trace.Basic

/-!
# Galois trace coordinates for field transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open MPoly

def Still (F : GField) (σ : AbsGal ℚ) : Prop := ∀ ⦃x⦄, x ∈ F.subfield → σ x = x

/-- Dual bases and Galois lifts. -/
structure Mirror (F E : GField) where
  incl : F ≤ E
  n : ℕ
  deg : F.d * n = E.d
  b : Fin n → K
  c : Fin n → K
  ok (i) : b i ∈ E.subfield
  nz (i) : b i ≠ 0
  ok' (i) : c i ∈ E.subfield
  J : Type
  [finite : Fintype J]
  g : J → AbsGal ℚ
  fixed (j) : Still F (g j)
  lower ⦃x⦄ : x ∈ E.subfield → ∑ j, g j x ∈ F.subfield
  dual (i k) : (∑ j, g j (c i * b k)) = if i = k then 1 else 0
  expand ⦃x⦄ : x ∈ E.subfield → ∑ i, b i * (∑ j, g j (c i * x)) = x

attribute [instance] Mirror.finite

variable {F E : GField}

lemma exists_mirror (h : F ≤ E) : Nonempty (Mirror F E) := by
  let := (GField.incl h).toAlgebra
  have : IsGalois F E := IsGalois.tower_top_of_isGalois ℚ F E
  have inc (x : F) : E.emb (algebraMap F E x) = F.emb x := GField.emb_incl h x
  choose σ hσ using fun j : Gal(E/F) => E.surjective_proj (j.restrictScalars ℚ)
  have conj (j) (x : E) : σ j (E.emb x) = E.emb (j x) := by
    rw [← E.emb_proj, hσ]; rfl
  have tr (x : E) : ∑ j, σ j (E.emb x) = F.emb (Algebra.trace F E x) := by
    rw [← inc, trace_eq_sum_automorphisms, map_sum]
    exact Finset.sum_congr rfl (fun _ _ => conj ..)
  let c := Module.finBasis F E
  refine ⟨⟨h, _, Module.finrank_mul_finrank ℚ F E, fun i => E.emb (c.traceDual i),
    fun i => E.emb (c i), fun _ => E.emb_mem_subfield _, fun i =>
      (map_ne_zero E.emb).mpr (c.traceDual.ne_zero i),
    fun _ => E.emb_mem_subfield _, _, σ, ?_, ?_, ?_, ?_⟩⟩
  · intro j x hx
    obtain ⟨x,rfl⟩ := LField.mem_subfield.mp hx
    rw [← inc, conj, j.commutes]
  · intro x hx
    obtain ⟨x,rfl⟩ := LField.mem_subfield.mp hx
    rw [tr]
    exact F.emb_mem_subfield _
  · intro i k
    rw [← map_mul, tr, c.trace_mul_traceDual, apply_ite F.emb, map_one, map_zero]
  · intro x hx
    obtain ⟨x,rfl⟩ := LField.mem_subfield.mp hx
    refine Eq.trans ?_ (congrArg E.emb (c.traceDual.sum_repr x))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_mul, tr, Algebra.smul_def, map_mul E.emb, inc, c.traceDual_repr_apply,
      Algebra.traceForm_apply, mul_comm x, mul_comm]

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
