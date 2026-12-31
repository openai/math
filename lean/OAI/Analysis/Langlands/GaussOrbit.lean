module

public import OAI.Analysis.Langlands.GaussDefs
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# Gaussian-polynomials are finite under isometries
-/

public section

namespace OAI.Analysis.Langlands

open scoped Real SchwartzMap

section algebra

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

lemma IsRealPoly.fg_span_orbit {p : E → ℂ} (hp : IsRealPoly p)
    {ι : Type*} (g : ι → F →ₗ[ℝ] E) :
    (Submodule.span ℂ (Set.range fun i => p ∘ g i)).FG := by
  have mem (r : E → ℂ) (i : ι) :
      r ∘ g i ∈ Submodule.span ℂ (Set.range fun j => r ∘ g j) :=
    Submodule.subset_span ⟨i, rfl⟩
  induction hp using Algebra.adjoin_induction with
  | mem _ hr =>
    obtain ⟨L, rfl⟩ := hr
    let j : (F →ₗ[ℝ] ℂ) →ₗ[ℂ] (F → ℂ) := ⟨⟨fun L => L, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have : Module.Finite ℂ (F →ₗ[ℝ] ℂ) := .of_restrictScalars_finite ℝ _ _
    have hj : j.range.FG := Module.Finite.iff_fg.mp inferInstance
    refine hj.of_le (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨L.comp (g i), rfl⟩
  | algebraMap c =>
    refine (Submodule.fg_span_singleton (fun _ : F => c)).of_le (Submodule.span_mono ?_)
    rintro _ ⟨_, rfl⟩
    rfl
  | add x y _ _ ix iy =>
    refine (ix.sup iy).of_le (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact Submodule.add_mem_sup (mem x i) (mem y i)
  | mul x y _ _ ix iy =>
    refine (ix.mul iy).of_le (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact Submodule.mul_mem_mul (mem x i) (mem y i)

end algebra

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {q : E → ℝ} {f : 𝓢(E, ℂ)}

/-- Gaussian-polynomials are finite under linear maps preserving the form. -/
lemma gauss_fg_span_orbit (hf : f ∈ gaussSubmodule q)
    (g : ι → E →ₗ[ℝ] E) (hg : ∀ i x, q (g i x) = q x) :
    (Submodule.span ℂ (Set.range fun i => ⇑f ∘ g i)).FG := by
  obtain ⟨p, hp, hf⟩ := hf
  let a (x : E) : ℂ := (Real.exp (-π * q x) : ℂ)
  refine ((hp.fg_span_orbit g).mul (Submodule.fg_span_singleton a)).of_le
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  have h : ⇑f ∘ g i = (p ∘ g i) * a := funext fun x => by simp [hf, hg, a]
  dsimp only
  rw [h]
  exact Submodule.mul_mem_mul (Submodule.subset_span ⟨i, rfl⟩) (Submodule.mem_span_singleton_self _)

lemma gauss_fg_span_range (hf : f ∈ gaussSubmodule q)
    (g : ι → E →ₗ[ℝ] E) (hg : ∀ i x, q (g i x) = q x)
    {S : ι → 𝓢(E, ℂ)} (hS : ∀ i x, S i x = f (g i x)) :
    (Submodule.span ℂ (Set.range S)).FG := by
  let j : 𝓢(E, ℂ) →ₗ[ℂ] (E → ℂ) := ⟨⟨fun f => f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  apply Submodule.fg_of_fg_map_injective j DFunLike.coe_injective
  have h : j ∘ S = fun i => ⇑f ∘ g i := funext fun i => funext (hS i)
  rw [Submodule.map_span, ← Set.range_comp, h]
  exact gauss_fg_span_orbit hf g hg

end OAI.Analysis.Langlands
