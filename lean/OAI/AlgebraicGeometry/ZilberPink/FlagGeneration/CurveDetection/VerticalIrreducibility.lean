module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalMonodromy
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Irreducibility

/-!
# Consequences of full vertical monodromy
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Submodule

variable {n : Type} [DecidableEq n] [Fintype n] {T H : Hall} {f : Hom T H} {V : ArithmeticSystem 2 T n}

lemma FullVerticalSpan.irreducible (h : FullVerticalSpan f V) (x) (M : Submodule ℂ (n → ℂ))
    (m : ∀ p, FixedBase f.pt p → ∀ v ∈ M, loopMatrix V x p *ᵥ v ∈ M) :
    M = ⊥ ∨ M = ⊤ := by
  refine irreducible_span (fun p : {p // FixedBase f.pt p} => loopMatrix V x p.val) ?_
    M (fun p => m _ p.prop)
  refine top_unique ((h x).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨p,h,rfl⟩; exact ⟨⟨p,h⟩,rfl⟩

lemma FullVerticalSpan.scalar (h : FullVerticalSpan f V) (big : 2 ≤ Fintype.card n) (x v)
    (m : ∀ p, FixedBase f.pt p → loopMatrix V x p *ᵥ v ∈ ℂ ∙ v) : v = 0 := by
  have hv : v ∈ ℂ ∙ v := mem_span_singleton_self _
  rcases h.irreducible x (ℂ ∙ v) (by
    intro p k y hy
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
    rw [mulVec_smul]; exact smul_mem _ _ (m _ k)) with e|e
  · exact mem_bot _ |>.mp (e ▸ hv)
  · by_contra vn
    have d : Module.finrank ℂ (ℂ ∙ v) = 1 := finrank_span_singleton vn
    rw [e] at d
    simp at d
    omega

lemma FullVerticalSpan.noVerticalInvariants (h : FullVerticalSpan f V) (big : 2 ≤ Fintype.card n) : NoVerticalInvariants f V :=
  fun x v m => h.scalar big x v fun p k => by rw [m p k]; exact mem_span_singleton_self _
