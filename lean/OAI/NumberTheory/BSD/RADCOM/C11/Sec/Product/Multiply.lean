module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Curve.Model
import OAI.NumberTheory.BSD.RADCOM.Cat.End
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Hom

/-!
# Product of sections

Binary grid product. Tensor sections in the factors and multiply into
sections for the joint system, with exact compatibility of evaluation.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open C11EC AG AG.Space Sheet Sheet.Ob Sheet.Ob.Hom

variable {C : Sheet} [C.Tensor] {V₁ V₂ V : C.Ob}

section
variable {K W₁ W₂ T : Type} [Field K] [C.Linear K]
  {s₁ : SectCode V₁ T} {B₁ : (W₁ → K) →ₐ[K] V₁.End}
  {s₂ : SectCode V₂ T} {B₂ : (W₂ → K) →ₐ[K] V₂.End}

/-- Solve on pairs of generators, then recombine. -/
private lemma lift_two {ρ₁ ρ₂ D₁ D₂}
    (h₁ : s₁.IsModel B₁ ρ₁ D₁) (h₂ : s₂.IsModel B₂ ρ₂ D₂)
    (s : SectCode V T) (d : T → (s₁.obj * s₂.obj).Hom V)
    (h : ∀ u₁, (∀ w, u₁ w ∈ D₁ w) → ∀ g₁, s₁.Gen B₁ ρ₁ u₁ g₁ →
      ∀ u₂, (∀ w, u₂ w ∈ D₂ w) → ∀ g₂, s₂.Gen B₂ ρ₂ u₂ g₂ →
        ∃ a, ∀ t, s.eval t ⊚ₜ a = d t ⊚ₜ g₁.tensor g₂) :
    ∃ a, ∀ t, s.eval t ⊚ₜ a = d t := by
  obtain ⟨I, _, u, g, p, hu, hg, e₁⟩ := h₁.span
  obtain ⟨J, _, v, k, q, hv, hk, e₂⟩ := h₂.span
  choose a ha using fun i j ↦ h _ (hu i) _ (hg i) _ (hv j) _ (hk j)
  refine ⟨∑ i, ∑ j, a i j ⊚ₜ (p i).tensor (q j), fun t ↦ ?_⟩
  rw [← comp_one (d t), ← one_tensor_one, ← e₁, ← e₂]
  rw [sum_tensor]
  simp only [comp_finset_sum, tensor_sum, ← tensor_comp_tensor, ← comp_assoc, ha]

end

namespace Grid.IsProd
variable [C.Linear KB]
  {I₁ I₂ I Λ₁ Λ₂ Λ : Type} [Fintype I₁] [Fintype I₂] [Fintype I]
  {g₁ : Grid V₁ I₁ Λ₁} {g₂ : Grid V₂ I₂ Λ₂} {g : Grid V I Λ}
  {e : I₁ ⊕ I₂ ≃ I} {l : Λ ≃ Λ₁ × Λ₂} {f : C.Arr}
  (hg : g.IsProd g₁ g₂ e l f)
  {A₁ : Atlas I₁ Λ₁} {A₂ : Atlas I₂ Λ₂} {A : Atlas I Λ}
  (hA : A = A₁.prod A₂ e l)
  (x : I → ℤ)

local notation "x₁" => (x ∘ e ∘ Sum.inl)
local notation "x₂" => (x ∘ e ∘ Sum.inr)

local notation "p₁" => (fun w : GridBase I Λ ↦ (Prod.fst (l (Prod.fst w)), Prod.snd w ∘ e ∘ Sum.inl))
local notation "p₂" => (fun w : GridBase I Λ ↦ (Prod.snd (l (Prod.fst w)), Prod.snd w ∘ e ∘ Sum.inr))

include hA in
private lemma curveLine_eq (H K) (w : GridBase I Λ) :
    A.curveLine x 0 (H + K) w =
      A₁.curveLine x₁ 0 H (p₁ w) + A₂.curveLine x₂ 0 K (p₂ w) := by
  simp only [hA, Atlas.curveLine, add_zero, Atlas.prod_L, Line.pull_add,
    ← Line.pull_comp, path_rename]
  abel

variable {H K : Line M}

include hg hA
variable [Finite Λ₁] [Finite Λ₂] [Finite Λ] [C.Reg] [CodeFacts]

lemma multiply {h k} (hH : IsTwist H h) (hK : IsTwist K k) :
    let s₁ := g₁.curve A₁ x₁ 0 H
    let s₂ := g₂.curve A₂ x₂ 0 K
    let s := g.curve A x 0 (H + K)
    ∃ a, (a :ₒ s₁.obj * s₂.obj ⟶ s.obj) ∧
      ∀ t, s.ev t ⊚ a = f ⊚ (s₁.ev t * s₂.ev t) := by
  intro s₁ s₂ s
  let F : (V₁ * V₂).Hom V := ⟨f,hg.on⟩
  refine Exists.elim (lift_two (g₁.curve_model A₁ x₁ 0 hH) (g₂.curve_model A₂ x₂ 0 hK)
    s (fun t ↦ F ⊚ₜ (s₁.eval t).tensor (s₂.eval t)) ?_)
    (fun a ha ↦ ⟨a.arr, a.on, fun t ↦ congrArg arr (ha t)⟩)
  intro u hu d hd v hv d' hd'
  obtain ⟨r,hr⟩ := (g.curve_model A x 0 (hH.add hK)).generate
    (fun w ↦ u (p₁ w) * v (p₂ w)) (by
      intro w; rw [Atlas.curveCode, curveLine_eq hA]; exact code_mul (hu _) (hv _))
  refine ⟨r ⊚ₜ F, fun t ↦ ?_⟩
  have hσ : g.curveReturn x 0 t ⊚ₜ F =
      F ⊚ₜ (g₁.curveReturn x₁ 0 t).tensor (g₂.curveReturn x₂ 0 t) :=
    Ob.Hom.ext (hg.σ _)
  have hB : g.B (fun w ↦ (u (p₁ w) * v (p₂ w)) t) ⊚ₜ F =
      F ⊚ₜ (g₁.B (fun w ↦ u w t)).tensor (g₂.B (fun w ↦ v w t)) :=
    Ob.Hom.ext (hg.B (fun w ↦ u w t) (fun w ↦ v w t))
  unfold s s₁ s₂
  rw [← comp_assoc, hr t, mul_def, comp_assoc, hB, ← comp_assoc, hσ,
    comp_assoc, comp_assoc, tensor_comp_tensor, tensor_comp_tensor, hd t, hd' t]
  rfl

end Grid.IsProd
end OAI.NumberTheory.BSD.RADCOM.C11
