module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Guarded reconstruction

A guarded transition gives reconstruction after paying for the guard.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {s t : Square C}
  {f : s ⟶ t} {Z : C}

@[reassoc (attr := simp)]
lemma k_ι (s : Square C) : k s ≫ kernel.ι _ = kernel.ι _ ≫ s.f₁₃ :=
  kernel.lift_ι ..

@[reassoc (attr := simp)]
lemma top_ι (f : s ⟶ t) : top f ≫ kernel.ι _ = kernel.ι _ ≫ f.τ₁ :=
  kernel.lift_ι ..

@[reassoc (attr := simp)]
lemma bot_ι (f : s ⟶ t) : bot f ≫ kernel.ι _ = kernel.ι _ ≫ f.τ₃ :=
  kernel.lift_ι ..

lemma kill (h : Guard f) (a : Z ⟶ s.X₁) (h₂ : a ≫ s.f₁₂ = 0)
    (h₃ : a ≫ s.f₁₃ = 0) : a ≫ f.τ₁ = 0 := by
  have hk : kernel.lift _ a h₂ ≫ k s = 0 := by
    rw [← cancel_mono (kernel.ι _), Category.assoc, k_ι, kernel.lift_ι_assoc,
        h₃, zero_comp]
  simpa using
    (kernel.lift _ _ hk) ≫= h.left =≫ kernel.ι _

lemma lift_up_to_refinements (h : Guard f) (epi : Epi s.f₁₂)
    (b : Z ⟶ s.X₂) (c : Z ⟶ s.X₃)
    (w : b ≫ s.f₂₄ = c ≫ s.f₃₄) :
    ∃ (T : C) (π : T ⟶ Z) (_ : Epi π) (a : T ⟶ t.X₁),
      a ≫ t.f₁₂ = π ≫ b ≫ f.τ₂ ∧ a ≫ t.f₁₃ = π ≫ c ≫ f.τ₃ := by
  obtain ⟨W, p, _, x, hx⟩ := surjective_up_to_refinements_of_epi s.f₁₂ b
  let y := kernel.lift s.f₃₄ (p ≫ c - x ≫ s.f₁₃) (by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, ← w, ← s.fac,
      ← Category.assoc, hx, Category.assoc, sub_self])
  have z : (y ≫ bot f) ≫ cokernel.π (k t) = 0 := by rw [Category.assoc, h.right, comp_zero]
  obtain ⟨T, q, _, u, hu⟩ :=
    (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
      (cokernelIsCokernel (k t)) _).mp z
  refine ⟨T, q ≫ p, inferInstance, u ≫ kernel.ι _ + q ≫ x ≫ f.τ₁, ?_, ?_⟩
  · simpa using congrArg (q ≫ ·) (hx.symm =≫ f.τ₂)
  · simp only [Preadditive.add_comp, Category.assoc, ← f.comm₁₃, ← k_ι]
    rw [← Category.assoc, ← hu]
    simp [y]

/-- Reconstruction paying a guard, for separated target square. -/
lemma lift (h : Guard f) (epi : Epi s.f₁₂)
    (mono : ∀ ⦃W : C⦄ (a : W ⟶ t.X₁), a ≫ t.f₁₂ = 0 → a ≫ t.f₁₃ = 0 → a = 0)
    (b : Z ⟶ s.X₂) (c : Z ⟶ s.X₃)
    (w : b ≫ s.f₂₄ = c ≫ s.f₃₄) :
    ∃ a : Z ⟶ t.X₁, a ≫ t.f₁₂ = b ≫ f.τ₂ ∧ a ≫ t.f₁₃ = c ≫ f.τ₃ := by
  obtain ⟨T, π, _, x, h₂, h₃⟩ := h.lift_up_to_refinements epi b c w
  have v : kernel.ι π ≫ x = 0 :=
    mono _ (by simp [h₂]) (by simp [h₃])
  exact ⟨Abelian.epiDesc π x v,
    by rwa [← cancel_epi π, ← Category.assoc, Abelian.comp_epiDesc],
    by rwa [← cancel_epi π, ← Category.assoc, Abelian.comp_epiDesc]⟩

lemma pullback (h : Guard (𝟙 s)) (epi : Epi s.f₁₂) : s.IsPullback := by
  have m : ∀ ⦃W : C⦄ (a : W ⟶ s.X₁), a ≫ s.f₁₂ = 0 → a ≫ s.f₁₃ = 0 → a = 0 :=
    fun _ a h₂ h₃ => by simpa using h.kill a h₂ h₃
  refine IsPullback.mk' s.fac (fun _ _ _ x y => sub_eq_zero.mp (m _ (by simp [x]) (by simp [y]))) ?_
  intro _ b c w
  simpa using h.lift epi m b c w

lemma of_refine
    (kill : ∀ ⦃Z : C⦄ (a : Z ⟶ s.X₁), a ≫ s.f₁₂ = 0 → a ≫ s.f₁₃ = 0 → a ≫ f.τ₁ = 0)
    (lift : ∀ ⦃Z : C⦄ (b : Z ⟶ s.X₂) (c : Z ⟶ s.X₃),
      b ≫ s.f₂₄ = c ≫ s.f₃₄ →
      ∃ (T : C) (π : T ⟶ Z) (_ : Epi π) (a : T ⟶ t.X₁),
        a ≫ t.f₁₂ = π ≫ b ≫ f.τ₂ ∧ a ≫ t.f₁₃ = π ≫ c ≫ f.τ₃) :
    Guard f where
  left := by
    rw [← cancel_mono (kernel.ι _), Category.assoc, top_ι, zero_comp, ← Category.assoc]
    exact kill _ (by simp) (by rw [Category.assoc, ← k_ι, kernel.condition_assoc, zero_comp])
  right := by
    obtain ⟨T, π, _, a, ha, fa⟩ := lift 0 (kernel.ι s.f₃₄) (by simp)
    simp only [zero_comp, comp_zero] at ha
    have l : π ≫ bot f = kernel.lift _ a ha ≫ k t := by
      rw [← cancel_mono (kernel.ι _)]
      simpa using fa.symm
    rw [← cancel_epi π, ← Category.assoc, l, Category.assoc, cokernel.condition, comp_zero, comp_zero]

lemma of_pullback (h : s.IsPullback) : Guard (𝟙 s) := by
  change IsPullback _ _ _ _ at h
  apply of_refine
  · intro Z a h₂ h₃
    have : a = 0 := h.hom_ext (by simp [h₂]) (by simp [h₃])
    simp [this]
  · intro Z b c w
    exact ⟨Z, 𝟙 Z, inferInstance, by simpa using h.exists_lift b c w⟩

lemma of_pullback_source (h : s.IsPullback) : Guard f := by
  simpa using (of_pullback h).post f

lemma of_pullback_target (h : t.IsPullback) : Guard f := by
  simpa using (of_pullback h).pre f

lemma id_of_isIso_target (h : Guard f) (hf : IsIso f) : Guard (𝟙 t) := by
  simpa using h.pre (inv f)

lemma id_of_isIso_source (h : Guard f) (hf : IsIso f) : Guard (𝟙 s) := by
  simpa using h.post (inv f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard
