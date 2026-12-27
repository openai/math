module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Family
public import Mathlib.Basic.Real.Basic

/-!
# Bounds for little matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

namespace Mat
variable {I J : Type} {R : Type} [CommRing R] {A B : Shape I} {x : Mat A B R}

theorem Single.pull (σ : J → I) (h : x.Single) : (x.pull σ).Single := fun _ => h _

theorem Little.pull (σ : J → I) (h : x.Little) : (x.pull σ).Little := by
  induction h with
  | single hx => exact .single (hx.pull _)
  | zero => exact .zero
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | neg _ h => exact h.neg

/-- An absolute column sum bound. -/
theorem Little.bound (h : x.Little) :
    ∃ M : ℝ, ∀ v : R → ℝ, v 0 = 0 → v 1 = 1 → (∀ r, v (-r) = v r) →
      (∀ r s, v (r+s) ≤ v r + v s) → ∀ i b, ∑ a, v (x i a b) ≤ M := by
  classical
  induction h with
  | single hx =>
    refine ⟨1, fun v z one _ _ i b => ?_⟩
    rcases hx i b with hz | ⟨t,ht⟩
    · simp [hz,z]
    · simp [ht,apply_ite v,z,one]
  | zero => exact ⟨0, fun _ z _ _ _ _ _ => by simp [z]⟩
  | neg _ ih =>
    obtain ⟨M,h⟩ := ih
    exact ⟨M, fun v z o n a i b => by simpa [neg_apply,n] using h v z o n a i b⟩

  | add _ _ ih jh =>
    obtain ⟨M,h⟩ := ih
    obtain ⟨N,k⟩ := jh
    refine ⟨M+N, fun v z o n a i b => le_trans ?_ (add_le_add (h v z o n a i b) (k v z o n a i b))⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => a _ _

/-- The range is finite. -/
theorem Little.finite (h : x.Little) :
    ∃ s : Finset R, ∀ i a b, x i a b ∈ s := by
  classical
  induction h with
  | single hx =>
    refine ⟨{0,1}, fun i a b => ?_⟩
    rcases hx i b with hz | ⟨t,ht⟩
    · simp [hz]
    · by_cases h : t = a <;> simp [ht,h]
  | zero => exact ⟨{0}, by simp⟩
  | neg _ ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨s.image (-·), fun i a b => Finset.mem_image_of_mem _ (h i a b)⟩
  | add _ _ ih jh =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨t,k⟩ := jh
    exact ⟨(s ×ˢ t).image (fun p => p.1+p.2), fun i a b =>
      Finset.mem_image_of_mem _ (Finset.mk_mem_product (h i a b) (k i a b))⟩

end Mat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
