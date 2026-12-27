module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Rating
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P3.Vol

theorem counted_weight {C : Type*} [Category C] [Preadditive C] [CostCat C]
    {α : Type*} {X Y : α → C} (w : α → ℝ) (f : ∀ a, X a ⟶ Y a) :
    Counted (fun u x => Weight u (fun i => w (x i)) (fun i => f (x i))) where
  mono := ScaledWeight.mono
  tests := by
    refine ⟨fun n u x => ∀ h : ℝ, 1 ≤ h →
      ocost (f x) (w x + (2 + (|u| + h))^n) ≤ ENNReal.ofReal (Real.exp (-h)), ?_, ?_⟩
    · intro n m u v x hx nm uv h hh
      refine (ocost_mono _ ?_).trans (hx h hh)
      have : 0 ≤ h := by linarith
      refine add_le_add le_rfl ((pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (add_le_add uv (le_refl h))) n).trans ?_)
      exact pow_le_pow_right₀ (by linarith [abs_nonneg v]) nm
    · intro I u x
      rw [weight_iff]
      constructor
      · rintro ⟨P,hP⟩
        obtain ⟨n,hn⟩ := P.power
        refine ⟨n, fun i h hh => (ocost_mono _ ?_).trans (hP i h hh)⟩
        exact add_le_add le_rfl (hn _ (by linarith [abs_nonneg (u i)]))
      · rintro ⟨n,hn⟩
        exact ⟨(Growth.const 2 + Growth.id)^n, fun i h hh => by
          have : 0 ≤ |u i| + h := by linarith [abs_nonneg (u i)]
          simpa [this] using hn i h hh⟩

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
