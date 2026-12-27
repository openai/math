module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Frac
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.PhaseDefs

/-!
# The compact frame phase test on Pads
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace World.Pad

open _root_.Matrix Matrix _root_.Filter Filter

variable {S : World} {α : Type} [Fintype α] [DecidableEq α]

def Passes (A : S.Pad .unit α) (q : (α → ℝ) →ₗ[ℝ] ℂ) (K : Set (Matrix α α ℝ)) (r B : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ g ∈ K,
    let y := (A.act g).view (window _ n)
    y.test (fun x => q (g⁻¹ *ᵥ Labels.frac _ x)) ≤ B ∧
      dist y (S.stepBand .unit _ 0) ≤ √r + B

lemma Passes.mono {A : S.Pad .unit α} {q : (α → ℝ) →ₗ[ℝ] ℂ}
    {K K' : Set (Matrix α α ℝ)} {r r' B B' : ℝ}
    (h : A.Passes q K r B) (hK : K' ⊆ K) (hr : r ≤ r') (hB : B ≤ B') :
    A.Passes q K' r' B' := by
  filter_upwards [h] with n hn
  intro g hg
  exact ⟨(hn g (hK hg)).1.trans hB,
    (hn g (hK hg)).2.trans (add_le_add (Real.sqrt_le_sqrt hr) hB)⟩

end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
