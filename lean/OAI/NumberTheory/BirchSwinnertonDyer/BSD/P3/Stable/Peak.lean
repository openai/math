module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Cloth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Plateau

/-!
# Apt shape for narrow translations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars Real Filter
/-- Unimodality in interval form. -/
def Pitch (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y z⦄, x ≤ y → y ≤ z → min (f x) (f z) ≤ f y

lemma Pitch.of_mono {f g : ℝ → ℝ} (h : Pitch f)
    (m : ∀ ⦃x y⦄, f x ≤ f y → g x ≤ g y) :
    Pitch g := by
  intro x y z a b
  exact (min_le_iff.mp (h a b)).elim (fun l => min_le_of_left_le (m l))
    (fun l => min_le_of_right_le (m l))

lemma pitch_plateau {a b d : ℝ} (le : a ≤ b) (hd : 0 < d) :
    Pitch (Window.plateau a b d) := by
  intro x y z l r
  simp only [Window.plateau_apply hd]
  rcases le_total y a with h | h
  · apply min_le_of_left_le
    refine mul_le_mul (smoothTransition.monotone ?_) ?_
      (smoothTransition.nonneg _) (smoothTransition.nonneg _)
    · gcongr
    · exact (smoothTransition.le_one _).trans (smoothTransition.one_of_one_le
        (by rw [le_div_iff₀ hd]; linarith)).ge
  · apply min_le_of_right_le
    refine mul_le_mul ?_ (smoothTransition.monotone ?_)
      (smoothTransition.nonneg _) (smoothTransition.nonneg _)
    · exact (smoothTransition.le_one _).trans (smoothTransition.one_of_one_le
        (by rw [le_div_iff₀ hd]; linarith)).ge
    · gcongr

def Cloth.HasPitch {ι : Type} {J : Finset ι} (C : Cloth J) : Prop :=
  ∀ i ∈ J, Pitch (C.w i)

def Cloth.Short {ι : Type} {J : Finset ι} (C : Cloth J) (ℓ : ℝ) : Prop :=
  ∀ i ∈ J, ShortWind ℓ (fun _ : Unit => C.w i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
