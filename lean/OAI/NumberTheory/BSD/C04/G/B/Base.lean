module

public import OAI.NumberTheory.BSD.C04.Specified
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G

open HeckeWeil.AR Filter

/-- Similarity lift on bounded flags. -/
def IsLift {L M : Type*} [RankLat L] [RankLat M]
    (H : ShaFiniteness.F L → ShaFiniteness.F M) : Prop :=
  H 0 = 0 ∧ ∃ c : ℝ, 0 ≤ c ∧
    ∀ x y, Capped x → Capped y → dist (H x) (H y) = c * dist x y

/-- Levels have complements. This is our version of split. -/
def Split {L : Type*} [RankLat L] (x : ShaFiniteness.F L) : Prop :=
  ∀ t, ∃ y : L, IsCompl (cut x t) y

variable {N I : Type*} {L : N → Type*} {M : I → Type*}
variable [∀ n, RankLat (L n)] [∀ i, RankLat (M i)]
variable (u : Ultrafilter I) (π : I → N)
variable (H : ∀ i, ShaFiniteness.F (L (π i)) → ShaFiniteness.F (M i)) (C : ∀ i, M i)
variable (r : I → ℝ) (z : ℝ)

/-- Search inequality in terms of upper tails.
`r` here is a renormalizing rank scale (e.g. a₀).
We phrase as a lower bound on a deficit. -/
def MaxTail : Prop :=
  ∀ (f g : ∀ n, ShaFiniteness.F (L n)) (b : ℝ), 1 ≤ b →
    (∀ᶠ i in u, InCap (-b) b (f (π i)) ∧ InCap (-b) b (g (π i))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u,
      r i * (Real.exp (-z) * (b - len (f (π i) ⊔ g (π i))) - ε) ≤
        ∫ t in (-b)..b, len (C i) -
          max (len (C i ⊓ cut (H i (f (π i))) t)) (len (C i ⊓ cut (H i (g (π i))) t))

/-- Lower-tail control. -/
def NegTail : Prop :=
  ∀ a b : ℝ, a ≤ b → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u,
    ∀ x : ShaFiniteness.F (L (π i)), InCap a b x →
      gap (anchor a) (ShaFiniteness.restr (C i) (H i x)) ≤ ε * r i

variable {u π H C r z}

/-- In particular, searching gives enough rank. -/
lemma MaxTail.lower (h : MaxTail u π H C r z)
    (htot : ∀ᶠ i in u, total (L (π i)) = 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in u, r i * (Real.exp (-z) - ε) ≤ len (C i) := by
  have q (n : N) : InCap (-1) 1 (anchor (-1) : ShaFiniteness.F (L n)) :=
    ⟨le_rfl, anchor_mono (by norm_num)⟩
  filter_upwards [htot, h (fun _ => anchor (-1)) (fun _ => anchor (-1)) 1 le_rfl
    (.of_forall fun _ => ⟨q _, q _⟩) (2 * ε) (by positivity)] with i hi h'
  simp only [sup_idem, len_anchor, ShaFiniteness.rate_F, hi] at h'
  have upper : _ ≤ ∫ _t : ℝ in (-1)..1, len (C i) := h'.trans (by
    apply intervalIntegral.integral_mono_on (by norm_num) _ intervalIntegrable_const
    · exact fun t _ => sub_le_self _ (len_nonneg _)
    · apply Monotone.intervalIntegrable
      intro x y hxy
      exact sub_le_sub_left (len_mono (inf_le_inf_left _ (antitone_cut _ hxy))) _
  )
  rw [intervalIntegral.integral_const, smul_eq_mul] at upper
  linarith only [upper]

end OAI.NumberTheory.BSD.C04.G
