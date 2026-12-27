module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg

open P2 Real Set

/-- All positive labels transport log frequencies from [a,b) to [c,d),
with thickness in source units at most that frequency. -/
def Thin (e : Seam) (a b c d : ℝ) : Prop :=
  ∀ s ∈ Ico a b, ∀ z, 0 < e z → e z ≤ exp s ∧ s + z.t ∈ Ico c d

/-- Thickness covers every color at every incidence. -/
def Thick (e : Seam) (a b c d : ℝ) (m n : ℕ) : Prop :=
  ∀ s ∈ Ico a b, ∀ z : TimeAxis, s + z.t ∈ Ico c d →
    ((m : ℝ) + n - 1) * exp s ≤ e z

variable {e e' : Seam} {a b c d a' b' c' d' : ℝ} {m n m' n' : ℕ}


theorem Thin.mono (h : Thin e a b c d) (he : e' ≤ e)
    (ha : Ico a' b' ⊆ Ico a b) (hc : Ico c d ⊆ Ico c' d') :
    Thin e' a' b' c' d' := by
  intro s hs z hz
  obtain ⟨h₁,h₂⟩ := h s (ha hs) z (hz.trans_le (he z))
  exact ⟨(he z).trans h₁,hc h₂⟩

theorem Thick.mono (h : Thick e a b c d m n) (he : e ≤ e')
    (ha : Ico a' b' ⊆ Ico a b) (hc : Ico c' d' ⊆ Ico c d)
    (hm : m' ≤ m) (hn : n' ≤ n) :
    Thick e' a' b' c' d' m' n' := by
  intro s hs z hz
  exact le_trans (by gcongr) ((h s (ha hs) z (hc hz)).trans (he z))

theorem Thick.transpose (h : Thick e a b c d m n) :
    Thick e.transpose c d a b n m := by
  intro s hs z hz
  rw [Seam.toProfile_transpose, Profile.transpose_apply, TimeType.R,
    le_inv_mul_iff₀ (exp_pos _), mul_comm (exp _), mul_assoc, ← exp_add, add_comm (n:ℝ)]
  exact h _ hz _ (by simpa using hs)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg
