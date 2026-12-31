module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Weight.Weights

/-!
# Choosing the integer trials at a sample tag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Scale

variable {ι : Type} [Fintype ι]

/-- Coefficients for the charged horizontal defect at one tooth.
Approximate an entire row of movement. -/
structure Trial (ι : Type) where
  b : ℤ
  c : ι → ℤ
  f : ℤ
  deriving Inhabited

namespace Trial

variable (t : Trial ι)

def root : ℤ := t.f * t.b

def leaf (j : ι) : ℤ := t.f * t.c j

/-- Fixed exponent for the sample denominator. -/
def digits (ι : Type) [Fintype ι] : ℕ := 16 * Fintype.card ι + 16

/-- Accuracy at given denominator scale. -/
def Good (Q d : ℝ) (tag : ι → ℝ) : Prop :=
  Weight.Good {r | ∀ j, |r j - tag j| ≤ 1 / (2*d)} Q d t.b t.f t.c

/-- Select coefficients for the sample denominator and tag. -/
def atTag (Q d : ℝ) (tag : ι → ℝ) : Trial ι :=
  Classical.epsilon fun t => t.Good Q d tag

theorem atTag_good (q : ℕ) (d : ℝ) (tag : ι → ℝ)
    (hq : (2:ℝ) ≤ q) (hd : (q:ℝ) ^ digits ι ≤ d) (small : ∀ j, |tag j| ≤ q / 2) :
    (atTag q d tag).Good q d tag := by
  apply Classical.epsilon_spec (p := fun t : Trial ι => t.Good q d tag)
  have d1 : 1 ≤ d := (one_le_pow₀ (by linarith)).trans hd
  refine (show (∃ b f c, _) → _ from fun ⟨b,f,c,h⟩ => ⟨⟨b,c,f⟩,h⟩) <|
    Weight.exists_good {r | ∀ j, |r j - tag j| ≤ 1 / (2*d)} q d hq hd ?_ ?_
  · intro r hr i
    rw [← sub_add_cancel (r i) (tag i)]
    refine (abs_add_le _ _).trans ?_
    growth [hr i,small i,hq,d1]
  · intro r hr r' hr' i
    refine (abs_sub_le _ (tag i) _).trans ?_
    rw [abs_sub_comm (tag i)]
    growth [hr i,hr' i,d1]

variable {t} {Q d : ℝ} {tag : ι → ℝ}

omit [Fintype ι] in
lemma Good.root_err (h : t.Good Q d tag) (hq : 2 ≤ Q) (hd : 0 < d) :
    |(t.root : ℝ) - d| ≤ d / Q := by
  have hb : |(t.root : ℝ)/d - 1| ≤ 1 / Q^10 := Weight.Good.root h
  rw [div_sub_one hd.ne', abs_div] at hb
  growth [hb,hq,hd]

omit [Fintype ι] in
lemma Good.leaf_err (h : t.Good Q d tag) (hq : 2 ≤ Q) (hd : 0 < d) (j : ι) :
    |(t.leaf j : ℝ) - d * tag j| ≤ d / Q := by
  have hb : |(t.leaf j : ℝ)/d - tag j| ≤ 1 / Q^10 :=
    Weight.Good.leaf h tag (fun i => by rw [sub_self, abs_zero]; positivity) j
  rw [div_sub' hd.ne', abs_div] at hb
  growth [hb,hq,hd]

lemma Good.price (h : t.Good Q d tag) (hq : 2 ≤ Q) (hn : (Fintype.card ι : ℝ) ≤ Q)
    (r : ι → ℝ) (hr : ∀ j, |r j - tag j| ≤ 1 / (2*d)) :
    ∑ j, (Q^4 * (t.b * r j - t.c j))^2 ≤ 1/Q := by
  refine (Finset.sum_le_card_nsmul _ _ (1/Q^2) ?_).trans ?_
  · intro j _
    growth [Weight.Good.error h r hr j,hq]
  · simp only [Finset.card_univ,nsmul_eq_mul]
    growth [hn,hq]

end Trial

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
