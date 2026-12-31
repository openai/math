module

public import OAI.NumberTheory.Langlands.EN.EntropyWorld

/-!
# One reference per site, and the norm-sum regret
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN

variable {V : Type} [Fintype V]

@[instance_reducible]
def choir (w : V → ℝ) : RefSpec V where
  ι := V
  site := .loc
  w := w

lemma choir_valid {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) : (choir w).Valid w where
  nonneg := hw
  le v := by
    classical
    have h : (choir w).fiber (.loc v) = {v} := by
      ext i
      simp [RefSpec.fiber, choir]
    rw [h, Finset.sum_singleton]
    exact le_rfl

variable {K : LabelKit} (W : World K V) {A : Lab K}

abbrev combine (z : ∀ i, State (W.loc i) A) :=
  W.minimizer (choir W.wt) z

def regret (z : ∀ i, State (W.loc i) A) : ℝ :=
  (∑ i, W.wt i * dist (z i) 0) - dist (combine W z) 0

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
