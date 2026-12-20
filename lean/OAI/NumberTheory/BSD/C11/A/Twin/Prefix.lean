module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11
open HeckeWeil.AR
variable {L M : Type*} [RankLat L] [RankLat M]

def Sketch (vis : L → Prop) (i : L → M) (defect : M → ℝ) (h v : Degree M) : Prop :=
  ∀ a b, vis a → vis b → a ≤ b → ∀ s : ℝ,
    let p := h.strictBetween (i a) (i b) s
    let q := v.strictBetween (i a) (i b) s
    ∀ ε : ℝ, 0 < ε → ∃ c, vis c ∧ a ≤ c ∧ c ≤ b ∧
      dist (i c) p ≤ dist p q + 2 * defect q + ε

def Recognize (d : Degree L) (i : L → M) (defect : M → ℝ) (h v : Degree M) : Prop :=
  ∀ a b, d.reg a → d.reg b → a ≤ b → ∀ s : ℝ,
    let p := h.strictBetween (i a) (i b) s
    p = h.weakBetween (i a) (i b) s →
    p = v.strictBetween (i a) (i b) s →
    p = v.weakBetween (i a) (i b) s →
    defect p = 0 →
    h.callBetween (i a) (i b) s ≤ d.callBetween a b s

end OAI.NumberTheory.BSD.C11
