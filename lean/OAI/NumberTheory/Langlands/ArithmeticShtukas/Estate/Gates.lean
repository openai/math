module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.MotionLaw

/-!
# Gates along the capstone proof pipeline

Just groups of facts at convenient seams.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {w : Street g K L}

namespace Estate

variable (x : Estate w)

structure Income : Prop where
  sunny : w.Sunny
  motion : x.MotionLaw
  comfort : x.Comfort

structure Budgeted : Prop extends x.Income where
  near : ∃ o, x.NearAccounts o
  trials : x.Trials

structure Funded : Prop extends x.Budgeted where
  paid : x.Paid

structure Public : Prop extends x.Funded where
  plays : x.Plays

variable {x}

lemma Income.budgeted (h : x.Income)
    (paper : ∃ t : x.Print, t.Firm ∧ x.Refunds t)
    (steps : x.Steps) :
    x.Budgeted := by
  obtain ⟨_, firm, refunds⟩ := paper
  exact ⟨h, h.motion.stitch h.sunny firm refunds, h.motion.trials h.sunny h.comfort steps⟩

lemma Budgeted.funded (h : x.Budgeted)
    (tie : ∀ o, x.NearAccounts o → o.Coincides) :
    x.Funded := by
  obtain ⟨o, near⟩ := h.near
  exact ⟨h, o, near, tie o near⟩

lemma Funded.present (h : x.Funded) (up : x.Ascends) :
    x.Public :=
  ⟨h, h.motion.plays h.sunny h.comfort h.paid h.trials up⟩

end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
