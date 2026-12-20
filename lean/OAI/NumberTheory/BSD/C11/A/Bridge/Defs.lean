module

public import OAI.NumberTheory.BSD.C05.Flags.Basic
public import OAI.NumberTheory.BSD.Prob.Degree.Basic

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.C11

variable {L M : Type*} [RankLat L] [RankLat M]

/-- A finite flag in the indicated domain. -/
def Bridge.On (vis : L → Prop) (A : F L) : Prop :=
  ShaFiniteness.Simple A ∧ ∀ s, vis (cut A s)

def Bridge (i : L → M) (vis : L → Prop) (d : Degree L) (h : Degree M)
    (β c : ℝ) : Prop :=
  ∀ A, Bridge.On d.reg A → ∀ T, Bridge.On vis T → ∀ U, Bridge.On h.reg U →
  ∀ t : ℝ, 0 < t → t < 1 →
    ∀ ε : ℝ, 0 < ε → ∃ J, Bridge.On d.reg J ∧
      t * spread d.d A + (spread h.d U - dist U (pushF i T) ^ 2 / (4 * β * t)) +
          t * c - dist A T ^ 2 / (2 * (1 - t))
        ≤ (1 + t) * (spread d.d J - dist J A ^ 2 / 2) + ε

/-- Agreement on regular cuts. (In particular, agreement on the whole.) -/
def Matches (i : L → M) (d : Degree L) (h : Degree M) : Prop :=
  ∀ x, d.reg x → h.reg (i x) ∧ h.d (i x) = d.d x

end OAI.NumberTheory.BSD.C11
