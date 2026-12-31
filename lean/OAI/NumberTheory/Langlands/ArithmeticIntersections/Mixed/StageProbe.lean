module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Powered
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochAmplification.Amplification

/-!
# Probe and power conditions for literal paired stages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

/-- Epoch comparison restricted to countably many queries and motions valued in a finite Galois group. -/
def Probe (R : Arith) : Prop :=
  ∀ {P : PrimePlaces R} {K : GField} {m : PrimeMotion P K.G},
    m.Valid → m.Horizon → ∀ {Q Q' : EpochWire R K.G} {w : ℝ},
      Q.Good m w → Q'.Good m w → ∀ (f : ℕ → Profile K.G),
        ∃ (A : R.Bundle) (p : BPort Q.bundle A) (p' : BPort Q'.bundle A),
          A.Neutral ∧ A.rank = 1 ∧ ∀ n, p.cut (Q.slot (f n)) = p'.cut (Q'.slot (f n))

def StagePower (B : Base) : Prop :=
  ∀ {K : GField} {x : Hub B.R} {s : Spindle B.R} {w : ℝ},
    0 < w → x.Works B.pal (.Iic K) 1 w → s.Valid B.pal Set.univ 1 →
    ∃ Y Z : B.R.Bundle, Y.Neutral ∧ Y.rank = 1 ∧ Z.Neutral ∧ Z.rank = 1 ∧
      Nonempty (Hub.SlotIso (x.amp Y) ((s.zoom 0 Z).hub w) (.Iic K))

theorem probe [EpochAmplification] (B : Base) [B.Valid] : Probe B.R := by
  intro _ _ _ v r _ _ _ h h' f
  obtain ⟨A,p,p',n,one,s⟩ := EpochAmplification.match_slots v r h h'
  exact ⟨A,p,p',n,one,fun _ => s _⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
