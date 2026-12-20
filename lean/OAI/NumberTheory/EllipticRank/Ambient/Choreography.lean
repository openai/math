module

public import OAI.NumberTheory.EllipticRank.Ambient.Premises
public import OAI.NumberTheory.EllipticRank.Ambient.Production

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq

def runbits := Ejbits 30 - 1

theorem runbits_succ : runbits + 1 = Ejbits 30 := by
  have : 1 ≤ Ejbits 30 := by exact_mod_cast (show (1:ℝˢ) ≤ Ejbits 30 by trop)
  unfold runbits; standardize with this
  exact Nat.sub_add_cancel this

variable [Spectrum.WAPI]

/-- Finite menu design. -/
def Choreography (P : Hy Program → Prop) : Prop :=
  ∀ s : Hy Scenery, Premises s →
    ∃ q : Hy Program, ★(q.toScenery) = s ∧ ★(q.bits) = runbits ∧ P q

end OAI.NumberTheory.EllipticRank.Casting
