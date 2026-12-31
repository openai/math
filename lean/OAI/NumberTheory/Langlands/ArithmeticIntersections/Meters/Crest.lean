module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading

/-!
# Sharp or tent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Real

inductive Crest
  | sharp
  | tent (u : Rise)

def Crest.σ (c : Crest) (s : ℕ) : Rise :=
  match c with
  | .sharp => rise s
  | .tent u => u

def Reading.mass (x : Reading) : Crest → ℝ
  | .sharp => x.width
  | .tent u => ∫ v in Set.Ioc (-log x.b) (-log x.a), latch u x.a x.b v ^ 2

def Reading.long (x : Reading) : Crest → ℝ
  | .sharp => x.width
  | .tent u => ∫ v in Set.Ioc (-log x.b) (-log x.a), latch u x.a x.b v

/-- Gram cost for a displacement with components `m` heat, `t` reading. -/
def warmth (mass long bulk m t : ℝ) : ℝ :=
  t^2 * mass + 2*m*(t*long) + m^2 * bulk

lemma warmth_scale (a b c z m t) :
    z * warmth a b c m t = warmth (z*a) (z*b) (z*c) m t := by
  unfold warmth; ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
