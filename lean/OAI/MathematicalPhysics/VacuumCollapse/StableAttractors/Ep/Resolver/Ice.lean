module
public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonScales
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutRates
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketSplice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReel

/-!
# Slow residual class

Slow forcing is expressed with a tail remainder. Although the slow
inversion would also accept some rougher sources near the axis, we
arrange exact agreement with the regular extension at very small
depths, so the class also has usable bounds through top order.

Forcing here is in the fixed chart of the tuned configuration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price
open ER Wedge

variable [Epoch]

/-- Lower rate needed on clean responses; higher to respond to wider inputs. -/
inductive Mode where | low | high

/-- Scalar for pricing. -/
@[price_unfold] def pay (c : ℝ) : ℋ ℝ := K.val ^ c

def Mode.cap : Mode → ℋ ℝ
  | .low => RI
  | .high => RSolver

def envelope (γ : ℋ ℝ) : ℋ (ℝ → ℝ) := fun t => Real.exp (γ * t)

def rate (γ : ℋ ℝ) (c : ℝ) : ℋ (ℝ → ℝ) := fun t => envelope γ t * pay c

def Mode.spool (m : Mode) : Spool := roll m.cap

/-- Below the splice cutoff's transition depth. -/
def frost [Cur] (x : X 4) : Prop :=
  Splice.size x ≤ pay (-0.41*p)

/-- Ice residual at the given pricing envelope; regular witness `B`. -/
structure Ice (m : Mode) (w : ℋ (ℝ → ℝ)) (f B : ℋ TenF) : Prop where
  split : Splits K.g m.spool.slow ⊤ (nTail - 1) w f B
  germ : Ev (∀ x, frost x → Filter.EventuallyEq (nhds x) f B)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
