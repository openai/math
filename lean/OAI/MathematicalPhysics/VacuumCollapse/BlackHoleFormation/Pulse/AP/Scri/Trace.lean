module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemState

/-!
# The AP trace at scri

Pointwise prescription (`emit`, from the radiation datum and instantaneous
charges), also in integrated form (`broadcast`, with charges given at one cut).
The trace uses a canonical gauge for the frame; this is needed also when
reading off this prescription from a given incoming region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

def pent {α : Type*} (a b c d e : α) : Fin 5 → α :=
  fun i => if i.val == 0 then a else if i.val == 1 then b else if i.val == 2 then c
  else if i.val == 3 then d else e

/-- Pointwise scri trace from the prescribed datum and instantaneous charges. -/
def emit (e : ℝ) (L : Tilt) (S : Beam) (p : Sky) (b : Bill) : State :=
  .ofConn
    ( (0, trip 0 (-1) 0),
      ( trip 0 (conj (dot L S p)) ((e:ℂ)^2 / 2),
        trip (e * dyad p.2 (L p.1).2) 0 (S p) ),
      e^2 * ((L p.1).1 - tilt L p / 2),
      e * conj (dz S p) )
    (pent (weyl0 L S p) (weyl1 e L S p) (weyl2 e L S p b.mass) b.third b.fourth )

/-- Recover the instantaneous charges from the datum and a pointwise trace. -/
def unemit (e : ℝ) (L : Tilt) (S : Beam) (p : Sky) (s : State) : Bill :=
  ((s.ψ 2 - weyl2 e L S p 0).re, s.ψ 3, s.ψ 4)

/-- Full trace on scri from the initial charges. -/
def broadcast (e : ℝ) (L : Tilt) (S : Beam) (a : ℝ) (b : Q → Bill) : Sky → State :=
  fun p => emit e L S p (pay e L S a b p)

/-- Trace in the prescribed gauge at a point, for some charges. -/
def Encodes (e : ℝ) (L : Tilt) (S : Beam) (p : Sky) (s : State) : Prop :=
  ∃ b, s = emit e L S p b

theorem unemit_emit (e : ℝ) (L : Tilt) (S : Beam) (p : Sky) (b : Bill) :
    unemit e L S p (emit e L S p b) = b := by
  change (((weyl2 _ _ _ _ _ - weyl2 _ _ _ _ _).re, b.2) : Bill) = b
  simp only [weyl2, Complex.ofReal_zero, add_zero, add_sub_cancel_left, Complex.ofReal_re]

theorem Encodes.eq {e : ℝ} {L : Tilt} {S : Beam} {p : Sky} {s : State}
    (h : Encodes e L S p s) : s = emit e L S p (unemit e L S p s) := by
  obtain ⟨b,rfl⟩ := h
  rw [unemit_emit]

/-- A normalized derivative of the shear at large advanced times; a smooth
function flat at zero in our case. -/
def tail (S : Beam) : Beam := fun p =>
  if 0 < p.1 then dvS S (p.1⁻¹, p.2) / (p.1 : ℂ) ^ 8 else 0

/-- Lapse profile on AP coordinates. -/
def lapse (L : Tilt) (p : Pt) : ℝ :=
  tilt L (p.v, p.u)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri
