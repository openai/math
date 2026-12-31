module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Spec

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# The exterior representation near a focus

Reexpress the outer fields on the punctured diamond to compare them
with the ansatz outside the node patch. Compose with `Hub.home` to
use lab variables (including the echo translation). Unscale:
for instance `p*A` becomes `a⁴*labA`. The phase here uses local time,
i.e., with the echo time subtracted. No branch argument (`none`)
means to use the interpolated phase.

Equation compatibility: see `Interface`.
-/

open ER Veil Focus Focus.Rows

/-- Through tick z, smoothness of all outer fields. -/
structure OuterSmooth (h : Hub) (c : Coil) (z : Tick) : Prop where
  bg : ∀ l i, i.tick ≤ z → COn ⊤ (coef i (c (.bg l))) h.punct
  field : ∀ l i, i.tick ≤ z → COn ⊤ (coef i (c (.front .outer l))) h.punct

/-- From aligned lab coordinates at an echo `p` to local axis coordinates. -/
def Hub.home (h : Hub) (p y : Pt) : Pt := h.ax.localize (y - p)

namespace Coil
variable (c : Coil) (h : Hub) (p : Pt)

def labPort : Ports Sheet :=
  fun l => ⟨fun i y => coef i (c.port l) (h.home p y)⟩

def labG : Ten Sheet :=
  fun l => ⟨fun i y => coef i (c.slow .outer l) (h.home p y)⟩

def labA : Ten Sheet :=
  fun l => ⟨fun i y =>
    let x := h.home p y
    (rad x)⁻¹ • coef i (c.amp .outer l) x⟩

def choice : Option Branch → Sheet
  | .none => c.mix h .outer
  | .some B => c.chi .outer B

def labΦ (B : Option Branch) : Sheet :=
  ⟨fun i y =>
    let x := h.home p y
    (if i = 0 then (x 0 : ℂ) else 0) + rad x • coef i (c.choice h B) x⟩

def labPen (B : Option Branch) : Pencil Sheet :=
  outer (c.labPort h p) (c.labG h p) (c.labΦ h p B) (c.labA h p)

end Coil

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
