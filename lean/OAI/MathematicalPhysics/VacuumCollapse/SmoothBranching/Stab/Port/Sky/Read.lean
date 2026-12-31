module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Reading a port

Definition and basic API. In Hi1 the incoming reading is a contact
variation: momentum dotted into minus the displacement obtained by
varying a flow from fixed source-label coordinates. Here we use
directly its equation on ray segments with a frame term at the past
endpoint. We totalize the operation, linearly in the input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Topology MeasureTheory Bichar EAlg
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {a : ℕ}

abbrev Vary (a : ℕ) := (V 4 → Ten ℝ) × (ℝ → Frame.Slot a)

/-- Corner term from comparing a phase at moving chart coordinates. -/
def corner (s b : ℝ → Frame.Slot a) (z : Sky) : ℝ :=
  z.2 ⬝ᵥ (b z.t).X ((s z.t).inv (sp z.1))

/-- Negative Hamiltonian variation. -/
def rhs (g : Met) (h : V 4 → Ten ℝ) (z : Sky) : ℝ :=
  -(z.src g ⬝ᵥ h z.1)

/-- Reading has the indicated value, in the sense of an improper limit;
includes existence of the ray for all earlier times. -/
structure Reads (g : Met) (s : ℝ → Frame.Slot a) (w : Vary a) (z : Sky) (y : ℝ) : Prop where
  lives (u : ℝ) : u ≤ z.t → Lives g z.t z.phase u
  integrable (u : ℝ) : u ≤ z.t →
    IntervalIntegrable (fun t => rhs g w.1 (atTime g z t)) volume u z.t
  tendsto : Tendsto
    (fun u => -corner s w.2 (atTime g z u) + ∫ t in u..z.t, rhs g w.1 (atTime g z t))
    atBot (𝓝 y)

def read (g : Met) (s : ℝ → Frame.Slot a) : Vary a →ₗ[ℝ] (Sky → ℝ) :=
  Classical.epsilon fun L => ∀ w z y, Reads g s w z y → L w z = y

class ReadAPI : Prop where
  read_eq {a : ℕ} {g : Met} {s : ℝ → Frame.Slot a} {w : Vary a} {z : Sky} {y : ℝ}
    (h : Reads g s w z y) : read g s w z = y

  past {a : ℕ} {g : Met} {s : ℝ → Frame.Slot a} {w : Vary a} {z : Sky} {y u : ℝ}
    (h : Reads g s w z y) (hu : u ≤ z.t) :
    Reads g s w (atTime g z u) (y - ∫ t in u..z.t, rhs g w.1 (atTime g z t))

  future {a : ℕ} {g : Met} {s : ℝ → Frame.Slot a} {w : Vary a} {z : Sky} {y u : ℝ}
    (hz : Lives g z.t z.phase u) (hu : u ≤ z.t)
    (hi : IntervalIntegrable (fun t => rhs g w.1 (atTime g z t)) volume u z.t)
    (h : Reads g s w (atTime g z u) y) :
    Reads g s w z (y + ∫ t in u..z.t, rhs g w.1 (atTime g z t))

  shift {a : ℕ} {g : Met} {s : ℝ → Frame.Slot a} {w : Vary a} {z : Sky} {y T : ℝ}
    (hg : Function.Periodic g (tx T 0)) (hs : Function.Periodic s T) :
    Reads g s w (shift T z) y ↔
    Reads g s ((fun x => w.1 (x + tx T 0)), (fun t => w.2 (t + T))) z y

  dilate {a : ℕ} {g : Met} {s : ℝ → Frame.Slot a} {w : Vary a} {z : Sky} {y r : ℝ}
    (h : Reads g s w z y) (hr : 0 < r) :
    Reads g s w (dilate r z) (r * y)

  add {a : ℕ} {g : Met} {s : ℝ → Frame.Slot a} {w v : Vary a} {z : Sky} {y y' : ℝ}
    (h : Reads g s w z y) (h' : Reads g s v z y') :
    Reads g s (w + v) z (y + y')

  smul {a : ℕ} {g : Met} {s : ℝ → Frame.Slot a} {w : Vary a} {z : Sky} {y : ℝ}
    (h : Reads g s w z y) (c : ℝ) :
    Reads g s (c • w) z (c * y)

  src_dot {g : Met} {z : Sky} (hg : Sliced (g z.1)) (hne : z.2 ≠ 0) (h : Ten ℝ) :
    z.src g ⬝ᵥ h = hamVar (g z.1) z.2 (mat h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky
