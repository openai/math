module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank.FoldTime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVPairRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic

/-!
# Extending a field from the east chamber

`load` is a canonical extension using

1. Time folding (to accommodate non-periodic plots).
2. Seeley extension in a radial variable. Normalize this variable so
   the chamber ball runs over `[0,1]`, boundary first; the Seeley stencil
   then extends to a small collar before giving the zero function.
3. Spatial periodization.

Unlike a generic cutoff, this only requires the field on the closed footprint,
and still agrees exactly there for time-periodic inputs. It preserves regularity
of all orders. No cutoff is needed to use the formula at the spatial origin,
where normalization would divide by zero: exactly as in the punctured ball,
the formula still gives back exactly its input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def edge : ℝ := rflip 0.123

def depth (x : V 4) : ℝ := 1 - rad (sp x) / edge

def sample (x : V 4) (z : ℝ) : V 4 :=
  tx (x 0) ((edge * (1-z) / rad (sp x)) • sp x)

def prolong (f : V 4 → E) (x : V 4) : E :=
  Seeley.line (f ∘ sample x) (depth x)

/-- Extend from the east chamber for period `P > 0`. -/
def load (P : ℝ) (f : V 4 → E) : Ground E :=
  Ground.curry (prolong (foldTime P f) ∘ PDE.reduce4)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank
