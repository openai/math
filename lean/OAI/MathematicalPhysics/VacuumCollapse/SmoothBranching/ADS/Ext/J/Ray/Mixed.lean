module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Rotor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Shell

/-!
# Periodic correction in a mixed generating function
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open OpticK Rotor

variable [Zoom]

abbrev Polar := (K × K) × Actions

def polar (z : Orbit) : Polar := ((z.1 2, z.1 3), (ax z)⁻¹ • z.2)

def mixed (s : Polar → K) (z : Orbit) : K :=
  z.1 0 * z.2 0 + z.1 1 * ax z + z.1 3 * z.2 3 + ax z * s (polar z)

theorem dx_mixed (s : Polar → K) (z : Orbit) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    dx (mixed s) z i = z.2 i := by
  apply HasDifZ.difZ
  refine fun p => ⟨0, fun t _ ht => ?_⟩
  have h : mixed s (z + t • (Pi.single i 1, 0)) - mixed s z = t * z.2 i := by
    rcases hi with rfl | rfl <;> simp [mixed, polar, ax] <;> ring
  rw [h, smul_eq_mul, inv_mul_cancel_left₀ ht, sub_self]
  exact .zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray
