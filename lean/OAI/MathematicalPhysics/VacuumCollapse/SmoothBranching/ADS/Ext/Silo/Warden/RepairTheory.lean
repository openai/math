module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.WardenRepair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore

/-!
# Low properties of quiet repair

API for `Silo.repairK`. Its width uses only coarse variation assumptions on
the venue and the annulus. Away from the quiet band it is the venue exactly;
through a smaller band (costs allowing) it is the quiet metric exactly.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Ultra T.Glide
open scoped Matrix

variable [Zoom]

structure RepairLaw (a : Ann K) (V : Cloth K) (w : ℝ) : Prop where
  inner (x) : |a.pitch x - a.p₀| ≤ a.quiet / 2 → repairK a V x = a.gCart x
  outer (x) : ¬ a.Quiet (a.pitch x) → repairK a V x = V x
  width : UniformZ w V → UniformZ (3 * w) (repairK a V)
  models {a' : Hy (Ann ℝ)} {V' : Hy (Cloth ℝ)} :
    a.Link a' → Models V V' → Models (repairK a V) (repair a' V')
  price (x) {p} : (a.Quiet (a.pitch x) → Price p (a.gCart x - V x)) →
    Price p (repairK a V x - V x)
  far (x) : 4 ≤ Hall.radius x → repairK a V x = V x
  symm (x) : (V x).IsSymm → (repairK a V x).IsSymm
  time {t x} : V (AxK.shiftT t x) = V x → repairK a V (AxK.shiftT t x) = repairK a V x
  axial {z x} :
    V (AxK.rot z x) = AxK.rotM z * V x * (AxK.rotM z)ᵀ →
    repairK a V (AxK.rot z x) = AxK.rotM z * repairK a V x * (AxK.rotM z)ᵀ

class RepairTheory : Prop where
  law : ∀ [Zoom] {a : Ann K} {w}, a.toSpine.Regular w → ∀ V, RepairLaw a V w
  central : ∀ [Zoom] {a : Ann K} {w}, a.Regular w → ∀ V x,
    |a.level x| ≤ a.a * a.quiet / 3 → repairK a V x = a.gCart x
  /-- A width for a smooth level ramp. No global smoothness
  assumption on pitch. -/
  ramp : ∀ [Zoom] {a : Ann K} {w}, a.Regular w → ∀ {r : ℝ} {α δ : K},
    |α| ≤ a.a * a.wide / 2 → |α + δ| ≤ a.a * a.wide / 2 →
    0 ≤ r → Price (-r) δ⁻¹ →
    UniformZ (2 * w + r) (fun x => K.smoothTransition ((a.level x - α) / δ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
