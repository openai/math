module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Climate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readout

/-!
# The chamber geometry contracts at a site

Clockwise into shrinking I for renewal (Hb5/He); either way through I or
expanding E for cold estimates (Ha1). The latter can go through .196 even
if slightly beyond the header's cap, using outflow in the rear collar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Gear
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Bichar
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Cal

class BreezeAPI [SiteCore] : Prop where
  breeze_i {φ : Farm} {c : ℝ} {s : Shell} (h : Header φ c s) :
    Zephyr s.P (1.01 / φ.θ.S) s.i disk
  breeze_e {φ : Farm} {c : ℝ} {s : Shell} (h : Header φ c s)
    {a b : ℝ} (ha : a ∈ Icc 0.115 0.14) (hb : b ∈ Icc 0.182 0.203) :
    Zephyr s.P (0.001 / φ.θ.S) s.e (shell a b)

class KeeperAPI [Climate] [SiteCore] : Prop where
  build {env : Env} {c : ℝ} {s : Site} (h : Header env.farm c s.shell)
    (hd : env.design.Good env.circuit env.θ.Λ)
    (hm : Hb.MarkedGeo env.circuit s.P Geometry.Sector.R s.i
      s.shell.sheet s.shell.src s.shell.sink s.program)
    {m : ℕ} (hn : 200000 ≤ m) {k : Hb.MarkKit} (hw : k.Works (env.job s.P) m)
    {z : Hb.Knob → ℝ} (hk : k.Mounted (env.job s.P) (sp ⁻¹' disk) s.i z s.program) :
    Warm env.θ s.P s.shell.κ (s.shell.red 0) s.i ⟨env.circuit.nodes, k.setting⟩

end Gear
end

namespace Cal.Header
export Gear.BreezeAPI (breeze_i breeze_e)
end Cal.Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
