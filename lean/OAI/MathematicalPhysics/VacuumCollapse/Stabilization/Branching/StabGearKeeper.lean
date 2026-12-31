module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Climate
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Data
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.East
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readout
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

/-!
# The chamber geometry contracts at a site

Clockwise into shrinking I for renewal (Hb5/He); either way through I or
expanding E for cold estimates (Ha1).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Gear
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Gear

open Filter Set SmoothBranching.Bichar
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open Cal

class BreezeAPI [SiteCore] : Prop where
  breeze_i {φ : Farm} {c : ℝ} {s : Shell} (h : Header φ c s) :
    Zephyr s.P (1.01 / φ.θ.S) s.i disk
  breeze_i_sharp {φ : Farm} {c : ℝ} {s : Shell} (h : Header φ c s)
    {a : ℝ} (ha : a ∈ Icc 0.112 0.138) :
    Zephyr s.P (1.0001 / φ.θ.S) s.i (shell 0 a)
  breeze_e {φ : Farm} {c : ℝ} {s : Shell} (h : Header φ c s)
    {a : ℝ} (ha : a ∈ Icc 0.112 0.138) :
    Zephyr s.P (1.0001 / φ.θ.S) s.e (shell 0 a)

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
open SmoothBranching
export Gear.BreezeAPI (breeze_i breeze_i_sharp breeze_e)
end Cal.Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
