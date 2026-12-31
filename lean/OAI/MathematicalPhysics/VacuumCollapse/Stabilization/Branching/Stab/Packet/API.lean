module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Report
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothBranchingCx
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet

/-!
# Packet estimate for chamber observations

Part of Hg, used to prove density of plays. This estimate is specifically
for the shrinking chamber without detuning. It combines two steps:

* For a single machine, if a high-regularity dual observation has a defect
  that can be bounded at rough regularity, and if its pairings with the probes
  (single-page Cauchy data) tend to zero on each page, the observation also
  extends to rough regularity.
* If the estimates on the defect and the original high-level bound are uniform
  as the machine coefficients vary, so is the resulting estimate at rough
  regularity. The probe limit itself does *not* have to be uniform.

Only unit twists are needed.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Filter
open scoped Topology

variable {θ : Turf}

abbrev Space := Cx (Ground.Phase (Ten ℝ))
abbrev state (j : ℝ) : Gauge Space := (shopI.state j 0).cx

def high (θ : Turf) : ℝ := θ.S - 0.12

def Bounds (θ : Turf) (j : ℝ) (v : Space → ℝ) (C : ℝ) : Prop :=
  ∀ x, (state (high θ)).mem x → ∀ A, state j x A → |v x| ≤ C * A

def probe [Cusp.Engine] (τ : Take θ) (p : Page) (n : ℕ) : Space :=
  Cx.single (shopI.cutPair (Ground.trace 0 (τ.tip.play τ.cut τ.P (Pi.single (n:ℤ) p))))

section
variable [Cusp.Engine] [Gear.Climate]

structure Plugged (p : Props) (r : Gear.Rack) (τ : Take θ) : Prop where
  live : τ.Live 500000
  mellow : τ.Mellow r
  ready : Ready p.γ ki τ.u

structure Preset (p : Props) (r : Gear.Rack) (τ : Take θ) (σ : Hy (Take θ)) : Prop where
  ref : Plugged p r τ
  actual : Ev (Plugged p r σ)
  period : Ev (σ.P = τ.P)
  damp : Ev (σ.damp = τ.damp)
  keys : Ev (τ.setup.Keys σ.setup)
  wires : σ.setup.wires - τ.setup.wires ≺₀g[Setup.iso 500000] 1
  fields : σ.u - τ.u ≺₀g[Ground.Iso 500000 Set.univ] 1

end

class PacketAPI [Cusp.Engine] [Gear.Climate] : Prop where
  mixed {θ : Turf} {p : Props} {r : Gear.Rack} {τ : Take θ} {σ : Hy (Take θ)}
      (h : Preset p r τ σ)
      {j : ℝ} (hlo : 0.6 * θ.S ≤ j) (hhi : j ≤ 0.71 * θ.S)
      {z : Hy ℂ} (hz : Ev (‖z‖ = 1))
      {v : Hy (Space →ₗ[ℝ] ℝ)}
      {C : Hy ℝ} (hC : C ≲ 1)
      (hv : Ev (Bounds θ (high θ) v C))
      (hd : Ev (Bounds θ j (fun x =>
        v (z • x - Cx.map ((σ.mach p).cycle shopI 0 σ.P) x)) C))
      (hp : Ev (∀ u : Page, Page.Built θ u → ∀ a : ℂ,
        Tendsto (fun n => v (a • probe σ u n)) atTop (𝓝 0))) :
    ∃ B : Hy ℝ, B ≲ 1 ∧ Ev (Bounds θ j v B)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet
