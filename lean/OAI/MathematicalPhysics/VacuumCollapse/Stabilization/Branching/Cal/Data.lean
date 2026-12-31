module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Place
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Policy
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Site data

A site includes a program of optical circuitry (Hb, Hc3). The site condition
combines host, program and calibration assets such as ports.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

@[ext] structure Plan where
  circuit : Code.Circuit
  design : Hb.Design
  deriving Inhabited

/-- Environment at the circuit stages. -/
@[ext] structure Env where
  farm : Farm
  plan : Plan
  safety : Safety
  /-- Orientation request in the stabilization problem. In reverse, chamber "I"
      for Stab will correspond to expansion in the final pair. -/
  rev : Bool
  /-- Dimension of the group parked by reverse stabilization. -/
  dim : ℕ
  /-- Device for imposing extra requirements through stabilization,
      especially readings in the expanding chamber. -/
  policy : Stab.Policy
  deriving Inhabited

namespace Env

variable (env : Env)

abbrev θ := env.farm.θ
abbrev circuit := env.plan.circuit
/-- Dimension of group to park in the present stabilization. -/
abbrev n := if env.rev then env.dim else 0
abbrev design := env.plan.design

def job (P : ℝ) (tier : Hb.Tier := .top) : Hb.Job :=
  ⟨env.circuit, env.design, tier, P, env.θ.a, false⟩

end Env

class SiteData where
  posture : Env → Bool → Shell → Prop
  good : Env → Bool → Site → Prop

variable [SiteCore] [SiteData]

/-- A baseline requirement without calibration of marks. `laser`
indicates which stage (`true` has slightly smaller radial request
and no safety requirement). -/
structure Posture (env : Env) (laser : Bool) (s : Shell) : Prop where
  header : Header env.farm (cap laser) s
  posture_extra : SiteData.posture env laser s

/-- A good site (in addition, particular constructions may ask for
data such as a rank disk, stabilization settings, etc.). -/
structure SiteGood (env : Env) (laser : Bool) (s : Site) : Prop where
  posture : Posture env laser s.shell
  heart : Heart env.farm (cap laser) s.shell
  site_extra : SiteData.good env laser s

lemma SiteGood.header {env : Env} {laser : Bool} {s : Site} (h : SiteGood env laser s) :
    Header env.farm (cap laser) s.shell :=
  h.posture.header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
