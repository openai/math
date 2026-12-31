module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Program

/-!
# Site data

A site includes a program of optical circuitry (Hb, Hc3). The site condition
combines host, program and calibration assets such as ports.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

@[expose] public section
noncomputable section

@[ext] structure Plan where
  circuit : Code.Circuit
  design : Hb.Design
  deriving Inhabited

/-- Environment at the circuit stages. -/
@[ext] structure Env where
  farm : Farm
  plan : Plan
  safety : Safety
  deriving Inhabited

@[ext] structure Site where
  shell : Shell
  program : Hb.Program
  deriving Inhabited

namespace Env

variable (env : Env)

abbrev zone := env.farm.zone
abbrev θ := env.farm.θ
abbrev crease := env.farm.crease
abbrev pinned := env.farm.pinned
abbrev K := env.farm.K
abbrev circuit := env.plan.circuit
abbrev design := env.plan.design

def job (P : ℝ) (tier : Hb.Tier := .top) : Hb.Job :=
  ⟨env.circuit, env.design, tier, P, env.θ.a, env.pinned⟩

end Env

namespace Site

variable (s : Site) (n m : ℕ) (g' : Cyl.Fabric) (program' : Hb.Program)

abbrev p := s.shell.p
abbrev g := s.shell.g
abbrev f := s.shell.f
abbrev P := s.shell.P
abbrev i := s.shell.i
abbrev fi := s.shell.fi
abbrev e := s.shell.e

def rep : Site := ⟨s.shell.rep n, s.program⟩
def move : Site := ⟨s.shell.move g', program'⟩

@[simp] lemma rep_shell : (s.rep n).shell = s.shell.rep n := rfl
@[simp] lemma rep_program : (s.rep n).program = s.program := rfl
@[simp] lemma move_shell : (s.move g' program').shell = s.shell.move g' := rfl
@[simp] lemma move_program : (s.move g' program').program = program' := rfl

@[simp] lemma rep_one : s.rep 1 = s := by simp [rep]
@[simp] lemma rep_rep : (s.rep n).rep m = s.rep (n * m) := by simp [rep]
@[simp] lemma move_self : s.move s.g s.program = s := by simp [move, g]

lemma rep_move : (s.rep n).move g' program' = (s.move g' program').rep n := rfl

end Site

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

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
