module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Routes
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal

-- internal

/-!
# Calculus of the ray field in extended phase space
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Z

set_option autoImplicit false

public section

open Beat.Extensions StableAttractors.Extensions
open Ray

lemma reg_in (z : Z) : CAt ⊤ (fun y : Z => (y.time, y.phase)) z := /-impl-/ by
  unfold CAt time phase
  fun_prop

variable {z : Z} {G : X 4 → Mat 4}

lemma reg_ray (hg : TemporalAt ⊤ G z.1) (hn : z.2 ≠ 0) : CAt ⊤ (ray G) z := /-impl-/ by
  have ht : TemporalAt ⊤ G (event z.time z.phase) := by rwa [event_phase]
  have hr := rhs_reg (k := ⊤) (μ := 0) ht.temporal
    ((radicand_zero_pos ht.temporal).mpr hn) ht.smooth contDiffAt_const
  exact (reg_out _).bafter (contDiffAt_const.prodMk (hr.bafter (reg_in _) rfl)) rfl

lemma can.hasDerivAt {U} {t} (h : z.can G U t) :
    HasDerivAt (z.atTime G) ((z.atTime G t).ray G) t := /-impl-/ by
  rw [ray, time_atTime, phase_atTime]
  have d := h.seg.flows.hasDerivAt
  exact ((hasDerivAt_id t).xcons d.fst).prodMk d.snd

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Z
