module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Cruise
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTuneGatePatchSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEventAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Sill atlas shared by afterglow and the twist proofs

In physical units, at an interaction cell. Uses ordinary chart regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist

set_option autoImplicit false
noncomputable section
open scoped Dominance Price VDom

open Fifth

theorem local_wander {F : CoordMap} {x z : ℋ (X 4)} {d : ℝ}
    (h : Sill.Regular F z) (hx : Cv (x - z) 0) (hd : 0 ≤ d) :
    K.Wander d (-d) F x := by
  have slow : K.Wander 0 0 F x := by
    simpa only [Scale.Wander, Real.rpow_zero] using!
      Gauge.Drift.of_ordinary (P := K.g) (h.drift hx)
  exact slow.kpay hd (by simp)

variable [Epoch] [BeamOK] [GatePatches]

/-- Gate interaction atlas (in physical rather than width units).
Shared by the motion argument and the afterglow obstacle test,
so that their trial velocities are in exactly the same chart. -/
public theorem Atlas.sill {g : ℋ Gate} (hg : OnBoard g) (i : ℋ ℤ) :
    Atlas (Cell.gate g i) a (sillAt g.addr i).inv (sillAt g.addr i).coords := by
  have : Ladder := inferInstance
  let S : ℋ Sill := sillAt g.addr i
  have patch : Sill.Patch S (ER.tensor g0) := GatePatches.patch i (hg.mono Layout.addr_mem)
  have near {x : ℋ (X 4)} (hx : Here (Cell.gate g i) x) : K.Fine 0 (x - S.x) :=
    ((Cell.view_loc (.all rfl) hx).congr (.all (congrArg _ (event_gate ..)))).fine (by price only)
  have cx {x : ℋ (X 4)} (fx : K.Fine 0 (x - S.x)) : Cv (x - S.x) 0 := by
    rw [cv_zero_iff]
    dominance only [fx]
  have cy {x r : ℋ (X 4)} (hx : Here (Cell.gate g i) x) (hr : K.Fine a (r - S.coords x)) :
      Cv r 0 := by
    have h := wander_fine (fun _ he => local_wander patch.regular (cx he) le_rfl) (near hx)
    rw [cv_zero_iff]
    have center : Ev (S.coords S.x = 0) := patch.normal.mono fun h => h.center
    vdom [center, h, hr]
  refine ⟨le_rfl, by price only, fun hx => patch.left (cx (near hx)),
    fun hx hr => patch.right (cy hx hr),
    fun hx _ hy => local_wander patch.regular (cx (near hx)) (by price only [hy]),
    fun hx hr _ hy => local_wander patch.inv (by simpa using cy hx hr) (by price only [hy]), ?_⟩
  intro x hx
  have cy' := cy hx (r := S.coords x) .stay
  have h := patch.inv.at_of (y := S.coords x) (by simpa using cy')
  change K.Lo 0 (jac S.inv (S.coords x)).det
  vdom [h.det]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist
