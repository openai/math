module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelReading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.LinOrbit

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelDynamics -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondELinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

-- internal

/-!
# Constraint vanishing on unstable solutions

Evaluate the linearized constraint at any point. This gives a linear
observable on the unstable subspace. Its echoes decay by the
constraint-wave estimate; thus it vanishes. Likewise periodic solutions
have zero constraint by the same decay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good

set_option autoImplicit false

public section
noncomputable section

open Cyl Aug ER Set Filter Topology

variable {c : Source.Config} [c.Ready] {s : Station c} (h : s.Good)

-- begin internal

section
open scoped Source.Config

local notation "S" => (s.orbit.law)
local notation "g₀" => (s.orbit.g)

include h

private theorem C_shift (u : TenF) (i : ℤ) :
    shift (i*s.L) ((S).linC g₀ u) = (S).linC g₀ (shift (i*s.L) u) :=
  ((h.host.settings.periodic.move 0 h.pos i).linC
    (.of_eq (funext (h.solves.periodic.g.int_mul i))) (.shifted u)).shift_eq

variable {x z : Run c ℝ} {f : Feed ℝ} {y : X 4}

private theorem reg_g (hx : s.orbit.Reg univ c.W x) {n : ℕ∞} (hn : n ≤ 40) :
    COn n x.g (tube 1) := by
  rw [← h.lab_univ]
  exact fun y hy => CAt.lower (hx.g _ hy) (hn.trans (by budget c []))

private theorem same_C (hx : s.orbit.Reg univ c.W x) (hz : s.orbit.Reg univ c.W z)
    (he : s.orbit.Same univ x z) (hy : y ∈ tube 1) :
    (S).linC g₀ x.g y = (S).linC g₀ z.g y := by
  have e : EqOn x.g z.g (tube 1) := h.lab_univ ▸ he.g
  apply h.bg.desk.linC_congr hy (h.reg_g hx (by decide) _ hy) (h.reg_g hz (by decide) _ hy)
    (mem_of_superset self_mem_nhdsWithin e)
  exact fun _ hy _ => e (h.bg.desk.rep_subset hy)

private theorem fades (hx : s.orbit.Lin univ f x) (hf : EqOn f.force 0 (tube 1))
    (hy : y ∈ tube 1) :
    Tendsto (fun n : ℕ => (S).linC g₀ (shift (n*s.L) x.g) y) atTop (𝓝 0) := by
  have hv : EqOn ((S).linF g₀ x.g) 0 (tube 1) :=
    fun _ hz => (hx.wave (h.lab_univ.symm ▸ hz)).trans (hf hz)
  apply (h.bg.lin_echo (h.reg_g hx.reg le_rfl) hv hy).congr
  intro n
  have e := congrFun (h.C_shift x.g n) y
  rw [Int.cast_natCast] at e
  exact e

end

-- end internal

include h

/-- Linearized constraint on unstable continuations. -/
theorem continued_linC (b : s.U) :
    EqOn (s.orbit.law.linC s.orbit.g (s.orbit.continued b).g) 0 (Cyl.tube 1) := /-impl-/ by
  intro y hy
  have hd := h.host.dynamics
  have hr a := (hd.continued a).lin.reg
  have hg a := h.reg_g (hr a) (n := 1) (by decide)
  let L : s.U →ₗ[ℝ] X 4 := {
    toFun := fun a => s.orbit.law.linC s.orbit.g (s.orbit.continued a).g y
    map_add' := fun a b =>
      (h.same_C (hr _) ((hr a).add (hr b)) (hd.continued_add ..) hy).trans
        (h.bg.desk.linC_add (hg a) (hg b) hy)
    map_smul' := fun r a =>
      (h.same_C (hr _) ((hr a).smul r) (hd.continued_smul ..) hy).trans
        (ER.Studio.linC_smul ..)
  }
  have ht : Tendsto (fun n : ℕ => L ((s.orbit.act ^ n) b)) atTop (𝓝 0) := by
    apply (h.fades (hd.continued b).lin (fun _ _ => rfl) hy).congr
    intro n
    have e := h.same_C (((hd.continued b).lin.shift h.host n (fun _ _ => mem_univ _)).reg)
      (hr _) (hd.continued_echo b n) hy
    rw [Int.cast_natCast, zpow_natCast] at e
    exact e
  funext i
  exact hd.observe ((LinearMap.proj i).comp L) b
    ((continuous_apply i).continuousAt.tendsto.comp ht)

/-- Likewise for periodic solutions with no forcing in the interior. -/
theorem linOrbit_linC {u : Feed ℝ} {x : Run c ℝ}
    (hx : s.orbit.LinOrbit u x) (hu : EqOn u.force 0 (Cyl.tube 1)) :
    EqOn (s.orbit.law.linC s.orbit.g x.g) 0 (Cyl.tube 1) := /-impl-/ by
  intro y hy
  refine tendsto_nhds_unique tendsto_const_nhds ((h.fades hx.lin hu hy).congr fun n => ?_)
  rw [show shift (n*s.L) x.g = x.g from funext (hx.g.nat_mul n)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good
