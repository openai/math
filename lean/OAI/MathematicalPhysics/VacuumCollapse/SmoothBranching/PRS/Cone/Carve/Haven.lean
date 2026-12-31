module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.GasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DCloseAPI

/-!
# Gas hypotheses in the solo calendar
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Haven

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl Set Render Render.Gas
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Stat.D

variable {k n : ℕ} {d f : Seed} [GasTheory] (hd : Haven k n d f)
include hd

theorem lightLaw [StabilityAPI] : LightLaw d := by
  obtain ⟨_, hb⟩ := hd.fake_bounds (j := 0)
    (le_trans (by decide) hd.high) (le_trans (by decide) hd.high')
  refine ⟨hd.law.dilate_output, ?_, ?_, hd.law.dilate_dOutput⟩
  · intro e e' he he'
    rw [hd.law.dOutput_eq (srcG_valid.add_mem he he'),
      hd.law.dOutput_eq he, hd.law.dOutput_eq he']
    exact hb.law.add he he'
  · intro e he c
    rw [hd.law.dOutput_eq (srcG_valid.smul_mem c he), hd.law.dOutput_eq he]
    exact hb.law.smul he c

theorem cost [StabilityAPI] {j : ℕ} (hj : j + 8 ≤ k) (hj' : j + 8 ≤ n) :
    ∃ a, Calendar.Cost j d a := by
  obtain ⟨a, hb⟩ := hd.fake_bounds hj hj'
  refine ⟨a, ?_, fun e _ he hr => ?_⟩
  · change cdGauge j (output 1 d).2 a
    rw [hd.law.output_eq]
    exact hb.bound.2
  · change cdGauge j (dOutput 1 d e).2 _
    rw [hd.law.dOutput_eq he]
    exact (hb.d_bound he hr).2

theorem costH {s : ℝ} (hs : 0 ≤ s) (hk : gasBudget ⌈s⌉₊ ≤ k)
    (hn : ⌈s⌉₊ + 15 ≤ n) : ∃ a, Calendar.CostH s d a := by
  obtain ⟨a, _, hb⟩ := hd.smoothing s hs hk hn 1
  refine ⟨a, fun e _ he hr => ?_⟩
  rw [← hd.dg_one (he.imp fun _ => srcG_lower (by decide))]
  exact hb _ OutwardWeight.one _ _ he hr

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Haven
