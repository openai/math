module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Boundary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Focus
import Mathlib.Topology.Instances.RealVectorSpace

/-!
Chart substitution agrees inside with evaluation, by disk-local substitution.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart

open Filter
open scoped Topology

open CategoryTheory P3.Vol P3.Germ P3.ArcCat Depth.Lv

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  [Linear ℝ C] [CostLinear ℝ C] [Linear ℂ C] [CostLinear ℂ C]
  {A B : C} {f : Series A B}

public lemma hasSum_subst (r : ℝ) (hf : IsEntire f) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n => w^n • subst r f n) (Formal.eval f (g r w)) := by
  let D : Disk := ⟨0, ‖w‖, by positivity⟩
  let H : Hol D := ⟨g r, fun z hz => analyticAt_g _ (by
    refine lt_of_le_of_lt ?_ hw
    simpa [D] using Disk.mem.mp hz)⟩
  have e : subst r f = H.focus f := by
    rw [H.focus_eq]
    apply Formal.ext
    intro n
    rw [subst_eq]
    simp only [substTaylor,tcoef,H,D,g_zero,sub_zero,Formal.center_zero_one]
    apply Finset.sum_congr rfl
    intro k _
    rw [← coe_jet]
    exact (IsScalarTower.algebraMap_smul ℂ (jet ..) _).symm
  have hm : w ∈ D.set := Disk.mem.mpr (by simp [D])
  rw [e, ← show run D (H.focus f) w = _ from (H.run_focus hf hm).self_of_nhds]
  simpa [run,D] using (H.local_focus hf).hasSum_eval (show ‖w‖ ≤ D.r from le_rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart
