module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Coordinate data as function of first jet
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

variable {g : Field4} {t : ℝ} {x : X 3}

/-- Formula for induced slice data (in this project's sign convention,
`kᵢⱼ = lapse × Γ⁰ᵢⱼ`). See also `induced_cons` (in InducedAPI):
`data` agrees here with the general definition `induced`. -/
theorem data_eq (hg : Temporal (g (X.cons t x))) :
    data g t x =
      ((g (X.cons t x)).slice, (g (X.cons t x)).lapse • (christ g (X.cons t x) 0).slice) := /-impl-/ by
  have d (i : Fin 3) : pd i (X.cons t) = fun _ => axis (X 4) i.succ := by
    funext y
    rw [pd, ← jac_mv, jac_cons_mv]
    change X.cons 0 (Pi.single i 1) = Pi.single i.succ (1 : ℝ)
    funext j
    cases j using Fin.cases <;> simp [Pi.single_apply, Ne.symm (Fin.succ_ne_zero i)]
  rw [data, pullMetric_cons]
  congr 1
  funext i j
  simp only [second, d, hg.bil_normal, Mat.bil_axis_axis]
  simp [pd, Mat.slice]

/-- Smooth formula for data in terms of the first jet. -/
theorem data_jet :
    ∃ f : Mat 4 × (X 4 →L[ℝ] Mat 4) → Mat 3 × Mat 3,
      (∀ p, Temporal p.1 → CAt ⊤ f p) ∧
      ∀ (g : Field4) (t : ℝ) (x : X 3), Temporal (g (X.cons t x)) →
        data g t x = f (g (X.cons t x), fderiv ℝ g (X.cons t x)) := /-impl-/ by
  let d (p : Mat 4 × (X 4 →L[ℝ] Mat 4)) i := p.2 (axis (X 4) i)
  let c (p : Mat 4 × (X 4 →L[ℝ] Mat 4)) : Mat 4 :=
    fun i j => ∑ l, p.1.inv 0 l * (d p i j l + d p j i l - d p l i j) / 2
  refine ⟨fun p => (p.1.slice, p.1.lapse • (c p).slice), ?_,
    fun _ _ _ hg => data_eq hg⟩
  intro p hp
  have hd i j l : CAt ⊤ (fun p => d p i j l) p :=
    contDiffAt_pi.mp (contDiffAt_pi.mp
      (contDiffAt_snd.clm_apply contDiffAt_const) j) l
  have hi := (Mat.smoothAt_inv hp.lorentz.det).comp (f := Prod.fst) p contDiffAt_fst
  have hc : CAt ⊤ c p :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ContDiffAt.sum fun l _ =>
      ((contDiffAt_pi.mp (contDiffAt_pi.mp hi 0) l).mul
        (((hd i j l).add (hd j i l)).sub (hd l i j))).div_const 2
  exact ((Mat.slice_reg _).comp (f := Prod.fst) p contDiffAt_fst).prodMk
    ((hp.lapse_reg.comp (f := Prod.fst) p contDiffAt_fst).smul ((Mat.slice_reg _).comp p hc))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc
