module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PackAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Slab coordinates

* Spacetime `trip` corresponding to `move`; Jacobian.
* Product charts (`panel`) and metric transitions.
* `precinct`: radius 1/3 disk in each panel; we get the solutions
  and estimates there. `core` is even smaller spatially.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set Pack
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
sb_fix_matrix

/-! ## Spatial matrices -/

namespace Reduction
open _root_.Matrix

def IsTurn (R : Mat 3 3) : Prop := Rᵀ * R = 1 ∧ R.det = 1

namespace IsTurn

variable {R S : Mat 3 3}

lemma one : IsTurn 1 := by simp [IsTurn]

lemma mul (h : IsTurn R) (k : IsTurn S) : IsTurn (R * S) :=
  ⟨by rw [transpose_mul, mul_assoc, ← mul_assoc Rᵀ, h.1, one_mul, k.1],
    by rw [det_mul, h.2, k.2, one_mul]⟩

lemma det_ne (h : IsTurn R) : R.det ≠ 0 := by rw [h.2]; exact one_ne_zero
lemma right (h : IsTurn R) : R * Rᵀ = 1 := mul_eq_one_comm.mp h.1
lemma transpose (h : IsTurn R) : IsTurn Rᵀ :=
  ⟨by rw [transpose_transpose, h.right], by rw [det_transpose, h.2]⟩

lemma inv (h : IsTurn R) : R⁻¹ = Rᵀ := Matrix.inv_eq_left_inv h.1

end IsTurn

/-- Extend a spatial matrix with the identity on time. -/
def block (R : Mat 3 3) : Mat 4 4 :=
  Matrix.of (Fin.cons (tx 1 0) (fun i => tx 0 (R i)))

variable (R S : Mat 3 3)

@[simp] lemma block_tt : block R 0 0 = 1 := rfl
@[simp] lemma block_tx (i : Fin 3) : block R 0 i.succ = 0 := by simp [block]
@[simp] lemma block_xt (i : Fin 3) : block R i.succ 0 = 0 := by simp [block]
@[simp] lemma block_xx (i j : Fin 3) : block R i.succ j.succ = R i j := by simp [block]

lemma block_one : block 1 = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.one_apply, eq_comm]

lemma block_mul : block (R * S) = block R * block S := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

lemma block_transpose : block Rᵀ = (block R)ᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

lemma block_mulVec (x : V 4) : block R *ᵥ x = tx (x 0) (R *ᵥ sp x) := by
  funext i
  change ∑ j, block R i j * x j = _
  rw [Fin.sum_univ_succ]
  cases i using Fin.cases <;> simp
  rfl

lemma block_mulVec_tx (t : ℝ) (x : V 3) : block R *ᵥ tx t x = tx t (R *ᵥ x) := by
  rw [block_mulVec, sp_tx]; rfl

lemma block_det : (block R).det = R.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp
  congr 1

lemma block_inv (h : R.det ≠ 0) : block R⁻¹ = (block R)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← block_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), block_one]

lemma cd_block {n : ℕ∞ω} : ContDiff ℝ n block := by
  rw [contDiff_matrix]
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [contDiff_const]
  exact (contDiff_id (𝕜 := ℝ) (E := Mat 3 3) (n := n)).matrix_elem _ _

end Reduction

open _root_.Filter Reduction

variable {Y : Mfd 3} [Pack Y]

/-! ## Extended transition -/

namespace Pack

def trip (i j : Disk Y) (z : V 4) : V 4 := tx (z 0) (move i j (sp z))

section
variable (i j : Disk Y) (z : V 4)

lemma trip_cd : ContDiff ℝ ∞ (trip i j) :=
  (contDiff_apply ℝ ℝ 0).tx ((move_cd i j).comp contDiff_sp)

@[simp] lemma trip_zero : trip i j z 0 = z 0 := rfl
@[simp] lemma sp_trip : sp (trip i j z) = move i j (sp z) := sp_tx ..
lemma trip_tx (t x) : trip i j (tx t x) = tx t (move i j x) := by rw [trip, sp_tx, tx_zero]

lemma jacmat_block {f : V 3 → V 3} (h : DifferentiableAt ℝ f (sp z)) :
    jacmat (fun w : V 4 => tx (w 0) (f (sp w))) z = block (jacmat f (sp z)) := by
  have hs := h.hasFDerivAt.comp z (spCLM 3).hasFDerivAt
  have ht := (txCLE 3).hasFDerivAt.comp z ((hasFDerivAt_apply 0 z).prodMk hs)
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [block_mulVec, jacmat_mulVec, jacmat_mulVec]
  exact DFunLike.congr_fun ht.fderiv _

lemma trip_jac :
    jacmat (trip i j) z = block (jmat i j (sp z)) :=
  jacmat_block z (move_diff i j _)

lemma trip_det_ne : (jacmat (trip i j) z).det ≠ 0 := by
  rw [trip_jac, block_det]; exact jmat_det_ne i j _

end

lemma cross.near {i j : Disk Y} {z : V 4} (h : cross i j (sp z)) :
    ∀ᶠ w in 𝓝 z, cross i j (sp w) :=
  continuous_sp.continuousAt.eventually h.eventually

end Pack

/-! ## Product coordinates -/

variable {i j : Disk Y} {z : V 4} {y : ℝ × Y}

lemma stage_reg (Y : Mfd 3) [Pack Y] : Reg (Stage Y) ∞ :=
  reg_line.prod reg

lemma preferred_panel (y : ℝ × Y) :
    panel (pref y.2) = (Stage Y).chart y := by
  rw [panel, pref_eq]

lemma panel_isChart (i : Disk Y) : IsChart (Stage Y) ∞ (panel i) :=
  (reg_line.isChart _).prod (patch_isChart i)

-- The product convention is tx (the Fin index arithmetic may not
-- compute definitionally in the tail).

private lemma snd_vprod (z : V 4) : ((vprod 1 3).symm z).2 = sp z := by
  ext i
  fin_cases i <;> rfl

lemma panel_apply (i : Disk Y) (y : ℝ × Y) :
    panel i y = tx y.1 (patch i y.2) := by
  apply (vprod 1 3).symm.injective
  change (vprod 1 3).symm (vprod 1 3 _) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  refine Prod.ext ?_ ?_
  · ext i; fin_cases i; rfl
  · rw [snd_vprod, sp_tx]; rfl

lemma panel_symm (i : Disk Y) (z : V 4) :
    (panel i).symm z = (z 0, (patch i).symm (sp z)) := by
  rw [← snd_vprod]; rfl

lemma panel_source : y ∈ (panel i).source ↔ y.2 ∈ (patch i).source :=
  ⟨fun h => h.1.2, fun h => ⟨⟨trivial, h⟩, trivial⟩⟩

lemma panel_target : z ∈ (panel i).target ↔ sp z ∈ (patch i).target := by
  rw [← snd_vprod]
  exact ⟨fun h => h.2.2, fun h => ⟨trivial, trivial, h⟩⟩

lemma trip_panel (hi : y.2 ∈ (patch i).source) (hj : y.2 ∈ (patch j).source) :
    trip i j (panel i y) = panel j y := by
  rw [panel_apply, panel_apply, trip_tx, move_patch hi hj]

lemma panel_symm_trip (h : cross i j (sp z)) :
    (panel j).symm (trip i j z) = (panel i).symm z := by
  rw [panel_symm, trip_zero, sp_trip, h.symm_eq, panel_symm]

lemma trip_box (h : cross i j (sp z)) (hz : z ∈ box i) :
    trip i j z ∈ box j :=
  ⟨hz.1, by rw [sp_trip]; exact h.mem⟩

/-! ### Metric transition -/

lemma formula_pref (g : MetricField Y) (y : ℝ × Y) :
    formula g (pref y.2) (panel (pref y.2) y) = g y := by
  unfold formula Mfd.inChart Mfd.pullback
  rw [preferred_panel, jac_chart_symm, ((Stage Y).chart y).left_inv ((Stage Y).mem y), pull_one]

lemma formula_cross (g : MetricField Y) (h : cross i j (sp z)) :
    pull (formula g j (trip i j z)) (block (jmat i j (sp z))) =
      formula g i z := by
  have he : (panel j).symm ∘ trip i j =ᶠ[𝓝 z] (panel i).symm :=
    h.near.mono fun _ => panel_symm_trip
  have hh : trip i j z ∈ (panel j).target := by
    rw [panel_target, sp_trip]; exact h.mem
  unfold formula Mfd.inChart Mfd.pullback
  rw [← pull_mul, ← trip_jac, jacmat_eq_jac,
    ← jac_comp z (((panel_isChart j).symm_cdAt hh).of_le (by simp))
      (cdAt_flat_iff.mpr ((trip_cd i j).contDiffAt.of_le (by simp))),
    jac_congr he, panel_symm_trip h]

lemma formula_trip (g : MetricField Y) (h : cross i j (sp z)) :
    Coord.pullback (trip i j) (formula g j) =ᶠ[𝓝 z] formula g i := by
  refine h.near.mono fun w hw => ?_
  rw [Coord.pullback, trip_jac, formula_cross g hw]

lemma formula_at (g : MetricField Y) {p : Y} (hi : p ∈ (patch i).source) (t) :
    formula g i (tx t (patch i p)) =
      pull (g (t, p)) (block (jmat i (pref p) (patch i p))) := by
  rw [← formula_pref g (t,p), panel_apply]
  change _ = pull (formula g (pref p) (tx t (patch (pref p) p))) _
  have h : cross i (pref p) (sp (tx t (patch i p))) := by
    rw [sp_tx]
    exact cross_patch hi (pref_mem p)
  rw [← formula_cross g h, sp_tx, trip_tx, move_patch hi (pref_mem p)]

lemma Gas.onStage {g : MetricField Y} {f} (h : Gas g f) : OnStage g where
  cd := h.cd
  symm hz := (h.sliced hz).isSymm
  sliced hz := h.sliced hz.2

lemma OnStage.smooth {g : MetricField Y} (h : OnStage g) (hz : z ∈ box i) :
    Coord.IsMetricAt ∞ (formula g i) z :=
  ⟨h.cd hz.2,
    (continuous_sp.continuousAt.eventually ((patch i).open_target.eventually_mem hz.2)).mono
      (fun _ => h.symm), (h.sliced hz).det_ne⟩

/-! ## Nested districts -/

abbrev precinct (i : Disk Y) := disk i (1 / 3)

lemma precinct_open (i : Disk Y) : IsOpen (precinct i) := disk_open ..

lemma quarter_precinct : closedDisk i (1 / 4) ⊆ precinct i := closedDisk_disk (by norm_num)

lemma precinct_patch : precinct i ⊆ (patch i).target := disk_target (by norm_num)

lemma precinct_target (h : sp z ∈ precinct i) : z ∈ (panel i).target :=
  panel_target.mpr (precinct_patch h)

lemma plank_mono {K U} (h : K ⊆ U) : plank K ⊆ plank U := fun _ m => ⟨m.1, h m.2⟩

lemma plank_compact {K} (h : IsCompact K) : IsCompact (plank K) :=
  (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod h)

lemma precinct_box : plank (precinct i) ⊆ box i := plank_mono precinct_patch

lemma core_precinct : core i ⊆ plank (precinct i) := plank_mono quarter_precinct

lemma core_box : core i ⊆ box i := core_precinct.trans precinct_box

lemma compact_core (i : Disk Y) : IsCompact (core i) :=
  plank_compact (closedDisk_compact ..)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
