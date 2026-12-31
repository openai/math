module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.IVPairSwitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Full expanding chart

Use the shrinking chart after mirror reversal; negate chamber time to
evolve towards expansion. The transition here is needed only on a collar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Real World PRS
open scoped Topology ContDiff

variable {p u : V 4}

/-- Selected expanding chart for the F chamber. -/
abbrev Ch.f := Ch.expanding true

def ofF := place .f
def toF := coords .f

lemma place_f : place .f = ofF := rfl
lemma coords_f : coords .f = toF := rfl

lemma ofF_eq : ofF = into true ∘ revT := rfl

lemma ofF_mem (u : V 4) : ofF u ∈ domD := place_mem .f _

lemma ofF_ne (u : V 4) : ofF u ≠ 0 := place_ne .f _

@[simp] lemma toF_ofF (u : V 4) : toF (ofF u) = u := coords_place .f _

lemma ofF_toF (h : p ∈ domD) : ofF (toF p) = p := place_coords (c := .f) h

lemma contDiff_ofF : ContDiff ℝ ∞ ofF := contDiff_place .f

lemma contDiffAt_toF (h : p ∈ domD) : ContDiffAt ℝ ∞ toF p :=
  contDiffAt_coords (c := .f) h

lemma ofF_shift (u : V 4) (a : ℝ) : ofF (u + tx a 0) = exp a • ofF u := by
  rw [ofF, place_shift, Ch.sgn, one_mul]

lemma ofF_switchI (h : OnBelt (rad (sp u))) : ofF (switchI u) = ofI u := by
  have hpos : 0 < rad (sp u) := lt_trans (by norm_num) h.1
  have he : revT (switchI u) = across u := by
    rw [across_collar ⟨le_trans (by norm_num) h.1.le, h.2.le.trans (by norm_num)⟩,
      switchI, revT_tx, radClock_eq (le_trans (by norm_num) h.1.le),
      invertR_formula (le_trans (by norm_num) h.1.le), rflip]
    rw [neg_sub, div_div]
    ring_nf
  rw [ofF_eq, Function.comp_apply, he]
  exact into_other false (rad_pos_iff.mp hpos)

lemma ofI_switchF (h : OnBelt (radF (sp u))) : ofI (switchF u) = ofF u := by
  have h' : OnBelt (rad (sp (switchF u))) := rad_switchF h ▸ h
  rw [← ofF_switchI h', switchI_switchF h]

lemma toI_ofF (h : OnBelt (radF (sp u))) : toI (ofF u) = switchF u := by
  rw [← ofI_switchF h, toI_ofI]

lemma toF_ofI (h : OnBelt (rad (sp u))) : toF (ofI u) = switchI u := by
  rw [← ofF_switchI h, toF_ofF]

variable {r : ℝ}

lemma F_other_le (h : OnBelt r) :
    (ofF u ∈ domI ∧ rad (sp (toI (ofF u))) ≤ r) ↔ radF (sp u) ≤ r := by
  have h' := other_le (show r ∈ Icc 0.110 0.1425 from
    ⟨le_trans (by norm_num) h.1.le, h.2.le.trans (by norm_num)⟩) true (revT u)
  rw [radF_le_iff (lt_trans (by norm_num) h.1) (h.2.le.trans (by norm_num)), rflip]
  rw [sp_revT, show (0.125 : ℝ)^2 = 0.015625 by norm_num] at h'
  exact h'

lemma F_other_lt (h : OnBelt r) :
    (ofF u ∈ domI ∧ rad (sp (toI (ofF u))) < r) ↔ radF (sp u) < r := by
  have h' := other_lt (show r ∈ Icc 0.110 0.1425 from
    ⟨le_trans (by norm_num) h.1.le, h.2.le.trans (by norm_num)⟩) true (revT u)
  rw [radF_lt_iff (lt_trans (by norm_num) h.1) (h.2.le.trans (by norm_num)), rflip]
  rw [sp_revT, show (0.125 : ℝ)^2 = 0.015625 by norm_num] at h'
  exact h'

lemma lat_ofF_le (hr : 0.126 ≤ r) (hr' : r ≤ 0.14) :
    lat (ofF u) ≤ cut r ↔ radF (sp u) ≤ r := by
  have hz := radiusAt_half.le.trans hr
  rw [← F_other_le ⟨by linarith, by linarith⟩, ← lat_ofI_le hz]
  constructor
  · intro h
    have hm := mem_domI_of_lat (ofF_ne _) (h.trans_lt (cut_lt_one (by linarith)))
    exact ⟨hm, by rwa [ofI_toI hm]⟩
  · rintro ⟨hm,h⟩; rwa [ofI_toI hm] at h

lemma le_lat_ofF (hr : 0.126 ≤ r) (hr' : r ≤ 0.14) :
    cut r ≤ lat (ofF u) ↔ r ≤ radF (sp u) := by
  have hz := radiusAt_half.le.trans hr
  rw [← not_lt, ← not_lt (a := radF (sp u)), ← F_other_lt ⟨by linarith, by linarith⟩,
    ← not_le (a := r), ← le_lat_ofI hz, not_le, not_iff_not]
  constructor
  · intro h
    have hm := mem_domI_of_lat (ofF_ne _) (h.trans (cut_lt_one (by linarith)))
    exact ⟨hm, by rwa [ofI_toI hm]⟩
  · rintro ⟨hm,h⟩; rwa [ofI_toI hm] at h

lemma ofF_time (h : 0.126 ≤ radF (sp u)) :
    ofF u 0 = exp (u 0) := by
  have hr : rad (sp (revT u)) ≤ radiusAt (-1 / 2) := by
    rw [le_radF_iff (by norm_num) (by norm_num)] at h
    rw [sp_revT]
    refine h.trans ?_
    simp only [rflip, radiusAt, rim]
    linarith [Real.add_one_le_exp (-1 / 2 / 100)]
  change turn true (ofI (revT u)) 0 = _
  rw [turn_time, ofI_left hr, Pi.smul_apply, tx_zero, revT_zero]
  simp

/-! Cover by paired chambers and coordinate action of scaling. -/

lemma toF_exp_smul (hp : p ∈ domD) (a : ℝ) :
    toF (exp a • p) = tx (toF p 0 + a) (sp (toF p)) := by
  rw [← ofF_toF hp, ← ofF_shift, toF_ofF, toF_ofF]
  rw [← add_zero (sp (toF p)), tx_add, tx_sp]

lemma mem_domD_of_cut_le (h : cut r ≤ lat p) : p ∈ domD :=
  .inr (pos_of_lat_pos ((cut_pos _).trans_le h))

lemma pair_cover (hp : p ∈ X) (hr : 0.126 ≤ r) (hr' : r ≤ 0.14) :
    p ∈ domI ∧ rad (sp (toI p)) ≤ r ∨ p ∈ domD ∧ r ≤ radF (sp (toF p)) := by
  rcases le_total (lat p) (cut r) with h|h
  · have hd := mem_domI_of_lat hp (h.trans_lt (cut_lt_one (by linarith)))
    left; refine ⟨hd, ?_⟩
    rwa [← lat_ofI_le (radiusAt_half.le.trans hr), ofI_toI hd]
  · have hd := mem_domD_of_cut_le h
    right; refine ⟨hd, ?_⟩
    rwa [← le_lat_ofF hr hr', ofF_toF hd]

/-! Relation to shrinking-chart metrics by mirror reversal. -/

open scoped Matrix Matrix.Norms.Elementwise

abbrev geP := back .f

abbrev frameF := frame .f

theorem geP_mirror (g : Fabric) : geP g = revMet (gi (PRS.face true g)) := by
  funext u
  apply smul_right_inj (exp_pos (2 * scaleLog .f u)).ne' |>.mp
  rw [geP, exp_back, Coord.pullback, place_f, ofF_eq,
    jacmat_comp (PRS.diff_into _ _) (contDiff_revT.differentiable (by simp) _),
    jac_revT, Function.comp_apply, pull_mul, PRS.pull_into, smul_pull, revMet]
  simp [scaleLog]

theorem gi_mirror (g : Fabric) : gi g = revMet (geP (PRS.face true g)) := by
  rw [geP_mirror, PRS.face_face, revMet_revMet]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
