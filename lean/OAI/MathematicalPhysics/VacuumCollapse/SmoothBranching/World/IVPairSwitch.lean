module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVPairRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Switch

/-!
# Switching ball coordinates

These are smooth maps extended off the collar. Only on the collar are they
inverse and used as coordinate changes. The suffix gives the *source*
chamber, I for shrinking and F for expanding.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

def invertR (x : V 3) := (radF x / softRad x) • x

/-- Clock change on the expanding collar, in expanding coordinates. -/
def radClockF (x : V 3) := radClock (invertR x)

def switchI (p : V 4) := tx (radClock (sp p) - p 0) (invertR (sp p))

def switchF (p : V 4) := tx (radClockF (sp p) - p 0) (invertR (sp p))

lemma contDiff_invertR : ContDiff ℝ ∞ invertR :=
  (contDiff_radF.div contDiff_softRad fun x => (softRad_pos x).ne').smul contDiff_id

lemma contDiff_radClockF : ContDiff ℝ ∞ radClockF :=
  contDiff_radClock.comp contDiff_invertR

abbrev OnBelt (r : ℝ) := r ∈ Ioo 0.111 0.141

variable {x : V 3}

lemma invertR_formula (h : 0.089 ≤ rad x) :
    invertR x = (rflip (rad x) / rad x) • x := by
  rw [invertR, radF_eq h, softRad_eq h]

lemma rad_invertR' (h : 0.089 ≤ rad x) : rad (invertR x) = radF x := by
  have hp : 0 < rad x := by linarith
  rw [invertR, rad_smul, softRad_eq h, abs_of_pos (div_pos (radF_pos x) hp),
    div_mul_cancel₀ _ hp.ne']

private lemma bothI (h : OnBelt (rad x)) : 0.089 ≤ rad x ∧ 0.089 ≤ radF x :=
  ⟨le_trans (by norm_num) h.1.le, (le_radF_iff (by norm_num) (by norm_num)).mpr
    (h.2.le.trans (by norm_num [rflip]))⟩

private lemma bothF (h : OnBelt (radF x)) : 0.089 ≤ rad x ∧ 0.089 ≤ radF x :=
  ⟨(le_rad_of_radF_le (h.2.le.trans (by norm_num))).le, le_trans (by norm_num) h.1.le⟩

lemma rad_invertR (h : OnBelt (radF x)) : rad (invertR x) = radF x :=
  rad_invertR' (bothF h).1

lemma radF_invertR (h : OnBelt (rad x)) : radF (invertR x) = rad x := by
  obtain ⟨a,b⟩ := bothI h
  rw [radF_eq ((rad_invertR' a).symm ▸ b), rad_invertR' a, radF_eq a, rflip_rflip]

private lemma invertR_twice (h : 0.089 ≤ rad x ∧ 0.089 ≤ radF x) :
    invertR (invertR x) = x := by
  obtain ⟨a,b⟩ := h
  rw [invertR_formula ((rad_invertR' a).symm ▸ b), rad_invertR' a, invertR_formula a, smul_smul,
    radF_eq a, rflip_rflip, div_mul_div_cancel₀, div_self, one_smul]
  · linarith
  · exact (rflip_pos (by linarith)).ne'

lemma invertR_twice_I (h : OnBelt (rad x)) : invertR (invertR x) = x :=
  invertR_twice (bothI h)

lemma invertR_twice_F (h : OnBelt (radF x)) : invertR (invertR x) = x :=
  invertR_twice (bothF h)

lemma contDiff_switchI : ContDiff ℝ ∞ switchI := by
  have hp : ContDiff ℝ ∞ (sp : V 4 → V 3) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ
  exact (txCLE 3).contDiff.comp <|
    ((contDiff_radClock.comp hp).sub (contDiff_apply ℝ ℝ 0)).prodMk (contDiff_invertR.comp hp)

lemma continuous_switchI : Continuous switchI := contDiff_switchI.continuous

@[simp] lemma switchI_tx (t : ℝ) (x : V 3) :
    switchI (tx t x) = tx (radClock x - t) (invertR x) := by simp [switchI]

lemma switchI_time (p : V 4) : switchI p 0 = radClock (sp p) - p 0 := rfl

lemma sp_switchI (p : V 4) : sp (switchI p) = invertR (sp p) := sp_tx _ _

lemma switchI_add {v : V 4} (hv : sp v = 0) (p : V 4) :
    switchI (p + v) = switchI p - v := by
  have he : sp (p + v) = sp p := show sp p + sp v = _ by rw [hv, add_zero]
  ext i
  cases i using Fin.cases with
  | zero => rw [switchI_time, he, Pi.add_apply, Pi.sub_apply, switchI_time, sub_add_eq_sub_sub]
  | succ i =>
    change sp (switchI (p + v)) i = sp (switchI p) i - sp v i
    rw [sp_switchI, he, sp_switchI, hv, Pi.zero_apply, sub_zero]

lemma fderiv_switchI_eq {p q : V 4} (h : sp p = sp q) :
    fderiv ℝ switchI p = fderiv ℝ switchI q := by
  have hv : sp (p - q) = 0 := sub_eq_zero.mpr h
  rw [← add_sub_cancel q p, ← fderiv_comp_add_right]
  simp only [switchI_add hv, fderiv_sub_const]

lemma contDiff_switchF : ContDiff ℝ ∞ switchF := by
  have hp : ContDiff ℝ ∞ (sp : V 4 → V 3) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ
  exact (txCLE 3).contDiff.comp <|
    ((contDiff_radClockF.comp hp).sub (contDiff_apply ℝ ℝ 0)).prodMk (contDiff_invertR.comp hp)

lemma continuous_switchF : Continuous switchF := contDiff_switchF.continuous

@[simp] lemma switchF_tx (t : ℝ) (x : V 3) :
    switchF (tx t x) = tx (radClockF x - t) (invertR x) := by simp [switchF]

lemma switchF_time (p : V 4) : switchF p 0 = radClockF (sp p) - p 0 := rfl

lemma sp_switchF (p : V 4) : sp (switchF p) = invertR (sp p) := sp_tx _ _

lemma switchF_add {v : V 4} (hv : sp v = 0) (p : V 4) :
    switchF (p + v) = switchF p - v := by
  have he : sp (p + v) = sp p := show sp p + sp v = _ by rw [hv, add_zero]
  ext i
  cases i using Fin.cases with
  | zero => rw [switchF_time, he, Pi.add_apply, Pi.sub_apply, switchF_time, sub_add_eq_sub_sub]
  | succ i =>
    change sp (switchF (p + v)) i = sp (switchF p) i - sp v i
    rw [sp_switchF, he, sp_switchF, hv, Pi.zero_apply, sub_zero]

lemma fderiv_switchF_eq {p q : V 4} (h : sp p = sp q) :
    fderiv ℝ switchF p = fderiv ℝ switchF q := by
  have hv : sp (p - q) = 0 := sub_eq_zero.mpr h
  rw [← add_sub_cancel q p, ← fderiv_comp_add_right]
  simp only [switchF_add hv, fderiv_sub_const]

variable {p : V 4}

lemma rad_switchF (h : OnBelt (radF (sp p))) : rad (sp (switchF p)) = radF (sp p) := by
  rw [sp_switchF, rad_invertR h]

lemma radF_switchI (h : OnBelt (rad (sp p))) : radF (sp (switchI p)) = rad (sp p) := by
  rw [sp_switchI, radF_invertR h]

lemma radClockF_switchI (h : OnBelt (rad (sp p))) :
    radClockF (sp (switchI p)) = radClock (sp p) := by
  rw [sp_switchI, radClockF, invertR_twice_I h]

lemma radClock_switchF (p : V 4) : radClock (sp (switchF p)) = radClockF (sp p) := by
  rw [sp_switchF]; rfl

lemma switchF_switchI (h : OnBelt (rad (sp p))) : switchF (switchI p) = p := by
  rw [switchF, radClockF_switchI h, switchI_time, sp_switchI, invertR_twice_I h,
    sub_sub_cancel, tx_sp]

lemma switchI_switchF (h : OnBelt (radF (sp p))) : switchI (switchF p) = p := by
  rw [switchI, radClock_switchF, switchF_time, sp_switchF, invertR_twice_F h,
    sub_sub_cancel, tx_sp]

open Filter
open scoped Topology

lemma eventually_beltI (h : OnBelt (rad (sp p))) :
    ∀ᶠ z in 𝓝 p, OnBelt (rad (sp z)) :=
  (continuous_rad.comp (show Continuous (sp : V 4 → V 3) from continuous_pi fun _ =>
    continuous_apply _)).continuousAt (isOpen_Ioo.mem_nhds h)

lemma eventually_beltF (h : OnBelt (radF (sp p))) :
    ∀ᶠ z in 𝓝 p, OnBelt (radF (sp z)) :=
  (continuous_radF.comp (show Continuous (sp : V 4 → V 3) from continuous_pi fun _ =>
    continuous_apply _)).continuousAt (isOpen_Ioo.mem_nhds h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
