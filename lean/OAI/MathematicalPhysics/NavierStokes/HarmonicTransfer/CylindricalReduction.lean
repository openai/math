module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation

/-!
# Cylindrical reductions

Elementary identities for reducing the angular mean to a rescaled axial
derivative. Also angular multipliers. We use "mean" for angular mean.
`red` is identity on the complementary `pane`, a rescaled axial
derivative on the mean. `gz` recovers the axial derivative after reduction.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open scoped FastPack
open Analysis.AsymptoticField

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X}

namespace TrigonometricField

theorem pd_bound_of_cap (v : X) {r : 𝓡} (hr : r ≠ 0)
    (hv : r⁻¹ • v ∈ b.cap) (f : TrigonometricField b) : ‖pd v f‖ ≤ ‖r‖ * ‖f‖ := by
  rw [← inv_mul_le_iff₀ (norm_pos_iff.mpr hr), ← norm_inv, ← norm_smul, ← pd_smul_dir]
  exact pd_bound hv _

variable [Frame X] [FrameCap b]

theorem dt_bound (f : TrigonometricField b) : ‖dt f‖ ≤ ‖K‖ * ‖f‖ :=
  pd_bound_of_cap _ (cpowN_pos _).ne' (FrameCap.et_cap (norm_inv K).le) f

theorem dz_bound (f : TrigonometricField b) : ‖dz f‖ ≤ ‖K‖ * ‖f‖ :=
  pd_bound_of_cap _ (cpowN_pos _).ne' (FrameCap.ez_cap (norm_inv K).le) f

end TrigonometricField

namespace Label

@[simp] theorem im_eq_zero {i : Label} : im i = 0 ↔ m i = 0 := by
  have : cI ≠ 0 := norm_pos_iff.mp (by simp)
  simp [im_eq, this]

theorem norm_im_eq {i} (hi : m i ≠ 0) : ‖im i‖ = 1 := by
  rw [im_eq, norm_mul, norm_cI, one_mul]
  exact norm_intCast_col hi

theorem low.cr_eq {i} (h : low i) : cr i = 1 := by simp [cr, h.not_isK, h.not_isD]

@[simp] theorem cr_zero : cr 0 = 1 := low_zero.cr_eq

@[simp] theorem cr_neg (i : Label) : cr (-i) = cr i := by classical simp [cr]

@[simp] theorem star_cr (i : Label) : star (cr i) = cr i := by
  unfold cr
  split_ifs <;> simp

end Label

namespace Packet

open Label

theorem pd_bound_of_cap (v : X) {r : 𝓡} (hr : r ≠ 0)
    (hv : r⁻¹ • v ∈ b.cap) (f : Packet b) : ‖pd v f‖ ≤ ‖r‖ * ‖f‖ :=
  Pack.norm_of_bound f (norm_nonneg _) (fun _ => TrigonometricField.pd_bound_of_cap v hr hv _)

/-! ## Projections and multipliers -/

theorem mean_apply (f : Packet b) (i) : mean f i = if m i = 0 then f i else 0 :=
  Pack.part_apply ..

theorem pane_apply (f : Packet b) (i) : pane f i = if m i = 0 then 0 else f i := by
  simp [pane, Pack.part_apply, Ne, ite_not]

open Classical in
theorem kp_apply (f : Packet b) (i) : kp f i = if isK i then f i else 0 :=
  Pack.part_apply ..

theorem kp_off {f : Packet b} (h : kp f = f) {i} (hi : ¬isK i) : f i = 0 := by
  rw [← h, kp_apply, ite_eq_right hi]

@[simp] theorem boost_apply (f : Packet b) (i) : boost f i = cr i • f i := rfl
@[simp] theorem relax_apply (f : Packet b) (i) : relax f i = (cr i)⁻¹ • f i := rfl

theorem pd_mean (v : X) (f : Packet b) : pd v (mean f) = mean (pd v f) :=
  pd_part ..

theorem mean_star (f : Packet b) : mean (star f) = star (mean f) :=
  (star_part f (p := (m · = 0)) (fun i => by simp)).symm

theorem mean_bound (f : Packet b) : ‖mean f‖ ≤ ‖f‖ := Pack.norm_part_le ..

theorem pd_pane (v : X) (f : Packet b) : pd v (pane f) = pane (pd v f) :=
  pd_part ..

theorem pane_star (f : Packet b) : pane (star f) = star (pane f) :=
  (star_part f (p := (m · ≠ 0)) (fun i => by simp)).symm

theorem pane_bound (f : Packet b) : ‖pane f‖ ≤ ‖f‖ := Pack.norm_part_le ..

theorem pd_kp (v : X) (f : Packet b) : pd v (kp f) = kp (pd v f) :=
  pd_part ..

theorem kp_star (f : Packet b) : kp (star f) = star (kp f) :=
  (star_part f (p := isK) (fun i => by simp)).symm

theorem kp_bound (f : Packet b) : ‖kp f‖ ≤ ‖f‖ := Pack.norm_part_le ..

theorem pd_boost (v : X) (f : Packet b) : pd v (boost f) = boost (pd v f) :=
  pd_scale v f norm_cr_le

theorem boost_star (f : Packet b) : boost (star f) = star (boost f) :=
  (star_scale f norm_cr_le (fun i => by simp)).symm

theorem boost_bound (f : Packet b) : ‖boost f‖ ≤ ‖K‖ * ‖f‖ := by
  refine Pack.norm_le fun i => ?_
  rw [boost_apply, norm_smul]
  exact mul_le_mul (norm_cr_le i) (f.norm_apply_le i) (norm_nonneg _) (norm_nonneg _)

theorem pd_relax (v : X) (f : Packet b) : pd v (relax f) = relax (pd v f) :=
  pd_scale v f norm_inv_cr_le

theorem relax_star (f : Packet b) : relax (star f) = star (relax f) :=
  (star_scale f norm_inv_cr_le (fun i => by simp)).symm

theorem relax_bound (f : Packet b) : ‖relax f‖ ≤ ‖f‖ := by
  refine Pack.norm_le fun i => ?_
  rw [relax_apply, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_inv_cr_le i)).trans (f.norm_apply_le i)

variable (f : Packet b)

@[simp] theorem boost_relax : boost (relax f) = f :=
  Pack.ext fun i => smul_inv_smul₀ (cr_ne i) _

@[simp] theorem relax_boost : relax (boost f) = f :=
  Pack.ext fun i => inv_smul_smul₀ (cr_ne i) _

@[simp] theorem mean_add_pane : mean f + pane f = f := Pack.part_add_not ..

@[simp] theorem mean_pane : mean (pane f) = 0 := by
  refine Pack.ext fun i => ?_
  simp +contextual [mean_apply, pane_apply]

@[simp] theorem pane_mean : pane (mean f) = 0 := by
  refine Pack.ext fun i => ?_
  simp +contextual [mean_apply, pane_apply]

@[simp] theorem mean_mean : mean (mean f) = mean f := by
  simpa only [pane_mean, add_zero] using mean_add_pane (mean f)

@[simp] theorem pane_pane : pane (pane f) = pane f := by
  simpa only [mean_pane, zero_add] using mean_add_pane (pane f)

@[simp] theorem kp_kp : kp (kp f) = kp f := by
  refine Pack.ext fun i => ?_
  simp +contextual [kp_apply]

/-! ## Angular derivative -/

theorem da_apply_zero {i : Label} (hi : m i = 0) : da f i = 0 := by
  rw [da_apply, im_eq_zero.mpr hi]
  exact zero_smul ..

@[simp] theorem mean_da : mean (da f) = 0 := by
  refine Pack.ext fun i => ?_
  rw [mean_apply]
  split
  · exact da_apply_zero _ ‹_›
  · rfl

@[simp] theorem pane_da : pane (da f) = da f := by
  simpa only [mean_da, zero_add] using mean_add_pane (da f)

@[simp] theorem da_mean : da (mean f) = 0 := (da_part ..).trans (mean_da f)
@[simp] theorem da_pane : da (pane f) = da f := (da_part ..).trans (pane_da f)
theorem da_kp : da (kp f) = kp (da f) := da_part ..

theorem exists_da : ∃ g, da g = pane f := by
  have bound (i) : ‖(im i)⁻¹‖ ≤ 1 := by
    by_cases h : m i = 0
    · simp [im_eq_zero.mpr h]
    · rw [norm_inv, norm_im_eq h, inv_one]
  refine ⟨Pack.scale _ bound f, Pack.ext fun i => ?_⟩
  rw [da_apply, Pack.scale_apply, pane_apply]
  by_cases h : m i = 0
  · rw [im_eq_zero.mpr h, zero_smul, ite_eq_left h]
  · rw [smul_inv_smul₀ (mt im_eq_zero.mp h), ite_eq_right h]

theorem pane_eq_zero_iff : pane f = 0 ↔ da f = 0 := by
  constructor
  · intro h
    rw [← da_pane, h, map_zero]
  intro h
  refine Pack.ext fun i => ?_
  rw [pane_apply, Pack.zero_apply]
  split
  · rfl
  · have := DFunLike.congr_fun h i
    rw [da_apply, Pack.zero_apply] at this
    exact (smul_eq_zero.mp this).resolve_left (mt im_eq_zero.mp ‹_›)

variable [Frame X]

/-! ## Reduction -/

theorem red_apply (i) :
    red f i = if m i = 0 then (cr i)⁻¹ • TrigonometricField.dz (f i) else f i := by
  rw [red_eq, Pack.add_apply, relax_apply, dz, pd_apply, mean_apply, pane_apply]
  split
  · exact add_zero _
  · rw [map_zero, smul_zero, zero_add]

theorem gz_apply (i) :
    gz f i = if m i = 0 then cr i • f i else TrigonometricField.dz (f i) := by
  rw [gz_eq, Pack.add_apply, boost_apply, mean_apply, dz, pd_apply, pane_apply]
  split
  · rw [map_zero, add_zero]
  · rw [smul_zero, zero_add]

theorem pd_red (v : X) (f : Packet b) : pd v (red f) = red (pd v f) := by
  rw [red_eq, red_eq, map_add, pd_relax, pd_pane, dz, pd_comm, pd_mean]

theorem pd_gz (v : X) (f : Packet b) : pd v (gz f) = gz (pd v f) := by
  rw [gz_eq, gz_eq, map_add, pd_boost, pd_mean, dz, pd_comm, pd_pane]

theorem red_star : red (star f) = star (red f) := by
  rw [red_eq, red_eq, mean_star, pane_star, dz, pd_star, relax_star, star_add]

theorem gz_star : gz (star f) = star (gz f) := by
  rw [gz_eq, gz_eq, mean_star, pane_star, dz, pd_star, boost_star, star_add]

theorem gz_red : gz (red f) = dz f := by
  refine Pack.ext fun i => ?_
  rw [gz_apply, red_apply]
  split
  · exact smul_inv_smul₀ (cr_ne i) _
  · rfl

theorem red_gz : red (gz f) = dz f := by
  refine Pack.ext fun i => ?_
  rw [red_apply, gz_apply]
  split
  · rw [map_smul]
    exact inv_smul_smul₀ (cr_ne i) _
  · rfl

theorem red_da : red (da f) = da f := by simp [red_eq]
theorem gz_da : gz (da f) = dz (da f) := by simp [gz_eq]

theorem red_pane : red (pane f) = pane f := by
  obtain ⟨_, h⟩ := exists_da f
  rw [← h, red_da]

theorem pane_red : pane (red f) = pane f := by
  refine Pack.ext fun i => ?_
  rw [pane_apply, pane_apply, red_apply]
  split <;> rfl

theorem da_red : da (red f) = da f := by
  rw [← da_pane, pane_red, da_pane]

theorem da_gz : da (gz f) = dz (da f) := by
  rw [← da_red, red_gz]
  exact (pd_da ..).symm

theorem red_part (p : Label → Prop) (f : Packet b) : red (f.part p) = (red f).part p := by
  classical
  refine Pack.ext fun i => ?_
  rw [red_apply, Pack.part_apply, Pack.part_apply, red_apply]
  split_ifs <;> simp

theorem gz_part (p : Label → Prop) (f : Packet b) : gz (f.part p) = (gz f).part p := by
  classical
  refine Pack.ext fun i => ?_
  rw [gz_apply, Pack.part_apply, Pack.part_apply, gz_apply]
  split_ifs <;> simp

theorem red_kp : red (kp f) = kp (red f) := red_part ..
theorem gz_kp : gz (kp f) = kp (gz f) := gz_part ..

variable [FrameCap b]

theorem dt_bound : ‖dt f‖ ≤ ‖K‖ * ‖f‖ :=
  pd_bound_of_cap _ (cpowN_pos _).ne' (FrameCap.et_cap (norm_inv K).le) f

theorem dz_bound : ‖dz f‖ ≤ ‖K‖ * ‖f‖ :=
  pd_bound_of_cap _ (cpowN_pos _).ne' (FrameCap.ez_cap (norm_inv K).le) f

theorem red_bound : ‖red f‖ ≤ ‖K‖ * ‖f‖ := by
  rw [red_eq]
  refine um_add ((relax_bound _).trans ?_) ?_
  · exact (dz_bound _).trans (mul_le_mul_of_nonneg_left (mean_bound _) (norm_nonneg _))
  · refine (pane_bound f).trans (le_mul_of_one_le_left (norm_nonneg _) ?_)
    exact (one_le_norm_cr 0).trans (norm_cr_le _)

theorem gz_bound : ‖gz f‖ ≤ ‖K‖ * ‖f‖ := by
  rw [gz_eq]
  refine um_add ?_ ?_
  · exact (boost_bound _).trans (mul_le_mul_of_nonneg_left (mean_bound _) (norm_nonneg _))
  · exact (dz_bound _).trans (mul_le_mul_of_nonneg_left (pane_bound _) (norm_nonneg _))

end Packet

/-!
## Angular multiplier with symbol |m|

In particular it occurs in A12 (wall release), in the Dirichlet-to-Neumann
relation for angular modes.
-/

namespace Label

def am (i : Label) : 𝓒 := (|m i| : ℤ)

@[simp] theorem am_neg (i : Label) : am (-i) = am i := by simp [am]
@[simp] theorem star_am (i : Label) : star (am i) = am i := by simp [am]
@[simp] theorem am_eq_zero {i : Label} : am i = 0 ↔ m i = 0 := by simp [am]

theorem norm_am_le (i : Label) : ‖am i‖ ≤ 1 :=
  IsUltrametricDist.norm_intCast_le_one ..

theorem norm_am_eq {i : Label} (h : m i ≠ 0) : ‖am i‖ = 1 := by
  exact norm_intCast_col (abs_ne_zero.mpr h)

theorem norm_amInv_le (i : Label) : ‖(am i)⁻¹‖ ≤ 1 := by
  by_cases h : m i = 0
  · simp [am_eq_zero.mpr h]
  · rw [norm_inv, norm_am_eq h, inv_one]

end Label

namespace Packet

def am : Packet b →L[𝓒] Packet b := Pack.scale Label.am Label.norm_am_le
def amInv : Packet b →L[𝓒] Packet b := Pack.scale (fun i => (Label.am i)⁻¹) Label.norm_amInv_le

theorem am_apply (f : Packet b) (i) : am f i = Label.am i • f i := rfl
theorem amInv_apply (f : Packet b) (i) : amInv f i = (Label.am i)⁻¹ • f i := rfl

theorem am_amInv (f : Packet b) : am (amInv f) = pane f := by
  refine Pack.ext fun i => ?_
  rw [am_apply, amInv_apply, smul_smul]
  rw [pane_apply]
  split
  · simp [Label.am_eq_zero.mpr ‹_›]
  · rw [mul_inv_cancel₀ (Label.am_eq_zero.not.mpr ‹_›), one_smul]

theorem amInv_am (f : Packet b) : amInv (am f) = pane f := by
  rw [← am_amInv]
  refine Pack.ext fun i => ?_
  rw [amInv_apply, am_apply, am_apply, amInv_apply, smul_comm]

end Packet
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
