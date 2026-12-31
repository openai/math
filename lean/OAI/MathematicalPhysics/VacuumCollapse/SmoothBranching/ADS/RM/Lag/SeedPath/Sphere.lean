module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.HomPathChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.SeedPath.Wedge

/-!
# The spatial path family

A compact stereographic density (and a finite mixture) realizing the
endpoint average:
* left multiplication by Haar;
* right multiplication by an independent uniform choice of four
  rotations.

Near lag zero use paths with prescribed initial velocity set. Transition
to the endpoint rule before the temporal cutoff starts decaying. At
each strictly positive lag the evaluation point varies over a rotated
and dilated stereographic chart, leaving us with a smooth kernel.

We also show here that endpoint averaging annihilates spatial 1- and
2-forms in the sense needed for the Cartan formula.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.SeedPath

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open CEFE

open Set Filter MeasureTheory
open scoped ContDiff Topology FastInstances FastInstances.Elementwise Matrix Matrix.Norms.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {P O E F : Type}
  [NormedAddCommGroup O] [NormedSpace ℝ O]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Two rotated stereographic charts -/
local instance : ContinuousMul S3 := ⟨(S3.cd_mul (k := ∞)).continuous⟩

theorem sheet_z {q : S3} (h : -1 < S3.z q) : q ∈ sheet := by
  change 1 + 1 * S3.z q ≠ 0
  linarith

def pole : Bool → S3
  | false => 1
  | true => -1

def cam (c : Bool) : View := ⟨pole c, 1, 0, -1⟩

def head (c : Bool) (v : V 3) := pole c * stereo (-v)

theorem plot_head (c) (v) : Plot (head c) v :=
  .mul .const (.lagStereo contDiffAt_id.neg)

def blend (z : ℝ) :=
  (1 + Real.smoothTransition (2*z) - Real.smoothTransition (2*(-z))) / 2

theorem cd_blend : ContDiff ℝ ∞ blend :=
  ((contDiff_const.add (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).sub
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id.neg))).div_const _

theorem blend_zero {z} (h : z ≤ -1/2) : blend z = 0 := by
  rw [blend, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem blend_nonneg (z) : 0 ≤ blend z := by
  unfold blend
  linarith [Real.smoothTransition.nonneg (2*z), Real.smoothTransition.le_one (2*(-z))]

theorem blend_sum (z) : blend z + blend (-z) = 1 := by
  rw [blend, blend, neg_neg]; ring

def density (v) := (cam false).jac v * blend (S3.z (stereo (-v)))

theorem scale_cam (c) : (cam c).scale ≠ 0 := neg_ne_zero.mpr one_ne_zero

theorem density_nonneg (v) : 0 ≤ density v :=
  mul_nonneg ((cam false).jac_pos (scale_cam _) _).le (blend_nonneg _)

theorem cd_density : ContDiff ℝ ∞ density :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    ((View.Smooth.const (cam false)).cd_jac (scale_cam _) contDiffAt_id).mul
      (cd_blend.contDiffAt.comp _
        ((Plot.lagStereo contDiffAt_id.neg).post (S3.cm_z _)))

def box := (fun q => -unst q) '' {q | -1/2 ≤ S3.z q}

theorem compact_box : IsCompact box := by
  have hc := (isClosed_le (continuous_const (y := (-1/2 : ℝ)))
    (S3.cm_z (k := ∞)).continuous).isCompact
  refine hc.image_of_continuousOn fun q hq =>
    ((continuousAt_const (y := (2:ℝ))).smul ((sph.stereo true).continuousAt
      (sheet_z (lt_of_lt_of_le (by norm_num) hq)))).neg.continuousWithinAt

theorem density_supp {v} (h : density v ≠ 0) : v ∈ box := by
  refine ⟨stereo (-v), ?_, by beta_reduce; rw [unst_stereo, neg_neg]⟩
  exact le_of_not_gt fun hh => h (by rw [density, blend_zero hh.le, mul_zero])

def color (c : Bool) (q : S3) := blend (S3.z ((pole c)⁻¹ * q))

theorem sum_color (q) : ∑ c, color c q = 1 := by
  have he : (-(1:S3))⁻¹ = -(1:S3) := by
    simpa using (show (-(1:S3))⁻¹ = -((1:S3)⁻¹) from Subtype.ext (conjQ_neg _))
  have he' : (-1 : S3) * q = -q := by
    simpa using (show (-1 : S3) * q = -(1*q) from Subtype.ext (neg_mulQ ..))
  rw [Fintype.sum_bool, add_comm, color, color, pole, pole, inv_one, one_mul, he, he']
  exact blend_sum _

theorem color_integral (c) (f : S3 → E) :
    (∫ v, density v • f (head c v)) =
      ∫ q, color c q • f q ∂prob3 := by
  rw [(cam c).integral (scale_cam _)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have he : (cam c).see v = head c v := by simp [View.see, cam, head]
  beta_reduce
  rw [he, density, mul_smul, color, head, inv_mul_cancel_left]
  rfl

theorem head_haar {f : S3 → E} (hf : Continuous f) :
    ∑ c, ∫ v, density v • f (head c v) = ∫ q, f q ∂prob3 := by
  simp_rw [color_integral]
  rw [← integral_finsetSum]
  · simp only [← Finset.sum_smul, sum_color, one_smul]
  · intro c _
    have hc : Continuous (color c) :=
      cd_blend.continuous.comp ((S3.cm_z (k := ∞)).continuous.comp
        (continuous_const.mul continuous_id))
    exact (hc.smul hf).integrable_of_hasCompactSupport (.of_compactSpace _)

abbrev Label := Fin 4 × Bool

def wt (v) := (1/4:ℝ) * density v

theorem cd_wt : ContDiff ℝ ∞ wt := contDiff_const.mul cd_density

theorem wt_supp {v} (h : wt v ≠ 0) : v ∈ box :=
  density_supp (right_ne_zero_of_mul h)

def batch : Batch Label (V 3) where
  μ := volume.restrict box
  wt _ := wt
  fin := ⟨by rw [Measure.restrict_apply_univ]; exact compact_box.measure_lt_top⟩
  compact := ⟨box, compact_box, ae_restrict_mem compact_box.measurableSet⟩
  cd _ := cd_wt

theorem batch_sum {f : Label → V 3 → E} (hf : ∀ i, Continuous (f i)) :
    batch.avg f = ∑ i, ∫ v, wt v • f i v := by
  rw [batch.eq_sum hf]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by
    change wt v • _ = _
    rw [not_ne_iff.mp (fun h => hv (wt_supp h)), zero_smul]

theorem endpoint_avg {f : Fin 4 → S3 → E} (hf : ∀ j, Continuous (f j)) :
    batch.avg (fun i v => f i.1 (head i.2 v)) =
      (1/4:ℝ) • ∑ j, ∫ q, f j q ∂prob3 := by
  rw [batch_sum, Fintype.sum_prod_type]
  · simp only [wt, mul_smul, integral_smul, ← Finset.smul_sum, head_haar (hf _)]
  · exact fun i => (hf _).comp (continuous_iff_continuousAt.mpr fun _ =>
      (plot_head _ _).continuousAt)

theorem quarter_sum (z : E) : (1/4:ℝ) • (∑ _ : Fin 4, z) = z := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]
  norm_num

theorem batch_const [CompleteSpace E] (z : E) : batch.avg (fun _ _ => z) = z := by
  have h := endpoint_avg (f := fun _ _ => z) (fun _ => continuous_const)
  refine h.trans ?_
  have he : (∫ _ : S3, z ∂prob3) = z := by simp
  simp only [he, quarter_sum]

/-! ## Smooth paths to the two poles and to four axes -/

def unitAxis (i : Fin 3) : S2 := ⟨Pi.single i 1, by simp⟩

def axis (j : Fin 4) : S3 :=
  Fin.cases 1 (fun i => S3.equator (unitAxis i)) j

theorem axis_zero : axis 0 = 1 := rfl
theorem axis_succ (i : Fin 3) : axis i.succ = S3.equator (unitAxis i) := by simp [axis]

theorem axis_mem (j) : axis j ∈ sheet := by
  cases j using Fin.cases with
  | zero => exact sheet_one
  | succ i =>
    apply sheet_z
    rw [axis_succ, S3.z_equator]
    norm_num

def arc (j) (s : ℝ) := stereo (s • unst (axis j))

theorem plot_arc (j s) : Plot (arc j) s :=
  .lagStereo (contDiffAt_id.smul contDiffAt_const)

theorem arc_zero (j) : arc j 0 = 1 := by rw [arc, zero_smul, stereo_zero]

theorem arc_one (j) : arc j 1 = axis j := by
  rw [arc, one_smul, stereo_unst (axis_mem j)]

def bridge : Bool → ℝ → S3
  | false => fun _ => 1
  | true => fun s => arc 1 s * arc 1 s

theorem plot_bridge (c s) : Plot (bridge c) s := by
  cases c
  · exact .const
  · exact (plot_arc _ _).mul (plot_arc _ _)

theorem bridge_zero (c) : bridge c 0 = 1 := by cases c <;> simp [bridge, arc_zero]

theorem bridge_one (c) : bridge c 1 = pole c := by
  cases c
  · rfl
  · have he : -(axis 1)⁻¹ = axis 1 :=
      S3.mirror_eq_self_iff.mpr (S3.z_equator _)
    simp only [bridge, arc_one, pole]
    calc
      axis 1 * axis 1 = (-(axis 1)⁻¹) * axis 1 := by rw [he]
      _ = -((axis 1)⁻¹ * axis 1) := Subtype.ext (neg_mulQ ..)
      _ = _ := by rw [inv_mul_cancel]

/-! ## Initial velocities -/

theorem exists_eps : ∃ e : ℝ, 0 < e ∧ ∀ v ∈ box, rad (e • v) ≤ 1/128 := by
  obtain ⟨B, hB⟩ := (compact_box.image continuous_rad).bddAbove
  let R := max 1 B
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have h : 0 < (1/128 : ℝ)/R := by positivity
  refine ⟨_, h, fun v hv => ?_⟩
  rw [rad_smul, abs_of_pos h]
  exact (mul_le_mul_of_nonneg_left
    ((hB ⟨v, hv, rfl⟩).trans (le_max_right _ _)) h.le).trans_eq
    (div_mul_cancel₀ _ hR.ne')

def eps := exists_eps.choose
theorem eps_pos : 0 < eps := exists_eps.choose_spec.1
theorem eps_small {v} (hv : v ∈ box) : rad (eps • v) ≤ 1/128 :=
  exists_eps.choose_spec.2 v hv

def base (q) := (1/32 : ℝ) • S3.xyz q
def wind (q) (v) := base q + eps • v

theorem base_cd {q : P → S3} {p} (hq : Plot q p) :
    ContDiffAt ℝ ∞ (fun x => base (q x)) p :=
  (contDiffAt_const (c := (1/32:ℝ))).smul (hq.post (S3.cm_xyz _))

theorem axis_dot (q : S3) : S3.xyz q ⬝ᵥ S3.xyz q = 1 - S3.z q ^ 2 := by
  rw [sq, eq_sub_iff_add_eq]
  exact (dot_Q q.1 q.1).symm.trans q.2

theorem axis_rad (q : S3) : rad (S3.xyz q) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [rad_sq, axis_dot]
  linarith [sq_nonneg (S3.z q)]

theorem wind_slow (q) {v} (hv : v ∈ box) : slow (wind q v) := by
  refine (rad_add_le (base q) (eps • v)).trans ?_
  rw [base, rad_smul, abs_of_pos (by norm_num)]
  linarith [axis_rad q, eps_small hv]

theorem wind_cross {q} (hq : |S3.z q| < 1/128) {v} (hv : v ∈ box) :
    1/128 ≤ |S3.xyz q ⬝ᵥ wind q v| := by
  have h := (abs_dotProduct_le (S3.xyz q) (eps • v)).trans
    (mul_le_mul (axis_rad q) (eps_small hv) (rad_nonneg _) zero_le_one)
  have hz : S3.z q ^ 2 ≤ (1/128 : ℝ)^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq.le 2
  refine le_trans ?_ (le_abs_self _)
  rw [wind, dotProduct_add, base, dotProduct_smul, smul_eq_mul, axis_dot]
  linarith [(abs_le.mp h).1]

/-! ## Path family -/

def mix (l : ℝ) := Real.smoothTransition (32*l - 1)

theorem cd_mix : ContDiff ℝ ∞ mix :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem mix_early {l} (hl : l ≤ 1/32) : mix l = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem mix_late {l} (hl : 1/16 ≤ l) : mix l = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

def lens (i : Label) (q : S3) (l : ℝ) : View where
  left := bridge i.2 (mix l)
  right := q * arc i.1 (mix l)
  base := (-l * (1-mix l)) • base q
  scale := -(l * (1-mix l) * eps + mix l)

theorem path (i) : ViewPath (lens i) where
  smooth hq hl :=
    have hm := cd_mix.contDiffAt.comp _ hl
    ⟨(plot_bridge _ _).comp hm, hq.mul ((plot_arc _ _).comp hm),
      (hl.neg.mul (contDiffAt_const.sub hm)).smul (base_cd hq),
      (((hl.mul (contDiffAt_const.sub hm)).mul contDiffAt_const).add hm).neg⟩
  open_scale _ {l} hl := by
    have he := eps_pos
    have hm : 0 ≤ mix l := Real.smoothTransition.nonneg _
    dsimp only [lens]
    apply neg_ne_zero.mpr
    rcases (show mix l ≤ 1 from Real.smoothTransition.le_one _).eq_or_lt with h | h
    · simp [h]
    · exact (add_pos_of_pos_of_nonneg (mul_pos (mul_pos hl (sub_pos.mpr h)) he) hm).ne'

/-- Spatial end of the path. -/
def land (i) (q) (l) (v) := (lens i q l).see v

theorem plot_land (i) {q : P → S3} {l : P → ℝ} {v : P → V 3} {p}
    (hq : Plot q p) (hl : ContDiffAt ℝ ∞ l p) (hv : ContDiffAt ℝ ∞ v p) :
    Plot (fun x => land i (q x) (l x) (v x)) p :=
  ((path i).smooth hq hl).plot_see hv

theorem land_early {l} (hl : l ≤ 1/32) (i q v) :
    land i q l v = sample q l (wind q v) := by
  simp [land, lens, View.see, mix_early hl, bridge_zero, arc_zero, sample, wind, mul_smul, smul_add]

theorem land_zero (i q v) : land i q 0 v = q := by
  rw [land_early (by norm_num), sample, neg_zero, zero_smul, stereo_zero, one_mul]

theorem land_late {l} (hl : 1/16 ≤ l) (i q v) :
    land i q l v = head i.2 v * q * axis i.1 := by
  simp [land, lens, View.see, mix_late hl, bridge_one, arc_one, head, mul_assoc]

/-! ## Endpoint averaging on forms -/

/-- Frame derivative of left multiplication. -/
def turn (q : S3) := ESU.spatialBlock (S3.rotate q)

theorem turn_one : turn 1 = 1 := by rw [turn, S3.rotate_one, ESU.spatialBlock_one]

theorem turn_mul (q r) : turn (q * r) = turn q * turn r := by
  rw [turn, S3.rotate_mul, ESU.spatialBlock_mul]; rfl

theorem continuous_turn : Continuous turn := by
  apply continuous_matrix
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact continuous_const
  · simp only [turn, ESU.spatialBlock_zero_succ]; exact continuous_const
  · simp only [turn, ESU.spatialBlock_succ_zero]; exact continuous_const
  · simp only [turn, ESU.spatialBlock_succ_succ]
    exact ((continuous_apply _).comp (continuous_apply _)).comp
      (S3.cm_rotate (k := ∞)).continuous

def sign (j i : Fin 4) : ℝ := if j = 0 ∨ i = 0 ∨ j = i then 1 else -1

theorem diagonal (j) : turn (axis j)⁻¹ = Matrix.diagonal (sign j) := by
  cases j using Fin.cases with
  | zero =>
    rw [axis_zero, inv_one, turn_one]
    ext i k
    simp [sign, Matrix.diagonal_apply, Matrix.one_apply]
  | succ j =>
    rw [axis_succ, turn, S3.rotate_inv]
    ext i k
    cases i using Fin.cases <;> cases k using Fin.cases
    · simp [ESU.spatialBlock_zero_zero, sign]
    · simp [ESU.spatialBlock_zero_succ, Ne.symm (Fin.succ_ne_zero _)]
    · simp [ESU.spatialBlock_succ_zero]
    · rename_i i k
      have h := congrFun (S3.rotate_equator (unitAxis j) (Pi.single i 1)) k
      rw [ESU.spatialBlock_succ_succ, Matrix.transpose_apply]
      simp only [Matrix.mulVec_single_one, Matrix.col_apply] at h
      rw [h]
      simp [Matrix.diagonal_apply, sign, unitAxis, Pi.single_apply]
      by_cases hi : i = j
      · subst j
        by_cases hk : k = i
        · subst k; norm_num
        · simp [hk, Ne.symm hk]
      · simp [hi, Ne.symm hi, eq_comm (a := k)]
        split <;> simp

theorem sign_orth (i k : Fin 4) :
    (∑ j, sign j i * sign j k) = if i = k then 4 else 0 := by
  let f (j i : Fin 4) : ℤ := if j = 0 ∨ i = 0 ∨ j = i then 1 else -1
  have h : ∀ i k, ∑ j, f j i * f j k = if i = k then 4 else 0 := by
    unfold f; decide
  simpa [f, sign] using congrArg (Int.cast : ℤ → ℝ) (h i k)

theorem sum_sign (i : Fin 4) : ∑ j, sign j i = if i = 0 then 4 else 0 := by
  simpa [sign] using sign_orth i 0

/-- The finite projection relevant to a bundle. -/
def project (A : Bundle E) (q r : S3) (x : E) :=
  (1/4:ℝ) • ∑ j : Fin 4, A.pull (turn (r * (axis j)⁻¹ * q⁻¹)) x

theorem project_eq (A : Bundle E) (q r : S3) (x : E) :
    project A q r x =
      A.pull (turn q⁻¹)
        ((1/4:ℝ) • ∑ j, A.pull (Matrix.diagonal (sign j)) (A.pull (turn r) x)) := by
  rw [project, map_smul, map_sum]
  apply congrArg ((1/4:ℝ) • ·)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [turn_mul, turn_mul, A.mul, A.mul, diagonal]

theorem project₀ (q r) (x : E) : project (B₀ E) q r x = x := quarter_sum x

def dt (x : E) := Icon.w₀ (ESU.leg 0) x

theorem turn_row (q) (j) : turn q 0 j = if j = 0 then 1 else 0 := by
  cases j using Fin.cases
  · rfl
  · simp [turn, ESU.spatialBlock_zero_succ]

theorem turn_col (q) (i) : turn q i 0 = if i = 0 then 1 else 0 := by
  cases i using Fin.cases
  · rfl
  · simp [turn, ESU.spatialBlock_succ_zero]

theorem pull_dt (q) (x : E) : pull₁ (turn q) (dt x) = dt x := by
  ext i
  simp [pull₁, push, dt, Icon.w₀, sum4_eq, ESU.leg, Pi.single_apply, turn_row]

theorem pull_time (q) (x : Frm E) : pull₁ (turn q) x 0 = x 0 := by
  simp [pull₁, push, sum4_eq, turn_col]

theorem diag_pull₁ (j) (x : Frm E) (i) :
    pull₁ (Matrix.diagonal (sign j)) x i = sign j i • x i := by
  simp [pull₁, push, sum4_eq, Matrix.diagonal_apply]

theorem avg₁ (x : Frm E) :
    (1/4:ℝ) • ∑ j, pull₁ (Matrix.diagonal (sign j)) x = dt (x 0) := by
  ext i
  simp only [Pi.smul_apply, Finset.sum_apply, diag_pull₁, ← Finset.sum_smul,
    sum_sign, smul_smul, dt, Icon.w₀, ESU.leg, Pi.single_apply]
  by_cases h : i = 0
  · subst i; norm_num
  · simp [h]

theorem project₁ [FiniteDimensional ℝ E] (q r) (x : Frm E) :
    project (B₁ E) q r x = dt (x 0) := by
  rw [project_eq]
  change pull₁ (turn q⁻¹) ((1/4:ℝ) • ∑ j,
      pull₁ (Matrix.diagonal (sign j)) (pull₁ (turn r) x)) = _
  rw [avg₁, pull_time, pull_dt]

theorem diag_pull₂ (j) (x : Two E) (i k) :
    (pull₂ (Matrix.diagonal (sign j)) x).get i k =
      (sign j i * sign j k) • x.get i k := by
  simp [pull₂_get, sum4_eq, Matrix.diagonal_apply, mul_smul]

theorem avg₂ (x : Two E) : ∑ j, pull₂ (Matrix.diagonal (sign j)) x = 0 := by
  refine Two.ext fun i k => ?_
  have hes : ∑ j, (pull₂ (Matrix.diagonal (sign j)) x).get i k = 0 := by
    simp only [diag_pull₂, ← Finset.sum_smul, sign_orth]
    by_cases h : i = k
    · subst i
      have he : x.get k k = 0 := by
        have e : (2:ℝ) • x.get k k = 0 := by
          rw [two_smul, add_eq_zero_iff_eq_neg]
          exact x.get_flip k k
        exact (smul_eq_zero.mp e).resolve_left (by norm_num)
      rw [he, smul_zero]
    · rw [ite_eq_right h, zero_smul]
  change getLinear i k (∑ j, _) = getLinear i k 0
  rw [map_sum, map_zero]; exact hes

theorem project₂ [FiniteDimensional ℝ E] (q r) (x : Two E) :
    project (B₂ E) q r x = 0 := by
  rw [project_eq]
  have he : ∑ j, (B₂ E).pull (Matrix.diagonal (sign j)) ((B₂ E).pull (turn r) x) = 0 :=
    avg₂ _
  rw [he, smul_zero, map_zero]

theorem endpoint_project (A : Bundle E) (hA : Continuous A.pull)
    (q) {f : S3 → E} (hf : Continuous f) :
    batch.avg (fun i v =>
      A.pull (turn (head i.2 v)) (f (head i.2 v * q * axis i.1))) =
        ∫ r, project A q r (f r) ∂prob3 := by
  let R (j : Fin 4) (p : S3) := A.pull (turn p) (f (p*q*axis j))
  let F j (r : S3) := A.pull (turn (r * (axis j)⁻¹ * q⁻¹)) (f r)
  have hc j : Continuous (R j) :=
    (hA.comp continuous_turn).clm_apply
      (hf.comp ((continuous_id.mul continuous_const).mul continuous_const))
  have hc' j : Continuous (F j) :=
    ((hA.comp continuous_turn).comp
      ((continuous_id.mul continuous_const).mul continuous_const)).clm_apply hf
  have he j : (∫ p, R j p ∂prob3) = ∫ r, F j r ∂prob3 := by
    rw [← prob_turn (F j) 1 (q * axis j)]
    refine integral_congr_ae (.of_forall (fun p => ?_))
    dsimp only [R, F]
    rw [one_mul, ← mul_assoc p q, mul_inv_cancel_right, mul_inv_cancel_right]
  refine (endpoint_avg hc).trans ?_
  change _ = ∫ r, (1/4:ℝ) • ∑ j, F j r ∂prob3
  simp_rw [he]
  rw [integral_smul, integral_finsetSum]
  exact fun j _ => (hc' j).integrable_of_hasCompactSupport (.of_compactSpace _)

/-! ## Frame geometry and the rank-one probe -/

/-- Return from ambient to frame components. -/
def pack (q : S3) : (ℝ × V 4) →ₗ[ℝ] V 4 where
  toFun u := vecT u.1 (imQL (mulQL.flip q⁻¹.1 u.2))
  map_add' a b := by
    ext i
    cases i using Fin.cases
    · rfl
    · simp only [Prod.snd_add, Pi.add_apply, vecT_succ, map_add]
  map_smul' c a := by
    ext i
    cases i using Fin.cases
    · rfl
    · simp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, vecT_succ, map_smul]

theorem pack_basis (q) (v) :
    pack q (v 0, S3.basisAt q (space v)) = v := by
  change vecT _ (imQ (mulQ (S3.basisAt q _) q⁻¹.1)) = _
  rw [S3.mulQ_inv_basis, imQ_packQ, vecT_space]

theorem cd_plot {g : V 4 → ESU} (hg : ∀ x, StagePlot g x) : Cd (flat 4) ESU ∞ g :=
  fun x => ESU.cdAt_iff_cm_incl.mpr ((cmAt_iff_contDiffAt (flat 4)).mpr (hg x).amb)

theorem pack_jac {g : V 4 → ESU} (hg : ∀ x, StagePlot g x) (x v) :
    ESU.frameJac g x *ᵥ v = pack (g x).2 (fderiv ℝ (ESU.incl ∘ g) x v) := by
  have h := ESU.frJac_incl ((cd_plot hg x).of_le (by simp)) (fun _ => 1) v
  simp only [frJac, mderiv_flat, Matrix.one_mulVec, Matrix.mul_one] at h
  rw [h, pack_basis]; rfl

theorem jac_vel {g : V 4 → ESU} (hg : ∀ x, StagePlot g x) (v) :
    ESU.frameJac g 0 *ᵥ v = velocity (fun s => g (s • v)) 0 := by
  have he : deriv (fun s : ℝ => ESU.incl (g (s • v))) 0 = fderiv ℝ (ESU.incl ∘ g) 0 v := by
    have hd : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have h : DifferentiableAt ℝ (ESU.incl ∘ g) ((0:ℝ) • v) :=
      (hg _).amb.differentiableAt (by simp)
    simpa only [zero_smul] using! (h.hasFDerivAt.comp_hasDerivAt _ hd).deriv
  change _ = pack (g ((0:ℝ) • v)).2 (deriv (fun s : ℝ => ESU.incl (g (s • v))) 0)
  rw [pack_jac hg, he, zero_smul]

theorem stereo_path {f : ℝ → V 3} {w} (hf : HasDerivAt f w 0) (he : f 0 = 0) (q : S3) :
    HasDerivAt (fun s => (stereo (f s) * q).1) (S3.basisAt q w) 0 :=
  (mulQL.flip q.1).hasFDerivAt.comp_hasDerivAt _ (stereo_deriv hf he)

def chart (p : ESU) (x : V 4) : ESU := (p.1 + x 0, stereo (space x) * p.2)

theorem chart_zero (p) : chart p 0 = p := by
  change (p.1 + 0, stereo 0 * p.2) = p
  rw [add_zero, stereo_zero, one_mul]

theorem plot_chart {p : P → ESU} {x : P → V 4} {z}
    (hp : StagePlot p z) (hx : ContDiffAt ℝ ∞ x z) :
    StagePlot (fun a => chart (p a) (x a)) z :=
  ⟨hp.fst.add (contDiffAt_pi.mp hx 0),
    (Plot.lagStereo (contDiffAt_pi.mpr (fun i => contDiffAt_pi.mp hx i.succ))).mul hp.snd⟩

theorem chart_plot (p x) : StagePlot (chart p) x := plot_chart .const contDiffAt_id

theorem chart_jac (p) : ESU.frameJac (chart p) 0 = 1 := by
  have hd (v : V 4) :
      HasDerivAt (fun s : ℝ => ESU.incl (chart p (s • v)))
        (v 0, S3.basisAt p.2 (space v)) 0 := by
    have ht : HasDerivAt (fun s : ℝ => s • v 0) (v 0) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const (v 0)
    have hx : HasDerivAt (fun s : ℝ => s • space v) (space v) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const (space v)
    exact (ht.const_add p.1).prodMk (stereo_path hx (zero_smul ..) p.2)
  apply Matrix.ext_of_mulVec_single
  intro i
  generalize (Pi.single i 1 : V 4) = v
  rw [Matrix.one_mulVec, jac_vel (chart_plot p)]
  change pack (chart p ((0:ℝ) • v)).2 (deriv (fun s : ℝ => ESU.incl (chart p (s • v))) 0) = v
  rw [(hd v).deriv, zero_smul, chart_zero, pack_basis]

def fly (i : Label) (l : ℝ) (v : V 3) (p : ESU) : ESU := (p.1-l, land i p.2 l v)

theorem plot_fly (i) {p : P → ESU} {l : P → ℝ} {v : P → V 3} {x}
    (hp : StagePlot p x) (hl : ContDiffAt ℝ ∞ l x) (hv : ContDiffAt ℝ ∞ v x) :
    StagePlot (fun y => fly i (l y) (v y) (p y)) x :=
  ⟨hp.fst.sub hl, plot_land i hp.snd hl hv⟩

theorem fly_zero (i v) : fly i 0 v = id := by
  funext p
  rw [fly, land_zero, sub_zero]; rfl

theorem cd_fly (i l v) : Cd ESU ESU ∞ (fly i l v) :=
  fun p => ESU.cdAt_iff_cm_incl.mpr (cmAt_iff_stage.mpr
    (plot_fly i (.decode p) contDiffAt_const contDiffAt_const).amb)

theorem fly_shift (i l v t) :
    ESU.shift t ∘ fly i l v = fly i l v ∘ ESU.shift t := by
  funext p
  exact Prod.ext (by change p.1-l+t = p.1+t-l; ring) rfl

def mat (i) (q) (l) (v) :=
  frJac ESU ESU ESU.frame ESU.coframe (fly i l v) (0, q)

theorem mat_at (i l v) (p : ESU) :
    frJac ESU ESU ESU.frame ESU.coframe (fly i l v) p = mat i p.2 l v := by
  have h := congrArg (fun g => jac ESU ESU g (0, p.2)) (fly_shift i l v p.1)
  have hf : Cd ESU ESU 1 (fly i l v) := fun p => (cd_fly i l v p).of_le (by simp)
  beta_reduce at h
  have he : ESU.shift p.1 (0, p.2) = p := Prod.ext (zero_add _) rfl
  rw [jac_comp _ (ESU.cd_shift _ _) (hf _), jac_comp _ (hf _) (ESU.cd_shift _ _),
      ESU.jac_shift, ESU.jac_shift, Matrix.one_mul, Matrix.mul_one, he] at h
  rw [frJac, ← h]; rfl

theorem fly_factor (i l v) {g : V 4 → ESU} (hg : ∀ x, StagePlot g x) (x) :
    ESU.frameJac (fly i l v ∘ g) x = mat i (g x).2 l v * ESU.frameJac g x := by
  rw [← mat_at, frJac, ESU.frameJac, ESU.frameJac,
      jac_comp (M := flat 4) (f := g) x ((cd_fly i l v _).of_le (by simp)) ((cd_plot hg x).of_le (by simp))]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ESU.frame _), ESU.frame_mul_coframe, Matrix.one_mul]; rfl

theorem mat_col (i q l v j) :
    (mat i q l v).col j =
      velocity (fun s => fly i l v (chart (0, q) (s • ESU.leg j))) 0 := by
  have h := jac_vel (g := fly i l v ∘ chart (0, q))
    (fun x => plot_fly _ (chart_plot _ _) contDiffAt_const contDiffAt_const)
    (Pi.single j 1)
  rw [fly_factor _ _ _ (chart_plot _), chart_zero, chart_jac,
    Matrix.mul_one, Matrix.mulVec_single_one] at h
  exact h

theorem mat_zero (i q v) : mat i q 0 v = 1 := by
  rw [mat, fly_zero, frJac, jac_id, Matrix.mul_one, id_eq, ESU.coframe_mul_frame]

theorem mat_smooth (i) : KernelSmooth (mat i) := by
  intro P _ _ q l v x hq hl hv
  change ContDiffAt ℝ ∞ (fun a j k => (mat i (q a) (l a) (v a)).col k j) x
  refine contDiffAt_pi.mpr (fun j => contDiffAt_pi.mpr fun k => ?_)
  simp_rw [mat_col]
  have hp : StagePlot (fun z : P × ℝ => (0, q z.1)) (x, 0) :=
    ⟨contDiffAt_const, show Plot (fun z : P × ℝ => q z.1) _ from hq.comp contDiffAt_fst⟩
  exact contDiffAt_pi.mp (cd_velocity
    (Y := fun a s => fly i (l a) (v a) (chart (0, q a) (s • ESU.leg k))) (plot_fly _
    (plot_chart hp (contDiffAt_snd.smul contDiffAt_const))
    (hl.comp _ contDiffAt_fst) (hv.comp _ contDiffAt_fst))) j

theorem mat_late {l} (hl : 1/16 ≤ l) (i q v) :
    mat i q l v = turn (head i.2 v) := by
  let h := head i.2 v
  let e := axis i.1
  let p : ESU := (0, q)
  let r x := h * x * e
  let g : ESU → ESU := Prod.map id r
  have cd : Cd S3 S3 1 r := (S3.cd_mul_const e).comp (S3.cd_const_mul h)
  have jr : jac S3 S3 r q * S3.frame q = S3.frame (r q) * S3.rotate h := by
    have w := jac_comp q (S3.cd_mul_const e _) (S3.cd_const_mul h _)
    change jac S3 S3 r q = _ at w
    rw [w, Matrix.mul_assoc, S3.jac_const_mul, ← Matrix.mul_assoc, S3.jac_mul_const]
  have jg : jac ESU ESU g p * ESU.frame p = ESU.frame (g p) * turn h :=
    ESU.jac_spatial (p := p) (cd _) jr
  have eq : fly i l v = ESU.shift (-l) ∘ g := by
    funext x
    rw [fly, land_late hl, sub_eq_add_neg]; rfl
  have cdg : Cd ESU ESU 1 g := ESU.cd_spatial cd
  rw [mat, eq, frJac, jac_comp _ (ESU.cd_shift _ _) (cdg p), ESU.jac_shift, Matrix.one_mul]
  change ESU.coframe (g p) * jac ESU ESU g p * ESU.frame p = turn h
  rw [Matrix.mul_assoc, jg, ← Matrix.mul_assoc, ESU.coframe_mul_frame, Matrix.one_mul]

def vec (i) (q) (l) (v) := -velocity (fun r => fly i r v (0, q)) l

theorem vec_at (i l v) (p : ESU) :
    -velocity (fun r => fly i r v p) l = vec i p.2 l v := by
  have he : (fun r => fly i r v p) = ESU.shift p.1 ∘ (fun r => fly i r v (0, p.2)) := by
    funext r
    exact Prod.ext (by change p.1-r = 0-r+p.1; ring) rfl
  rw [he, velocity_shift]; rfl

theorem vec_shift (i q l v) :
    vec i q l v = -velocity (fun s => fly i (l+s) v (0, q)) 0 := by
  let f r := ESU.incl (fly i r v (0, q))
  have he : deriv (fun s => f (l+s)) 0 = deriv f l := by
    rw [deriv_comp_const_add, add_zero]
  change -pack (land i q l v) (deriv f l) =
    -pack (land i q (l+0) v) (deriv (fun s => f (l+s)) 0)
  rw [he, add_zero]

theorem vec_smooth (i) : KernelSmooth (vec i) := by
  intro P _ _ q l v x hq hl hv
  simp_rw [vec_shift]
  have hp : StagePlot (fun z : P × ℝ => (0, q z.1)) (x, 0) :=
    ⟨contDiffAt_const, show Plot (fun z : P × ℝ => q z.1) _ from hq.comp contDiffAt_fst⟩
  exact (cd_velocity (Y := fun a s => fly i (l a+s) (v a) (0, q a))
    (plot_fly i hp ((hl.comp _ contDiffAt_fst).add contDiffAt_snd)
      (hv.comp _ contDiffAt_fst))).neg

theorem vec_time (i q l v) : vec i q l v 0 = 1 := by
  let f r := ESU.incl (fly i r v (0, q))
  have hp := plot_fly i (p := fun _ : ℝ => (0, q)) (x := l) (v := fun _ => v)
    .const contDiffAt_id contDiffAt_const
  have hd : DifferentiableAt ℝ f l := hp.amb.differentiableAt (by simp)
  change -(deriv f l).1 = 1
  have ht : deriv (fun r : ℝ => 0-r) l = (deriv f l).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ (V 4)).hasFDerivAt.comp_hasDerivAt _ hd.hasDerivAt).deriv
  rw [← ht]
  simp

theorem vec_zero (i q v) : vec i q 0 v = vecT 1 (wind q v) := by
  let w := wind q v
  let a := -vecT 1 w
  have hx : HasDerivAt (fun r : ℝ => -r • w) (space a) 0 := by
    have he : space a = -w := by ext; simp [a, space, vecT_succ]
    rw [he]
    simpa using (hasDerivAt_id' (0:ℝ)).neg.smul_const w
  let f r := ESU.incl (fly i r v (0, q))
  have hd : HasDerivAt f (a 0, S3.basisAt q (space a)) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq
      (((hasDerivAt_id' (0:ℝ)).const_sub 0).prodMk (stereo_path hx (by simp) q)) ?_
    filter_upwards [ge_mem_nhds (show (0:ℝ) < 1/32 by norm_num)] with r hr
    dsimp only [f, fly]
    rw [land_early hr]; rfl
  change -pack (land i q 0 v) (deriv f 0) = vecT 1 w
  rw [land_zero, hd.deriv, pack_basis]; exact neg_neg _

theorem fly_rank (i l v) {g : V 4 → ESU} (hg : ∀ x, StagePlot g x) (ξ x) :
    ESU.frameJac (fun y => fly i (probe l ξ y) v (g y)) x =
      mat i (g x).2 (probe l ξ x) v * ESU.frameJac g x +
        Matrix.vecMulVec (vec i (g x).2 (probe l ξ x) v) ξ := by
  rw [← fly_factor _ _ _ hg, ← vec_at]
  have hpx : ∀ y, StagePlot (fun y => fly i (probe l ξ y) v (g y)) y :=
    fun y => plot_fly _ (hg y) (cd_probe l ξ).contDiffAt contDiffAt_const
  have hp : ∀ y, StagePlot (fly i (probe l ξ x) v ∘ g) y :=
    fun y => plot_fly _ (hg y) contDiffAt_const contDiffAt_const
  let a (z : V 4 × ℝ) := ESU.incl (fly i z.2 v (g z.1))
  have ha : DifferentiableAt ℝ a (x, probe l ξ x) :=
    (plot_fly i ((hg x).comp contDiffAt_fst) contDiffAt_snd
      contDiffAt_const).amb.differentiableAt (by simp)
  apply Matrix.ext_of_mulVec_single
  intro j
  let L := pack (land i (g x).2 (probe l ξ x) v)
  let u := L (deriv (fun r => a (x, r)) (probe l ξ x))
  rw [pack_jac hpx, Matrix.add_mulVec, pack_jac hp, Matrix.mulVec_single_one]
  change L (fderiv ℝ (fun y => a (y, probe l ξ y)) x _) =
    L (fderiv ℝ (fun y => a (y, probe l ξ x)) x _) + (Matrix.vecMulVec (-u) ξ).col j
  rw [probe_chain ha, map_sub, map_smul, sub_eq_add_neg, add_right_inj]
  ext k
  simp [Matrix.vecMulVec, u, mul_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.SeedPath
