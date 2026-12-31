module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.MovingLoop
public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Periodic


open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.TwoRegionControl.Shear
open AsymptoticField Set Filter Topology
open scoped FastCol
open scoped Matrix Matrix.Norms.Elementwise FastMatrix

section Scalars

variable [Scale] [p : Params]

/-! ## Design parameters -/

abbrev K := cpowN (p.S 195 / 3)

/-- Final angle per unit total shear. -/
def drift : 𝓡 := (1 - ω⁻¹) / 2

/-- Shear endpoint, quantized to return the angle. -/
def total : 𝓡 :=
  iquot (drift * base tReset) (2 * cpi) * (2 * cpi) / drift

def δ := apTime / 4
def finishTime := tReset - δ
def tBend := tReset + δ
def tPatch := tBend + δ
def tEnd := tPatch + δ

abbrev ramp (a) := cramp a δ

/-- Dilation parameter: raise from 1 to K (`tReset` to `tBend`);
stay high during the drop and pause; then lower. -/
def k (t : 𝓡) := 1 + (K - 1) * (ramp tReset t * (1 - ramp tEnd t))

def drop (t : 𝓡) := total * ramp tBend t

section

variable (g : 𝓡 → 𝓡)

/-- Wind from 0 to `total`, following `sweep` on `scan`. -/
def windup (t : 𝓡) :=
  sweep g t * (ramp tTurn t - ramp finishTime t) + total * ramp finishTime t

/-- Shear. -/
def s (t : 𝓡) := windup g t - drop t

/-- Angle. -/
def θ (t : 𝓡) := 2⁻¹ * (windup g t - ω⁻¹ * drop t)

end

lemma K_pos : 0 < K := cpowN_pos _

lemma K_cube : K ^ 3 = ω := by
  rw [pow_succ, sq, K, ← cpowN_add, ← cpowN_add]
  congr 1
  ring

lemma regular_ramp (a) : Regular (ramp a) := cramp.reg _ _

lemma regular_k : Regular k := by
  have ht := regular_ramp tReset
  have hu := regular_ramp tEnd
  unfold k
  fun_prop

lemma regular_drop : Regular drop := (RegularOn.const _).mul (regular_ramp _)

lemma regular_sweep {g} (hg : Pilot g) : Regular (sweep g) := by
  have h := hg.reg
  unfold sweep base
  fun_prop

lemma regular_windup {g} (hg : Pilot g) : Regular (windup g) :=
  ((regular_sweep hg).mul ((regular_ramp _).sub (regular_ramp _))).add
    ((RegularOn.const _).mul (regular_ramp _))

lemma regular_s {g} (hg : Pilot g) : Regular (s g) := (regular_windup hg).sub regular_drop

lemma regular_θ {g} (hg : Pilot g) : Regular (θ g) :=
  (RegularOn.const _).mul ((regular_windup hg).sub ((RegularOn.const _).mul regular_drop))

/-! ## Phases -/

abbrev pause := Icc tPatch tEnd

lemma δ_pos : 0 < δ := div_pos apTime_pos (by norm_num)

lemma norm_δ : ‖δ‖ = (e 185)⁻¹ := by
  rw [δ, norm_div, norm_apTime, norm_ofNat_col, div_one]

lemma reset_bend : tReset < tBend := lt_add_of_pos_right _ δ_pos
lemma bend_patch : tBend < tPatch := lt_add_of_pos_right _ δ_pos
lemma patch_end : tPatch < tEnd := lt_add_of_pos_right _ δ_pos

lemma depart_eq : tDepart = tEnd + δ := by
  unfold tDepart tEnd tPatch tBend δ
  ring

lemma end_depart : tEnd < tDepart := depart_eq ▸ lt_add_of_pos_right _ δ_pos
lemma patch_depart : tPatch < tDepart := patch_end.trans end_depart

lemma pause_len : ‖tEnd - tPatch‖ = (e 185)⁻¹ := by rw [tEnd, add_sub_cancel_left, norm_δ]

lemma reset_patch : tReset < tPatch := reset_bend.trans bend_patch
lemma turn_patch : tTurn < tPatch := turn_lt_reset.trans reset_patch

lemma pause_sub : pause ⊆ window := Icc_subset_Icc turn_patch.le end_depart.le

lemma turn_depart : tTurn < tDepart := turn_lt_reset.trans reset_lt_depart
lemma window_left : tTurn ∈ window := left_mem_Icc.mpr turn_depart.le
lemma window_right : tDepart ∈ window := right_mem_Icc.mpr turn_depart.le
lemma pause_left : tPatch ∈ pause := left_mem_Icc.mpr patch_end.le
lemma pause_right : tEnd ∈ pause := right_mem_Icc.mpr patch_end.le

variable {a t : 𝓡}

lemma ramp_before (h : t ≤ a) : ramp a =ᶠ[𝓝 t] fun _ => 0 :=
  (show Continuous (fun u => (u - a) / δ) by fun_prop).continuousAt.eventually
    (flat_cstep_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) δ_pos.le))

lemma ramp_after (h : a + δ ≤ t) : ramp a =ᶠ[𝓝 t] fun _ => 1 :=
  (show Continuous (fun u => (u - a) / δ) by fun_prop).continuousAt.eventually
    (flat_cstep_right ((one_le_div₀ δ_pos).mpr (le_sub_iff_add_le'.mpr h)))

lemma k_one_before (ht : t ≤ tReset) : k =ᶠ[𝓝 t] fun _ => 1 := by
  filter_upwards [ramp_before ht] with u hu
  simp [k, hu]

lemma k_eq (hl : tBend ≤ t) (hr : t ≤ tEnd) : k =ᶠ[𝓝 t] fun _ => K := by
  change tReset + δ ≤ t at hl
  filter_upwards [ramp_after hl, ramp_before hr] with u hu hu'
  rw [k, hu, hu']
  ring

lemma k_one_after (ht : tDepart ≤ t) : k =ᶠ[𝓝 t] fun _ => 1 := by
  rw [depart_eq] at ht
  filter_upwards [ramp_after ht] with u hu
  simp [k, hu]

lemma pause_k (ht : t ∈ pause) : k =ᶠ[𝓝 t] fun _ => K :=
  k_eq (bend_patch.le.trans ht.1) ht.2

lemma drop_before (ht : t ≤ tBend) : drop =ᶠ[𝓝 t] fun _ => 0 := by
  filter_upwards [ramp_before ht] with u hu
  rw [drop, hu, mul_zero]

lemma drop_after (ht : tPatch ≤ t) : drop =ᶠ[𝓝 t] fun _ => total := by
  change tBend + δ ≤ t at ht
  filter_upwards [ramp_after ht] with u hu
  rw [drop, hu, mul_one]

abbrev dot (f : 𝓡 → 𝓡) := dirDerivWithin univ (1 : 𝓡) f

section

omit p

lemma dot_congr {f g : 𝓡 → 𝓡} (h : f =ᶠ[𝓝 t] g) :
    dot f t = dot g t := cds_congr_nhds h [1]

lemma dot_zero {f : 𝓡 → 𝓡} {c : 𝓡} (h : f =ᶠ[𝓝 t] fun _ => c) :
    dot f t = 0 :=
  (dot_congr h).trans (dirDerivWithin_const _ _)

lemma sweep_length : ‖tReset - tTurn‖ = 1 := by
  norm_num only [tReset, tTurn, norm_div, norm_ofNat_col, norm_one]

end

variable [FarApart]

lemma δ_small : δ ≤ ω⁻¹ :=
  (col_lt (inv_nonneg.mpr (cpowN_pos _).le) (by trop [norm_δ])).le

lemma ramps_le : tTurn + δ ≤ tReset :=
  le_sub_iff_add_le'.mp (col_lt (sub_nonneg.mpr turn_lt_reset.le) (by
    trop [norm_δ, sweep_length])).le

section
variable (g : 𝓡 → 𝓡)

lemma windup_before (ht : t ≤ tTurn) : windup g =ᶠ[𝓝 t] fun _ => 0 := by
  have h : t ≤ finishTime := ht.trans (le_sub_iff_add_le.mpr ramps_le)
  filter_upwards [ramp_before ht, ramp_before h] with u hu hu'
  simp [windup, hu, hu']

lemma windup_after (ht : tReset ≤ t) : windup g =ᶠ[𝓝 t] fun _ => total := by
  have h : finishTime + δ ≤ t := by rwa [finishTime, sub_add_cancel]
  filter_upwards [ramp_after (ramps_le.trans ht), ramp_after h] with u hu hu'
  simp [windup, hu, hu']

lemma scan_path (ht : t ∈ scan) : (s g =ᶠ[𝓝 t] sweep g) ∧ θ g t = sweep g t / 2 := by
  have hl : tTurn + δ ≤ t := le_trans (by gcongr; exact δ_small) ht.1
  have hr : t ≤ finishTime := ht.2.trans (sub_le_sub_left δ_small _)
  have hw : windup g =ᶠ[𝓝 t] sweep g := by
    filter_upwards [ramp_after hl, ramp_before hr] with u hu hu'
    simp [windup, hu, hu']
  have hd := drop_before ((scan_hi ht).trans reset_bend.le)
  constructor
  · filter_upwards [hw, hd] with u hu hu'
    rw [s, hu, hu', sub_zero]
  · rw [θ, hw.eq_of_nhds, hd.eq_of_nhds]
    ring

lemma start (ht : t ≤ tTurn) :
    (s g =ᶠ[𝓝 t] fun _ => 0) ∧ (θ g =ᶠ[𝓝 t] fun _ => 0) := by
  have ht' := ht.trans (turn_lt_reset.trans reset_bend).le
  constructor <;> filter_upwards [windup_before g ht, drop_before ht'] with u hu hu'
  · simp [s, hu, hu']
  · simp [θ, hu, hu']

lemma landing (ht : tPatch ≤ t) :
    (s g =ᶠ[𝓝 t] fun _ => 0) ∧ (θ g =ᶠ[𝓝 t] fun _ => drift * total) := by
  have ht' := reset_patch.le.trans ht
  constructor <;> filter_upwards [windup_after g ht', drop_after ht] with u hu hu'
  · rw [s, hu, hu', sub_self]
  · rw [θ, hu, hu', drift]
    ring

end

/-- Kinematic relation: makes the generator symmetric.
The two contributions can move only at k=1 and k=K respectively. -/
lemma coherence {g} (hg : Pilot g) (t) :
    dot (s g) t = 2 * k t ^ 3 * dot (θ g) t := by
  have dw : k t ^ 3 * dot (windup g) t = dot (windup g) t := by
    rcases le_total t tReset with h | h
    · rw [(k_one_before h).eq_of_nhds, one_pow, one_mul]
    · rw [dot_zero (windup_after g h), mul_zero]
  have dd : k t ^ 3 * (ω⁻¹ * dot drop t) = dot drop t := by
    rcases le_total t tBend with l | l
    · simp [dot_zero (drop_before l)]
    rcases le_total tPatch t with r | r
    · simp [dot_zero (drop_after r)]
    rw [(k_eq l (r.trans patch_end.le)).eq_of_nhds, K_cube,
      mul_inv_cancel_left₀ (cpowN_pos _).ne']
  have hw := (regular_windup hg).regAt (x := t) univ_mem
  have hd := regular_drop.regAt (x := t) univ_mem
  have hd' := (RegularAt.const ω⁻¹).mul hd
  unfold dot s θ
  rw [hw.cdr.dirDerivWithin_sub hd.cdr, (hw.sub hd').cdr.dirDerivWithin_const_mul,
    hw.cdr.dirDerivWithin_sub hd'.cdr, hd.cdr.dirDerivWithin_const_mul]
  linear_combination dd - dw

/-! ## Bounds -/

lemma norm_drift : ‖drift‖ = 1 := by unfold drift; trop

lemma angle_total :
    drift * total = iquot (drift * base tReset) (2 * cpi) * (2 * cpi) :=
  mul_div_cancel₀ _ (norm_pos_iff.mp (by trop [norm_drift]))

lemma wave_total : wave (drift * total) = 1 := by
  rw [angle_total, mul_comm]
  exact wave_two_pi_mul (iquot_mem ..)

lemma close_total : ‖total - base tReset‖ ≤ 1 := by
  have h := irem_mem_Ico two_mul_cpi_pos (drift * base tReset)
  have he := AsymptoticField.norm_mono h.1 h.2.le
  rw [irem, ← angle_total, ← mul_sub] at he
  rw [norm_sub_rev]
  trop [he, norm_drift, norm_cpi]

lemma norm_total : ‖total‖ ≤ e 195 := by
  have h : ‖base tReset‖ ≤ e 195 := by unfold base; trop [sweep_length]
  rw [← sub_add_cancel total (base tReset)]
  trop [close_total, h]

/-- Time directions for preliminary estimates. -/
abbrev cap : Set 𝓡 := {v | ‖v‖ ≤ (e 185)⁻¹}

omit [FarApart] in
lemma jet_ramp (a t) : JetBound cap (ramp a) t 1 := cramp.jetNorm norm_δ.ge

lemma jet_k (t) : JetBound cap k t ‖K‖ := by
  have h := jet_ramp tReset t
  have h' := jet_ramp tEnd t
  unfold k
  jets
  trop

lemma one_le_norm_k (t) : 1 ≤ ‖k t‖ := by
  have hK : 1 ≤ K := (col_lt K_pos.le (by trop)).le
  rw [← norm_one (α := 𝓡)]
  apply AsymptoticField.norm_mono zero_le_one
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hK)
    (mul_nonneg (cstep_nonneg _) (sub_nonneg.mpr (cstep_le_one _))))

lemma k_ne (t) : k t ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (one_le_norm_k _))

lemma norm_k (t) : ‖k t‖ ≤ ‖K‖ := (jet_k _).norm

lemma jet_drop (t) : JetBound cap drop t (e 195) :=
  ((JetBound.const _).mul (jet_ramp _ _)).mono (by trop [norm_total])

lemma jet_sweep {g} (hg : Pilot g) (hl : tTurn ≤ t) (hr : t ≤ tReset) :
    JetBound cap (sweep g) t (e 195) := by
  have h : cap ⊆ {v | ‖v‖ ≤ 1} := fun _ hv => le_trans hv (show (e 185)⁻¹ ≤ 1 by trop)
  have hi : JetBound cap (fun t => t - tTurn) t 1 := by
    apply ((PositiveOrderJetBound.id (by simp) h).sub_const _).cjet
    exact (AsymptoticField.norm_mono (sub_nonneg.mpr hl)
      (sub_le_sub_right hr _)).trans_eq sweep_length
  have hg' := (hg.jet t).mono_set h
  unfold sweep base
  jets
  trop

lemma jet_windup {g} (hg : Pilot g) (t) : JetBound cap (windup g) t (e 195) := by
  rcases le_total t tTurn with hl | hl
  · exact ((JetBound.const _).congr (windup_before g hl)).mono (by trop)
  rcases le_total tReset t with hr | hr
  · exact ((JetBound.const _).congr (windup_after g hr)).mono norm_total
  have hs := jet_sweep hg hl hr
  have ho := jet_ramp tTurn t
  have hc := jet_ramp finishTime t
  unfold windup
  jets
  trop [norm_total]

lemma jet_s {g} (hg : Pilot g) (t) : JetBound cap (s g) t (e 195) :=
  ((jet_windup hg t).sub (jet_drop t)).mono (by trop)

lemma jet_θ {g} (hg : Pilot g) (t) : JetBound cap (θ g) t (e 195) := by
  have hw := jet_windup hg t
  have hd := jet_drop t
  unfold θ
  jets
  trop

/-- The end tapers contribute at most a bounded deviation. -/
lemma s_close {g} (hg : Pilot g) (hl : tTurn ≤ t) (hr : t ≤ tReset) :
    ‖s g t - base t‖ ≤ 1 := by
  have hs : ‖sweep g t - base t‖ ≤ 1 := by
    rw [sweep, add_sub_cancel_left]
    trop [(hg.jet t).norm]
  have l := (jet_ramp tTurn t).norm
  have r := (jet_ramp finishTime t).norm
  have hl' : ‖base t * (1 - ramp tTurn t)‖ ≤ 1 := by
    rcases le_total (tTurn + δ) t with ht | ht
    · simp [(ramp_after ht).eq_of_nhds]
    unfold base
    trop [l, norm_δ, AsymptoticField.norm_mono (sub_nonneg.mpr hl) (sub_le_iff_le_add'.mpr ht)]
  have hr' : ‖(total - base t) * ramp finishTime t‖ ≤ 1 := by
    rcases le_total t finishTime with ht | ht
    · simp [(ramp_before ht).eq_of_nhds]
    have h : ‖base tReset - base t‖ ≤ 1 := by
      rw [base, base, ← mul_sub, sub_sub_sub_cancel_right]
      have ht' : tReset - t ≤ δ := sub_le_comm.mp ht
      trop [norm_δ, AsymptoticField.norm_mono (sub_nonneg.mpr hr) ht']
    rw [← sub_add_sub_cancel total (base tReset)]
    trop [close_total, h, r]
  rw [s, (drop_before (hr.trans reset_bend.le)).eq_of_nhds, sub_zero,
    show windup g t - base t =
      (sweep g t - base t) * (ramp tTurn t - ramp finishTime t) -
        base t * (1 - ramp tTurn t) + (total - base t) * ramp finishTime t by
      rw [windup]
      ring]
  trop [hs, l, r, hl', hr']

end Scalars

/-! ## Matrix path

Rotation times triangular. First some quick matrix algebra. -/

variable [Scale]

section
variable (a b c : 𝓡)

def tri : AsymptoticMatrix3 := !![a, 0, b; 0, a, 0; 0, 0, c]

lemma tri_mul (d e f : 𝓡) :
    tri a b c * tri d e f = tri (a * d) (a * e + b * f) (c * f) := by
  unfold tri
  rw [Matrix.mul_fin_three]
  simp

lemma tri_det : (tri a b c).det = a * a * c := by simp [tri, Matrix.det_fin_three]

lemma tri_mulVec (v : AsymptoticVector3) :
    tri a b c *ᵥ v = ![a * v 0 + b * v 2, a * v 1, c * v 2] := by
  simp [tri, Matrix.vecHead, Matrix.vecTail]

end

lemma tri_bound {a b c : 𝓡} {m : ℝ} (ha : ‖a‖ ≤ m) (hb : ‖b‖ ≤ m) (hc : ‖c‖ ≤ m) :
    ‖tri a b c‖ ≤ m := by
  have h0 := (norm_nonneg a).trans ha
  rw [Matrix.norm_le_iff h0, Fin.forall_fin_succ]
  simp [Fin.forall_fin_succ, tri, h0, ha, hb, hc]

lemma det_rot (a : 𝓡) : (rot a).det = 1 := by
  simp [rot, Matrix.det_fin_three]
  linear_combination csin_sq_add_ccos_sq a

lemma rot_orth (a : 𝓡) : (rot a)ᵀ * rot a = 1 := by
  have h : (rot a)ᵀ = !![ccos a, 0, csin a; 0, 1, 0; -csin a, 0, ccos a] :=
    Matrix.eta_fin_three _
  rw [h, rot, Matrix.mul_fin_three, Matrix.one_fin_three]
  simp [mul_comm]
  constructor <;> linear_combination csin_sq_add_ccos_sq a

lemma rot_eq_one {a : 𝓡} (ha : wave a = 1) : rot a = 1 := by
  simp [rot, ccos, csin, ha, Matrix.one_fin_three]

variable [p : Params]

section
variable (g : 𝓡 → 𝓡) (t : 𝓡)

def R := rot (θ g t)

/-- After shear and dilation, before rotation. -/
def B := tri (k t)⁻¹ ((k t)⁻¹ * s g t) (k t ^ 2)

/-- Designed path of linear maps. -/
def A := R g t * B g t

def rate (t : 𝓡) := dot k t * (k t)⁻¹

/-- Generator seen through the rotation. -/
def Q : AsymptoticMatrix3 := !![-rate t, 0, dot (θ g) t; 0, -rate t, 0; dot (θ g) t, 0, 2 * rate t]

/-- Designed generator. -/
def gen := R g t * Q g t * (R g t)ᵀ

private def U := tri (-rate t) (2 * dot (θ g) t) (2 * rate t)
private def spin : AsymptoticMatrix3 := !![0, 0, -dot (θ g) t; 0, 0, 0; dot (θ g) t, 0, 0]

private lemma Q_eq : Q g t = spin g t + U g t := by
  simp [Q, spin, U, tri]
  ring

lemma R_orth : (R g t)ᵀ * R g t = 1 := rot_orth _

lemma gen_symm : (gen g t).IsSymm := by
  have h : (Q g t)ᵀ = Q g t := Matrix.eta_fin_three _
  rw [Matrix.IsSymm, gen, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, h, mul_assoc]

lemma trace_gen : (gen g t).trace = 0 := by
  rw [gen, Matrix.trace_mul_comm, ← mul_assoc, R_orth, one_mul]
  rw [Q, Matrix.trace_fin_three_of]
  ring

end

omit p in
@[local fun_prop]
private lemma reg_vecCons {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] {n : ℕ} {f : 𝓡 → Y} {g : 𝓡 → Fin n → Y} {S : Set 𝓡}
    (hf : RegularOn f S) (hg : RegularOn g S) :
    RegularOn (fun t => Matrix.vecCons (f t) (g t)) S := by
  apply RegularOn.pi
  intro i
  induction i using Fin.cases with
  | zero => simpa using hf
  | succ i => simpa using hg.apply i

variable {g : 𝓡 → 𝓡} {t : 𝓡}

lemma regular_R (hg : Pilot g) : Regular (R g) := by
  have h := regular_θ hg
  unfold R rot
  fun_prop

private lemma cd_R (hg : Pilot g) (t) : HasRegularDerivAlongAt t 1 (R g) (R g t * spin g t) := by
  have h : HasRegularDerivAlongAt t 1 (θ g) (dot (θ g) t) := ((regular_θ hg).regAt univ_mem).cdat _
  unfold R rot
  jets
  rw [spin, Matrix.mul_fin_three]
  simp

variable [FarApart]

lemma det_B (g t) : (B g t).det = 1 := by
  rw [B, tri_det]
  have h := k_ne t
  field_simp

lemma det_A (g t) : (A g t).det = 1 := by
  rw [A, Matrix.det_mul, det_B, R, det_rot, mul_one]

lemma regular_B (hg : Pilot g) : Regular (B g) := by
  have h := regular_s hg
  have hk := regular_k
  unfold B tri
  fun_prop (disch := exact fun t _ => k_ne t)

lemma regular_A (hg : Pilot g) : Regular (A g) := (regular_R hg).matMul (regular_B hg)

lemma regular_rate : Regular rate :=
  (regular_k.cd uniqueDiffOn_univ _).mul (regular_k.inv fun t _ => k_ne t)

lemma regular_Q (hg : Pilot g) : Regular (Q g) := by
  have hr := regular_rate
  have h : Regular (dot (θ g)) := (regular_θ hg).cd uniqueDiffOn_univ _
  unfold Q
  fun_prop

lemma regular_gen (hg : Pilot g) : Regular (gen g) :=
  ((regular_R hg).matMul (regular_Q hg)).matMul (regular_R hg).transpose

-- Differentiating both factors: R dot = R spin; B dot = U B.
-- Thus Q = spin + U. The lower left entry of U must vanish, so
-- symmetry dictates that its upper right entry is twice the
-- angular speed. That's the kinematic relation.
private lemma cd_B (hg : Pilot g) (t) : HasRegularDerivAlongAt t 1 (B g) (U g t * B g t) := by
  have hk : HasRegularDerivAlongAt t 1 k (dot k t) := (regular_k.regAt univ_mem).cdat _
  have hs : HasRegularDerivAlongAt t 1 (s g) (dot (s g) t) := ((regular_s hg).regAt univ_mem).cdat _
  have hn := k_ne t
  rw [B, U, tri_mul]
  unfold B tri
  jets
  all_goals try assumption
  rw [coherence hg, rate]
  simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp

lemma cd_A (hg : Pilot g) (t) : HasRegularDerivAlongAt t 1 (A g) (gen g t * A g t) := by
  apply ((cd_R hg t).matMul (cd_B hg t)).of_eq
  rw [gen, A, ← mul_assoc _ (R g t), mul_assoc _ (R g t)ᵀ, R_orth, mul_one, Q_eq]
  rw [mul_add, add_mul, mul_assoc _ (U g t)]

/-! Time regularity bounds for the generator. -/

abbrev cap₂ : Set 𝓡 := {v | ‖v‖ ≤ (e 184)⁻¹}

-- On shrinking the cap, we can afford trig, reciprocals and rates.
private lemma shrink {f : 𝓡 → 𝓡} (h : JetBound cap f t (e 195)) :
    PositiveOrderJetBound cap₂ f t {v | ‖v‖ ≤ 1} :=
  h.map.narrow (by trop) (by trop) (by trop)

private lemma jet_dot {f : 𝓡 → 𝓡} (h : JetBound cap f t (e 195)) :
    JetBound cap₂ (dot f) t (e 184) :=
  ((shrink h).dirDerivWithin_ball (by trop) 1).mono (by trop)

lemma jet_R (hg : Pilot g) (t) : JetBound cap₂ (R g) t 1 := by
  have h := shrink (jet_θ hg t)
  have hc := (cjet_ccos _).comp h
  have hs := (cjet_csin _).comp h
  unfold R rot
  jets
  trop

lemma jet_rate (t) : JetBound cap₂ rate t (e 184) := by
  have h : JetBound cap k t (e 195) := (jet_k t).mono (by trop)
  have h' : JetBound cap₂ k t ‖k t‖ := by
    apply PositiveOrderJetBound.cjet _ le_rfl
    exact (shrink h).mono fun _ hv => le_trans hv (one_le_norm_k t)
  exact ((jet_dot h).mul (h'.inv (k_ne t) le_rfl)).mono (by trop [one_le_norm_k t])

lemma jet_Q (hg : Pilot g) (t) : JetBound cap₂ (Q g) t (e 184) := by
  have hk := jet_rate t
  have hd := jet_dot (jet_θ hg t)
  unfold Q
  jets
  trop

lemma jet_gen (hg : Pilot g) (t) : JetBound cap₂ (gen g) t (e 184) :=
  (((jet_R hg t).matMul (jet_Q hg t)).matMul (jet_R hg t).transpose).mono (by trop)

/-! Particular times. -/

variable (g)

lemma R_landing (ht : tPatch ≤ t) : R g t = 1 := by
  rw [R, (landing g ht).2.eq_of_nhds, rot_eq_one wave_total]

lemma A_start : A g tTurn = 1 := by
  have hk := (k_one_before turn_lt_reset.le).eq_of_nhds
  obtain ⟨hs, hθ⟩ := start g (le_refl _)
  rw [A, R, B, hs.eq_of_nhds, hθ.eq_of_nhds, hk, rot_eq_one (by simp), one_mul]
  simp [tri, Matrix.one_fin_three]

lemma A_finish : A g tDepart = 1 := by
  rw [A, R_landing g patch_depart.le, one_mul, B, (landing g patch_depart.le).1.eq_of_nhds,
    (k_one_after le_rfl).eq_of_nhds]
  simp [tri, Matrix.one_fin_three]

lemma A_scan (ht : t ∈ scan) : A g t = basis g t := by
  obtain ⟨hs, hθ⟩ := scan_path g ht
  rw [A, B, R, (k_one_before (scan_hi ht)).eq_of_nhds, hs.eq_of_nhds, hθ]
  simp [basis, skew, tri]

omit [FarApart] in
lemma gen_zero (hk : dot k t = 0) (hs : dot (θ g) t = 0) : gen g t = 0 := by
  have hq : Q g t = 0 := by
    rw [Matrix.eta_fin_three 0]
    simp [Q, rate, hk, hs]
  rw [gen, hq, mul_zero, zero_mul]

lemma gen_supp (h : gen g t ≠ 0) : t ∈ Ioo tTurn tDepart := by
  constructor <;> by_contra! ht
  · exact h (gen_zero _
      (dot_zero (k_one_before (ht.trans turn_lt_reset.le))) (dot_zero (start g ht).2))
  · exact h (gen_zero _
      (dot_zero (k_one_after ht)) (dot_zero (landing g (patch_depart.le.trans ht)).2))

lemma gen_pause (ht : t ∈ pause) : gen g t = 0 :=
  gen_zero _ (dot_zero (pause_k ht)) (dot_zero (landing g ht.1).2)

lemma gen_scan {g} (hg : Pilot g) (ht : t ∈ scan) : gen g t = drive g t := by
  have h := coherence hg t
  rw [(k_one_before (scan_hi ht)).eq_of_nhds, dot_congr (scan_path g ht).1] at h
  unfold gen drive R
  rw [(scan_path g ht).2]
  dsimp only
  congr 2
  rw [show dirDerivWithin univ 1 (sweep g) t / 2 = dot
    (θ g) t by change dot _ _ / _ = _; rw [h]; ring]
  simp [Q, rate, dot_zero (k_one_before (scan_hi ht))]

/-! Metric and angular estimates. -/

variable {g}

lemma norm_A_le (hg : Pilot g) (t) :
    ‖A g t‖ ≤ max ‖(k t)⁻¹ * s g t‖ ‖k t ^ 2‖ := by
  have h : ‖(k t)⁻¹‖ ≤ ‖k t ^ 2‖ := by trop [one_le_norm_k t]
  have hb : ‖B g t‖ ≤ max ‖(k t)⁻¹ * s g t‖ ‖k t ^ 2‖ :=
    tri_bound (h.trans (le_max_right ..)) (le_max_left ..) (le_max_right ..)
  exact (norm_matMul_le_of_le (jet_R hg t).norm hb).trans_eq (one_mul _)

lemma norm_A (hg : Pilot g) (t) : ‖A g t‖ ≤ e 195 :=
  (norm_A_le hg t).trans (by trop [one_le_norm_k t, norm_k t, (jet_s hg t).norm])

lemma bilip_A (hg : Pilot g) (t) (v : AsymptoticVector3) :
    ‖A g t *ᵥ v‖ ≤ e 195 ^ 3 * ‖v‖ ∧ ‖v‖ ≤ e 195 ^ 3 * ‖A g t *ᵥ v‖ := by
  constructor
  · exact (norm_mulVec_le _ _).trans (by trop [norm_A hg t])
  · exact (norm_le_mulVec (by simp [det_A]) (norm_A hg t) v).trans (by trop)

lemma norm_A_mulVec (hg : Pilot g) (t) (v : AsymptoticVector3) :
    ‖A g t *ᵥ v‖ = ‖B g t *ᵥ v‖ := by
  rw [A, ← Matrix.mulVec_mulVec]
  apply le_antisymm
  · exact (norm_mulVec_le _ _).trans (by trop [(jet_R hg t).norm])
  · exact (norm_le_mulVec (by simp [R, det_rot]) (jet_R hg t).norm _).trans (by trop)

omit [FarApart] in
lemma probe (g) (t) (v : AsymptoticVector3) (hv : v 2 = 1) :
    ‖(k t)⁻¹ * (s g t + v 0)‖ ≤ ‖B g t *ᵥ v‖ ∧ ‖k t ^ 2‖ ≤ ‖B g t *ᵥ v‖ := by
  have h0 : (B g t *ᵥ v) 0 = (k t)⁻¹ * (s g t + v 0) := by
    simp [B, tri_mulVec, hv, mul_add, add_comm]
  have h2 : (B g t *ᵥ v) 2 = k t ^ 2 := by
    simp [B, tri_mulVec, hv]
  rw [← h0, ← h2]
  exact ⟨norm_le_pi_norm _ _, norm_le_pi_norm _ _⟩

lemma broad_A (hg : Pilot g) (t) (v : AsymptoticVector3) (hv : ‖v‖ ≤ 1) (hn : v 2 = 1) :
    ‖A g t *ᵥ v‖ = ‖A g t‖ := by
  apply le_antisymm ((norm_mulVec_le _ _).trans (by trop [hv]))
  rw [norm_A_mulVec hg]
  obtain ⟨a, b⟩ := probe g t v hn
  refine (norm_A_le hg t).trans (max_le ?_ b)
  rw [← add_sub_cancel_right (s g t) (v 0)]
  trop [a, b, (norm_le_pi_norm v 0).trans hv, one_le_norm_k t]

omit [FarApart] in
lemma baseline (g) (t) : ‖B g t *ᵥ asymptoticUnitVec 1‖ ≤ ‖(k t)⁻¹‖ := by
  rw [asymptoticUnitVec, Matrix.mulVec_single_one, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  simp [Fin.forall_fin_succ, B, tri]

lemma gap_after_error {u t x} (h : gap u t) (he : ‖x - base t‖ ≤ 1) :
    Real.exp (0.1 * p.S 195) ≤ ‖x - base u‖ := by
  have h' : Real.exp (0.1 * p.S 195) ≤ ‖base t - base u‖ := by
    rw [base, base, ← mul_sub, sub_sub_sub_cancel_right]
    unfold gap at h
    trop [h]
  rw [← sub_add_sub_cancel (base t) x] at h'
  rw [norm_sub_rev] at he
  trop [he, h']

lemma gap_or_raised (hg : Pilot g) (ht : t ∈ window) (u) (hl : gap u tTurn)
    (hr : gap u tReset) (h : gap u t) :
    Real.exp (0.1 * p.S 195) ≤ ‖s g t - base u‖ ∨ k t = K := by
  rcases le_total t tReset with hb | hb
  · exact .inl (gap_after_error h (s_close hg ht.1 hb))
  rcases le_total t tBend with hc | hc
  · rw [s, (windup_after g hb).eq_of_nhds, (drop_before hc).eq_of_nhds, sub_zero]
    exact .inl (gap_after_error hr close_total)
  rcases le_total tPatch t with hd | hd
  · rw [(landing g hd).1.eq_of_nhds]
    exact .inl (gap_after_error hl (by simp [base]))
  exact .inr ((k_eq hc (hd.trans patch_end.le)).eq_of_nhds)

lemma avoid_A (hg : Pilot g) (ht : t ∈ window) (u) (hl : gap u tTurn)
    (hr : gap u tReset) (h : gap u t) :
    ‖A g t *ᵥ asymptoticUnitVec 1‖ ≤ Real.exp (-0.1 * p.S 195) * ‖A g t *ᵥ ![-base u, 0, 1]‖ := by
  rw [norm_A_mulVec hg, norm_A_mulVec hg]
  apply (baseline g t).trans
  obtain ⟨a, b⟩ := probe g t ![-base u, 0, 1] rfl
  change ‖(k t)⁻¹ * (s g t - base u)‖ ≤ _ at a
  rcases gap_or_raised hg ht u hl hr h with c | c
  · trop [a, c]
  rw [c] at b ⊢
  trop [b]

/-! ## The moving frame

`N` takes a normalized label to side starting coordinates.
`frame` is the moving version. On the pause it's isotropic.
-/

abbrev rad := width 0.2
abbrev patchRad := rad / K

def N := tri rad 0 (rad * ω⁻¹)
def frame (g t) := A g t * N

section
omit [FarApart]

lemma rad_ne : rad ≠ 0 := (cpowN_pos _).ne'

lemma det_N : N.det = rad * rad * (rad * ω⁻¹) := tri_det ..

lemma unit_N : IsUnit N.det := by
  rw [det_N, isUnit_iff_ne_zero]
  exact norm_pos_iff.mp (by trop)

lemma frame_N_inv (g t) : frame g t * N⁻¹ = A g t := by
  rw [frame, mul_assoc, Matrix.mul_nonsing_inv _ unit_N, mul_one]

end

lemma regular_frame (hg : Pilot g) : Regular (frame g) := (regular_A hg).matMul (.const _)

lemma det_frame (g t) : (frame g t).det = N.det := by
  rw [frame, Matrix.det_mul, det_A, one_mul]

lemma unit_frame (g t) : IsUnit (frame g t).det := by rw [det_frame]; exact unit_N

lemma regular_frame_inv (hg : Pilot g) : Regular (fun t => (frame g t)⁻¹) :=
  (regular_frame hg).matInv (fun _ _ => (unit_frame _ _).ne_zero)

lemma cd_frame (hg : Pilot g) (t) : HasRegularDerivAlongAt t 1 (frame g) (gen g t * frame g t) :=
  ((cd_A hg t).matMul (.const N)).of_eq (by simp [frame, mul_assoc])

lemma norm_frame (hg : Pilot g) (t) : ‖frame g t‖ ≤ wi 0.2 := by
  have h : ‖B g t * N‖ ≤ wi 0.2 := by
    rw [B, N, tri_mul]
    apply tri_bound <;> trop [one_le_norm_k t, norm_k t, (jet_s hg t).norm]
  rw [frame, A, mul_assoc]
  exact (norm_matMul_le_of_le (jet_R hg t).norm h).trans_eq (one_mul _)

lemma inv_bound {L : AsymptoticMatrix3} (hd : L.det = N.det) (h : ‖L‖ ≤ wi 0.2) :
    ‖L⁻¹‖ ≤ e 195 ^ 2 := by
  apply (norm_inv_matrix_le _).trans
  rw [hd, det_N]
  trop [h]

lemma norm_frame_inv (hg : Pilot g) (t) : ‖(frame g t)⁻¹‖ ≤ e 195 ^ 2 :=
  inv_bound (det_frame _ _) (norm_frame hg t)

lemma norm_N_inv : ‖N⁻¹‖ ≤ e 195 ^ 2 := by
  apply inv_bound rfl
  unfold N
  apply tri_bound <;> trop

lemma frame_pause (g) (ht : t ∈ pause) : frame g t = patchRad • (1 : AsymptoticMatrix3) := by
  rw [frame, A, R_landing g ht.1, one_mul, B, (landing g ht.1).1.eq_of_nhds,
    (pause_k ht).eq_of_nhds, N, tri_mul, Matrix.one_fin_three]
  simp [tri]
  rw [← K_cube, patchRad]
  have hk := K_pos
  constructor <;> field_simp

lemma label_small {x : AsymptoticVector3} (hx : x ∈ tube) : ‖N⁻¹ *ᵥ x‖ < 1 := by
  set y := N⁻¹ *ᵥ x
  have hy : N *ᵥ y = x := mulVec_inv _ unit_N x
  simp [N, tri_mulVec] at hy
  have h0 := (norm_le_pi_norm x 0).trans hx.1
  have h1 := (norm_le_pi_norm x 1).trans hx.1
  have h2 := hx.2
  rw [← hy] at h0 h1 h2
  simp at h0 h1 h2
  rw [pi_norm_lt_iff zero_lt_one, Fin.forall_fin_succ, Fin.forall_fin_succ]
  exact ⟨by trop [h0], show ‖y 1‖ < 1 by trop [h1],
    Fin.forall_fin_one.mpr (show ‖y 2‖ < 1 by trop [h2])⟩

end HarmonicTransfer.TwoRegionControl.Shear

end

end OAI.MathematicalPhysics.NavierStokes
