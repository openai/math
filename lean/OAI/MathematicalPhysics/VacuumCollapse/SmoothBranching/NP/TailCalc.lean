module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Tail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound

/-!
# Calculus in the spatial-end chamber

`slant a y` is the gradient of `T−aR`; in particular it gives the gradient
of `late`, the foliation time. We also compute the gradient of `ratioY`, the
function `T/R` describing the outflow surface. Basic lemmas on temporality,
transfer of temporality to another coordinate system, and hyperpoints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

set_option autoImplicit false

@[expose] public section
noncomputable section
open Extensions Ultra.Extensions

open _root_.Filter _root_.Set _root_.Matrix Ultra
open scoped Topology _root_.ContDiff

/-! ## Coordinate identities -/

section

variable {m n : ℕ} {k : ℕ∞ω} {f g : V n → ℝ} {x : V n} {z : V (n + 1)}

lemma eq_of_dot {u v : V n} (h : ∀ w, u ⬝ᵥ w = v ⬝ᵥ w) : u = v := by
  funext i
  simpa only [dotProduct_single, mul_one] using h (Pi.single i 1)

lemma tx_dot (t : ℝ) (v : V n) (w : V (n + 1)) :
    tx t v ⬝ᵥ w = t * w 0 + v ⬝ᵥ sp w := by
  rw [dotProduct, Fin.sum_univ_succ, tx_zero]
  simp only [dotProduct, tx_succ, sp_apply]

lemma dir_dot (v : V n) : dir v ⬝ᵥ v = rad v := by
  by_cases hv : v = 0
  · rw [hv, dotProduct_zero, rad_zero]
  conv_lhs => arg 2; rw [← rad_smul_dir v]
  rw [dotProduct_smul, rad_eq_one.mp (rad_dir hv), smul_eq_mul, mul_one]

lemma grad_proj (i : Fin n) (x : V n) :
    grad (fun z => z i) x = Pi.single i 1 := by
  funext j
  simp only [grad, pd_proj, Pi.single_apply, eq_comm]

lemma grad_neg (f : V n → ℝ) (x : V n) :
    grad (fun z => -f z) x = -grad f x :=
  funext fun _ => pd_fun_neg

lemma grad_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    grad (fun z => f z - g z) x = grad f x - grad g x :=
  funext fun _ => pd_fun_sub hf hg

lemma grad_const_sub (a : ℝ) (f : V n → ℝ) (x : V n) :
    grad (fun z => a - f z) x = -grad f x := by
  apply eq_of_dot
  intro w
  rw [neg_dotProduct, grad_dot, grad_dot, fderiv_const_sub]
  rfl

lemma grad_const_mul (a : ℝ) (f : V n → ℝ) (x : V n) :
    grad (fun z => a * f z) x = a • grad f x :=
  grad_const_smul a f x

lemma grad_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    grad (fun z => f z * g z) x = g x • grad f x + f x • grad g x := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, grad, pd_fun_mul hf hg,
    mul_comm (g x)]

lemma grad_comp_transpose {f : V m → ℝ} {ψ : V n → V m}
    (hf : DifferentiableAt ℝ f (ψ x)) (hψ : DifferentiableAt ℝ ψ x) :
    grad (fun z => f (ψ z)) x = (jacmat ψ x)ᵀ *ᵥ grad f (ψ x) := by
  rw [grad_comp hf hψ]
  funext i
  rw [← grad_dot, dotProduct_comm]
  rfl

lemma grad_rad (hx : x ≠ 0) : grad rad x = dir x := by
  apply eq_of_dot
  intro w
  rw [grad_dot, fderiv_rad hx]

lemma contDiffAt_rad_sp (hz : sp z ≠ 0) :
    ContDiffAt ℝ k (fun z => rad (sp z)) z :=
  (contDiffAt_rad hz).comp z contDiff_sp.contDiffAt

lemma differentiableAt_rad_sp (hz : sp z ≠ 0) :
    DifferentiableAt ℝ (fun z => rad (sp z)) z :=
  (differentiableAt_rad hz).comp z (differentiable_sp z)

lemma grad_rad_sp (hz : sp z ≠ 0) :
    grad (fun z => rad (sp z)) z = tx 0 (dir (sp z)) := by
  have hsp : fderiv ℝ sp z = spCLM n := (spCLM n).hasFDerivAt.fderiv
  apply eq_of_dot
  intro w
  rw [grad_dot, fderiv_fun_comp z (differentiableAt_rad hz) (differentiable_sp z),
    ContinuousLinearMap.comp_apply, fderiv_rad hz, hsp, spCLM_apply, tx_dot,
    zero_mul, zero_add]

end

/-! ## Slanted gradients -/

variable {a d : ℝ} {y : V 4} {k : ℕ∞ω}

def slant (a : ℝ) (y : V 4) : V 4 := tx 1 ((-a) • dir (sp y))

lemma slant_dot (a : ℝ) (y v : V 4) :
    slant a y ⬝ᵥ v = v 0 - a * (dir (sp y) ⬝ᵥ sp v) := by
  rw [slant, tx_dot, one_mul, smul_dotProduct, smul_eq_mul, neg_mul]
  rfl

lemma slant_dot_self (a : ℝ) (y : V 4) :
    slant a y ⬝ᵥ y = y 0 - a * rad (sp y) := by
  rw [slant_dot, dir_dot]

lemma slant_zero (a : ℝ) (y : V 4) : slant a y 0 = 1 := tx_zero ..

lemma slant_eq (a : ℝ) (y : V 4) :
    slant a y = Pi.single 0 1 - a • tx 0 (dir (sp y)) := by
  rw [slant, ← tx_smul, ← tx_single_zero, ← tx_sub, mul_zero, sub_zero, zero_sub, neg_smul]

lemma slant_smul (a : ℝ) (hd : 0 < d) (y : V 4) :
    slant a (d • y) = slant a y := by
  rw [slant, sp_smul, dir_smul hd]
  rfl

lemma bil_slant (a b : ℝ) (hy : sp y ≠ 0) :
    bil (eta 4) (slant a y) (slant b y) = a * b - 1 := by
  rw [slant, slant, bil_eta_tx, smul_dotProduct, dotProduct_smul,
    rad_eq_one.mp (rad_dir hy), smul_eq_mul, smul_eq_mul]
  ring

lemma slant_temporal (ha : |a| < 1) (hy : sp y ≠ 0) :
    (Cone.minkowski 4).temporal (slant a y) := by
  rw [(Cone.good_minkowski 4).temporal_iff_bil (Cone.minkowski_time_single_zero 4),
    Cone.minkowski_g, inv_eta, bil_slant a a hy, sub_neg, ← sq,
    sq_lt_one_iff_abs_lt_one, dotProduct_single, slant_zero, mul_one]
  exact ⟨ha, one_pos⟩

lemma slant_mono (ha : |a| ≤ 1) (hy : sp y ≠ 0) :
    (Cone.minkowski 4).mono (slant a y) := by
  rw [(Cone.good_minkowski 4).mono_iff_bil (Cone.minkowski_time_single_zero 4),
    Cone.minkowski_g, inv_eta, bil_slant a a hy, sub_nonpos, ← sq,
    sq_le_one_iff_abs_le_one, dotProduct_single, slant_zero, mul_one]
  exact ⟨ha, zero_le_one⟩

lemma contDiffAt_slant (a : ℝ) (hy : sp y ≠ 0) : ContDiffAt ℝ k (slant a) y :=
  contDiffAt_const.tx ((contDiffAt_const (c := -a)).smul
    ((contDiffAt_dir hy).comp y contDiff_sp.contDiffAt))

lemma slant_grad (a : ℝ) (hy : sp y ≠ 0) :
    grad (fun z => z 0 - a * rad (sp z)) y = slant a y := by
  rw [grad_sub (differentiableAt_apply 0 y) ((differentiableAt_rad_sp hy).const_mul a),
    grad_proj, grad_const_mul, grad_rad_sp hy, slant_eq]

lemma grad_gap (hy : sp y ≠ 0) : grad gap y = -slant 0.4 y := by
  rw [show gap = fun z => -(z 0 - 0.4 * rad (sp z)) from
    funext fun _ => (neg_sub ..).symm, grad_neg, slant_grad _ hy]

lemma grad_gap_dot (hy : sp y ≠ 0) : grad gap y ⬝ᵥ y = gap y := by
  rw [grad_gap hy, neg_dotProduct, slant_dot_self, neg_sub]
  rfl

lemma contDiffAt_late (hy : sp y ≠ 0) : ContDiffAt ℝ k late y :=
  contDiffAt_const.sub (contDiffAt_gap hy)

lemma grad_late (hy : sp y ≠ 0) : grad late y = slant 0.4 y := by
  unfold late
  rw [grad_const_sub, grad_gap hy, neg_neg]

lemma grad_late_smul (hy : sp y ≠ 0) (hd : 0 ≤ d) :
    grad (fun z => late (d • z)) y = d • slant 0.4 y := by
  unfold late
  simp only [gap_smul hd]
  rw [grad_const_sub, grad_const_mul, grad_gap hy, smul_neg, neg_neg]

lemma temporal_grad_late (hy : sp y ≠ 0) :
    (Cone.minkowski 4).temporal (grad late y) := by
  rw [grad_late hy]
  exact slant_temporal (by norm_num) hy

/-! ## Time-radius ratio -/

def ratioY (y : V 4) : ℝ := y 0 / rad (sp y)

lemma ratioY_smul (hd : 0 < d) (y : V 4) : ratioY (d • y) = ratioY y := by
  rw [ratioY, sp_smul, rad_smul, abs_of_pos hd, Pi.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ hd.ne']
  rfl

lemma ratioY_mul_rad (hy : sp y ≠ 0) : ratioY y * rad (sp y) = y 0 :=
  div_mul_cancel₀ _ (rad_pos_iff.mpr hy).ne'

lemma ratioY_le_iff (hy : sp y ≠ 0) : ratioY y ≤ a ↔ y 0 ≤ a * rad (sp y) :=
  div_le_iff₀ (rad_pos_iff.mpr hy)

lemma le_ratioY_iff (hy : sp y ≠ 0) : a ≤ ratioY y ↔ a * rad (sp y) ≤ y 0 :=
  le_div_iff₀ (rad_pos_iff.mpr hy)

lemma mem_zone_iff_ratioY (hy : sp y ≠ 0) :
    y ∈ zone a ↔ ratioY y ∈ Icc (-1) a := by
  rw [mem_Icc, le_ratioY_iff hy, ratioY_le_iff hy, neg_one_mul, zone, mem_ofPred,
    and_iff_right (rad_pos_iff.mpr hy)]

lemma contDiffAt_ratioY (hy : sp y ≠ 0) : ContDiffAt ℝ k ratioY y :=
  ContDiffAt.div (by fun_prop) (contDiffAt_rad_sp hy) (rad_pos_iff.mpr hy).ne'

lemma grad_ratioY (hy : sp y ≠ 0) :
    grad ratioY y = (rad (sp y))⁻¹ • slant (ratioY y) y := by
  have he : (fun z => ratioY z * rad (sp z)) =ᶠ[𝓝 y] fun z => z 0 := by
    filter_upwards [continuous_sp.continuousAt.eventually_ne hy] with z hz using
      ratioY_mul_rad hz
  have hr := grad_congr he
  rw [grad_mul ((contDiffAt_ratioY hy).differentiableAt one_ne_zero)
    (differentiableAt_rad_sp hy), grad_rad_sp hy, grad_proj, ← eq_sub_iff_add_eq,
    ← slant_eq] at hr
  rw [← hr, inv_smul_smul₀ (rad_pos_iff.mpr hy).ne']

lemma temporal_grad_ratioY (hy : sp y ≠ 0) (ha : |ratioY y| < 1) :
    (Cone.minkowski 4).temporal (grad ratioY y) := by
  rw [grad_ratioY hy]
  exact (slant_temporal ha hy).smul (inv_pos.mpr (rad_pos_iff.mpr hy))

/-! ## Transfer back to the sliced metric -/

/-- Relates two metric values in temporal coordinates, when changing
variables (with Jacobian J) and multiplying by a positive factor d. -/
structure SliceTransfer (g h J : Mat 4 4) (d : ℝ) : Prop where
  sliced : Sliced g
  sliced' : Sliced h
  det_ne : J.det ≠ 0
  pos : 0 < d
  cone_eq : Cone.ofSlice h = ((Cone.ofSlice g).pull J).scale d

namespace SliceTransfer

variable {g h J : Mat 4 4} {ψ : V 4 → V 4} {p : V 4}

lemma of_pull (hh : Sliced h)
    (he : h = d • pull g J) (hd : 0 < d)
    (ht : (Cone.ofSlice h).temporal (Jᵀ *ᵥ Pi.single 0 1)) :
    SliceTransfer g h J d := by
  have ec : Cone.ofSlice h = ((Cone.ofSlice g).pull J).scale d := by
    refine Cone.eq he fun v => ?_
    have neg (x : ℝ) : d * x < 0 ↔ x < 0 := smul_neg_iff_of_pos_left hd
    rw [Cone.scale_time, Cone.pull_time, hh.good.time_iff_temporal ht, Cone.ofSlice_time,
      Cone.ofSlice_g, he, smul_bil, neg, bil_pull, transpose_mulVec_dot,
      single_dotProduct, one_mul]
  have good := hh.good
  rw [ec, Cone.scale_good_iff hd, Cone.pull_good_iff] at good
  rw [ec, Cone.scale_temporal _ hd, Cone.pull_temporal _ good.2] at ht
  exact ⟨good.1.sliced ht, hh, good.2, hd, ec⟩

lemma of_pull_grad (hh : Sliced h) (hψ : DifferentiableAt ℝ ψ y)
    (he : h = d • pull g (jacmat ψ y)) (hd : 0 < d)
    (ht : (Cone.ofSlice h).temporal (grad (fun w => ψ w 0) y)) :
    SliceTransfer g h (jacmat ψ y) d := by
  rw [grad_comp_transpose (differentiableAt_apply 0 (ψ y)) hψ, grad_proj] at ht
  exact of_pull hh he hd ht

lemma metric_eq (hs : SliceTransfer g h J d) :
    h = d • pull g J :=
  congrArg Cone.g hs.cone_eq

lemma temporal_iff (hs : SliceTransfer g h J d) :
    (Cone.ofSlice h).temporal (Jᵀ *ᵥ p) ↔ (Cone.ofSlice g).temporal p := by
  rw [hs.cone_eq, Cone.scale_temporal _ hs.pos, Cone.pull_temporal _ hs.det_ne]

lemma temporal_grad_iff (hs : SliceTransfer g h (jacmat ψ y) d)
    {f : V 4 → ℝ} (hf : DifferentiableAt ℝ f (ψ y)) (hψ : DifferentiableAt ℝ ψ y) :
    (Cone.ofSlice h).temporal (grad (fun w => f (ψ w)) y) ↔
      (Cone.ofSlice g).temporal (grad f (ψ y)) := by
  rw [grad_comp_transpose hf hψ, hs.temporal_iff]

end SliceTransfer

/-! ## Hyperpoints of the chamber -/

lemma exists_Icc_of_sameOrder_one {x : Hy ℝ} (hx : Ev (0 < x)) (h : x ≐ 1) :
    ∃ d c : ℝ, 0 < d ∧ Ev (x ∈ Icc d c) := by
  obtain ⟨c, hc⟩ := bound_one_iff.mp h.1
  obtain ⟨d, hd, hd'⟩ := h.2
  refine ⟨1 / d, c, by positivity, ?_⟩
  filter_upwards [hx, hc, hd'] with i hi hc' hd''
  rw [abs_one, abs_of_pos hi] at hd''
  exact ⟨(div_le_iff₀' hd).mpr hd'', le_trans (le_abs_self _) hc'⟩

lemma sameOrder_one_of_near_pos {x : Hy ℝ} (hx : Near (𝓝 a) x) (ha : 0 < a) :
    x ≐ 1 := by
  constructor
  · obtain ⟨C, -, h⟩ := hx.bounded
    exact bound_one_iff.mpr ⟨C, h.mono (fun h => h.le)⟩
  · obtain ⟨b, hb, hba⟩ := exists_between ha
    refine .of_at b⁻¹ ?_
    filter_upwards [(Near.const b).ev_lt hx hba] with i hi
    rw [abs_one]
    exact (inv_mul_cancel₀ hb.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hi.le.trans (le_abs_self _)) (by positivity))

variable {u : Hy (V 4)}

lemma exists_near_zone (ha : a < 0.4) (hu : Ev (u ∈ zone a)) (hg : gap u ≐ 1) :
    ∃ y ∈ zone a, Near (𝓝 y) u := by
  obtain ⟨d, c, hd, hdc⟩ := exists_Icc_of_sameOrder_one (hu.mono fun h => gap_pos ha h) hg
  obtain ⟨y, hy, hn⟩ := (isCompact_zone_inter ha hd c).exists_near
    (x := u) (ev_and.mpr ⟨hu, hdc⟩)
  exact ⟨y, hy.1, hn⟩

lemma sameOrder_gap_of_near_zone (ha : a < 0.4) (hy : y ∈ zone a) (hn : Near (𝓝 y) u) :
    gap u ≐ 1 :=
  sameOrder_one_of_near_pos (hn.map_nhds continuous_gap.continuousAt) (gap_pos ha hy)

lemma sameOrder_gap (ha : a < 0.4) (hu : Ev (u ∈ zone a)) :
    gap u ≐ rad (sp u) := by
  constructor
  · refine .of_at 1.4 ?_
    filter_upwards [hu] with i hi
    rw [abs_of_pos (gap_pos ha hi), abs_of_pos hi.1]
    exact gap_upper hi
  · refine .of_at (0.4 - a)⁻¹ ?_
    filter_upwards [hu] with i hi
    rw [abs_of_pos (gap_pos ha hi), abs_of_pos hi.1,
      le_inv_mul_iff₀ (sub_pos.mpr ha)]
    exact gap_lower hi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
