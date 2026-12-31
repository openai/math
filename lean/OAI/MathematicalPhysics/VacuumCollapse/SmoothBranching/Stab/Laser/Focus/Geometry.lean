module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Beam
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Geometry for the focusing calculation

Scaled pointwise jets (`Magnify`), elementary functions, conical coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow Ultra.JGrow

open WJ Ultra
open _root_.Filter
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {b : Budget} {s r A B : Hy ℝ} {x : Hy X} {z : Hy E}

/-! ### Chart -/

lemma sj_sp {n : ℕ} {f : Hy (E → V (n+1))} (hf : SmoothJetAt b A f z) :
    SmoothJetAt b A (fun y => sp (f y)) z :=
  .pi fun i => hf.apply i.succ

lemma sj_tx {n : ℕ} {t : Hy (E → ℝ)} {f : Hy (E → V n)}
    (ht : SmoothJetAt b A t z) (hf : SmoothJetAt b A f z) :
    SmoothJetAt b A (fun y => tx (t y) (f y)) z :=
  (ht.prodMk hf).map (txCLE n).toContinuousLinearMap

lemma sj_id_zero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SmoothJetAt Budget.base 1 (fun v : E => v) 0 :=
  .id (by simp only [norm_zero]; ugrow [])

def factor (s r : ℝ) : X := tx s (fun _ => r)

lemma zoom_apply (s r : ℝ) (x v : X) (i : Fin 4) :
    zoom s r x v i = x i + factor s r i * v i := by
  cases i using Fin.cases <;> simp [zoom, factor, sp]

lemma zero_zoom (s r : ℝ) (x v : X) : zoom s r x v 0 = x 0 + s * v 0 := by simp [zoom]
lemma sp_zoom (s r : ℝ) (x v : X) : sp (zoom s r x v) = sp x + r • sp v := by
  ext; simp [zoom, sp]

@[simp] lemma zoom_zero (s r : ℝ) (x : X) : zoom s r x 0 = x := by ext; simp [zoom_apply]

def unzoom (s r : ℝ) (x y : X) : X :=
  tx ((y 0 - x 0) / s) (r⁻¹ • (sp y - sp x))

section
variable {s r : ℝ} {n : ℕ∞ω}

lemma unzoom_apply (s r : ℝ) (x y : X) (i : Fin 4) :
    unzoom s r x y i = (y i - x i) / factor s r i := by
  cases i using Fin.cases <;> simp [unzoom, factor, sp, div_eq_inv_mul]

lemma factor_ne (hs : s ≠ 0) (hr : r ≠ 0) (i : Fin 4) : factor s r i ≠ 0 := by
  cases i using Fin.cases <;> simp [factor, hs, hr]

lemma zoom_unzoom (hs : s ≠ 0) (hr : r ≠ 0) (x y : X) :
    zoom s r x (unzoom s r x y) = y := by
  ext i
  rw [zoom_apply, unzoom_apply, mul_div_cancel₀ _ (factor_ne hs hr _)]
  abel

lemma unzoom_zoom (hs : s ≠ 0) (hr : r ≠ 0) (x v : X) :
    unzoom s r x (zoom s r x v) = v := by
  ext i
  rw [unzoom_apply, zoom_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ (factor_ne hs hr _)]

@[simp] lemma unzoom_self (s r : ℝ) (x : X) : unzoom s r x x = 0 := by
  ext; simp [unzoom_apply]

lemma cd_zoom (s r : ℝ) (x : X) : ContDiff ℝ n (zoom s r x) := by
  apply contDiff_pi.mpr; intro i
  simp only [zoom_apply]
  exact contDiff_const.add (contDiff_const.mul (contDiff_apply ..))

lemma cd_unzoom (s r : ℝ) (x : X) : ContDiff ℝ n (unzoom s r x) := by
  apply contDiff_pi.mpr; intro i
  simp only [unzoom_apply]
  exact ((contDiff_apply ..).sub contDiff_const).div_const _

lemma pd_zoom (s r : ℝ) (x v : X) (i : Fin 4) :
    pd i (zoom s r x) v = factor s r i • Pi.single i 1 := by
  ext j
  have dz := (cd_zoom s r x).differentiable (n := 1) one_ne_zero v
  have dc := differentiableAt_const (factor s r j) (𝕜 := ℝ) (x := v)
  have dj := differentiableAt_apply (𝕜 := ℝ) j (f := v)
  rw [← pd_apply dz]
  simp only [zoom_apply]
  rw [pd_fun_add (differentiableAt_const _) (dc.fun_mul dj), pd_fun_mul dc dj, pd_const,
    pd_const, zero_add, zero_mul, zero_add]
  rw [show (fun x : X => x j) = fun x : X => id x j from rfl, pd_apply differentiableAt_id, pd_id]
  by_cases h : j = i <;> simp [h]

end

namespace Magnify

variable {u : Hy (X → F)}

lemma value (hu : Magnify b s r x A u) : ‖u x‖ ≲[b] A := by
  simpa only [zoom_zero] using hu.val

lemma local_eq {v : Hy (X → F)} (hu : Magnify b s r x A u)
    (h : Ev (v =ᶠ[𝓝 x] u)) :
    Magnify b s r x A v := by
  apply hu.congr
  filter_upwards [h] with i e
  have t := (cd_zoom (n := 1) s r x).continuous.tendsto 0
  rw [zoom_zero] at t
  exact e.comp_tendsto t

lemma via_unzoom {f : Hy (E → X)} (hu : Magnify b s r x A u)
    (hs : Ev (s ≠ 0)) (hr : Ev (r ≠ 0)) (he : Ev (f z = x))
    (hj : SmoothJetAt b 1 (fun y => unzoom s r x (f y)) z) :
    SmoothJetAt b A (fun y => u (f y)) z := by
  refine (hj.comp_left (hu.congr_point ?_)).congr ?_
  · filter_upwards [he] with i e; simp only [e, unzoom_self]
  · filter_upwards [hs,hr] with i h k; exact .of_forall fun y => by simp only [zoom_unzoom h k]

lemma via {f : Hy (E → X)} (hu : Magnify b s r x A u)
    (hs : Ev (s ≠ 0)) (hr : Ev (r ≠ 0)) (he : Ev (f z = x))
    (ht : SmoothJetAt b s (fun y => f y 0 - x 0) z)
    (hx : SmoothJetAt b r (fun y => sp (f y) - sp x) z) :
    SmoothJetAt b A (fun y => u (f y)) z := by
  apply hu.via_unzoom hs hr he
  exact sj_tx (by jgrow [ht]) (by jgrow [hx])

lemma shrink {t d : Hy ℝ} (hu : Magnify b s r x A u)
    (hs : Ev (s ≠ 0)) (hr : Ev (r ≠ 0))
    (ht : t ≲[b] s) (hd : d ≲[b] r) : Magnify b t d x A u := by
  apply hu.via hs hr (.of_forall (zoom_zero ..))
  · simp only [zero_zoom, add_sub_cancel_left]
    jgrow [sj_id_zero X,ht]
  · simp only [sp_zoom, add_sub_cancel_left]
    jgrow [sj_sp (sj_id_zero X),hd]

lemma cd (hu : Magnify b s r x A u) (hs : Ev (s ≠ 0)) (hr : Ev (r ≠ 0)) :
    Ev (ContDiffAt ℝ ∞ u x) := by
  filter_upwards [hu.sm,hs,hr] with i h p q
  rw [← unzoom_self s r x] at h
  simpa only [zoom_unzoom p q] using h.fun_comp x (cd_unzoom s r x).contDiffAt

lemma deriv (hu : Magnify b s r x A u) (hs : Ev (s ≠ 0)) (hr : Ev (r ≠ 0)) (i : Fin 4) :
    Magnify b s r x (A / factor s r i) (pd i u) := by
  have hd : SmoothJetAt b (A / factor s r i)
      (fun y => (factor s r i)⁻¹ • pd i (u ∘ zoom s r x) y) 0 := by
    simp only [Function.comp_def]
    jgrow [hu.pd i]
  apply hd.congr
  filter_upwards [hu.cd hs hr,hs,hr] with j h p q
  have dz := cd_zoom (n := 1) s r x
  have t := dz.continuous.tendsto 0
  rw [zoom_zero] at t
  filter_upwards [t.eventually ((h.of_le (m := 1) (by decide)).eventually (by decide))]
    with y d
  rw [pd_comp (d.differentiableAt one_ne_zero) (dz.differentiable one_ne_zero y),
    pd_zoom, map_smul, inv_smul_smul₀ (factor_ne p q _)]
  rfl

lemma dt (hu : Magnify b s r x A u) (hs : Ev (s ≠ 0)) (hr : Ev (r ≠ 0)) :
    Magnify b s r x (A / s) (pd 0 u) := by
  simpa only [factor, tx_zero] using hu.deriv hs hr 0

lemma dx (hu : Magnify b s r x A u) (hs : Ev (s ≠ 0)) (hr : Ev (r ≠ 0)) (i : Fin 3) :
    Magnify b s r x (A / r) (pd i.succ u) := by
  simpa only [factor, tx_succ] using hu.deriv hs hr i.succ

lemma pd_le (hu : Magnify b s r x A u) (hs : Ev (s ≠ 0)) (hr : Ev (r ≠ 0))
    (h : r ≲[b] s) (i : Fin 4) :
    Magnify b s r x (A / r) (pd i u) := by
  cases i using Fin.cases with
  | zero => exact (hu.dt hs hr).mono (by ugrow [h,hr])
  | succ j => exact hu.dx hs hr j

protected lemma grad (hu : Magnify b s r x A u) (hs : Ev (s ≠ 0)) (hr : Ev (r ≠ 0))
    (h : r ≲[b] s) :
    Magnify b s r x (A / r) (grad u) :=
  .pi fun i => hu.pd_le hs hr h i

protected lemma hess (hu : Magnify b s r x A u) (hs : Ev (s ≠ 0)) (hr : Ev (r ≠ 0))
    (h : r ≲[b] s) :
    Magnify b s r x (A / r^2) (hess u) :=
  .pi fun i => .pi fun j => ((hu.pd_le hs hr h j).pd_le hs hr h i).mono (by ugrow [])

lemma time (s r : Hy ℝ) (x : Hy X) :
    Magnify Budget.base s r x s (fun y => y 0 - x 0) := by
  simp only [Magnify, zero_zoom, add_sub_cancel_left]
  jgrow [sj_id_zero X]

lemma space (s r : Hy ℝ) (x : Hy X) :
    Magnify Budget.base s r x r (fun y => sp y - sp x) := by
  simp only [Magnify, sp_zoom, add_sub_cancel_left]
  jgrow [sj_sp (sj_id_zero X)]

protected lemma sp (s : Hy ℝ) (hx : ‖sp x‖ ≲[b] r) :
    Magnify b s r x r sp := by
  simp only [Magnify, sp_zoom]
  jgrow [sj_sp (sj_id_zero X),hx]

protected lemma rot (hu : Magnify b s r x A u) (hs : Ev (s ≠ 0)) (hr : Ev (r ≠ 0))
    (hx : ‖sp x‖ ≲[b] r) (i j : Fin 3) :
    Magnify b s r x A (rot i j u) := by
  have hdx (k : Fin 3) : Magnify b s r x r (fun y => y k.succ) :=
    (Magnify.sp s hx).apply k
  unfold rot
  jgrow [hu.dx hs hr i, hu.dx hs hr j, hdx i, hdx j]

lemma centered (x : Hy X) (hs : s ≲[b] A) (hr : r ≲[b] A) :
    Magnify b s r x A (fun y => y - x) := by
  simp only [Magnify, zoom, add_sub_cancel_left]
  apply sj_tx
  · jgrow [sj_id_zero X,hs]
  · jgrow [sj_sp (sj_id_zero X),hr]

lemma of_sj (h : SmoothJetAt b A u x) (hs : s ≲[b] 1) (hr : r ≲[b] 1) :
    Magnify b s r x A u := by
  apply JAt.comp_centered (f := zoom s r x)
  · simp only [zoom_zero]; exact h
  · simp only [zoom_zero]
    exact centered x hs hr

lemma sj (h : Magnify b s r x A u) (hs : 1 ≲[b] s) (hr : 1 ≲[b] r) :
    SmoothJetAt b A u x := by
  have h₁ := h.shrink (by ugrow [hs]) (by ugrow [hr]) hs hr
  have hc := h₁.congr_point (y := -x + x) (.of_forall (neg_add_cancel _).symm)
  apply (hc.comp_add_left (-x)).congr
  exact .of_forall (.of_forall fun y => by
    simp only [zoom, one_mul, one_smul, tx_sp, ← add_assoc, add_neg_cancel, zero_add])

end Magnify

/-! ### Cone -/

lemma radius_nonneg (x : X) : 0 ≤ radius x := rad_nonneg _

lemma radius_pos {x : X} : 0 < radius x ↔ sp x ≠ 0 := rad_pos_iff

private def spL : X →L[ℝ] V 3 :=
  .pi (fun i => .proj i.succ)

lemma cd_sp {n : ℕ∞ω} : ContDiff ℝ n (sp (n := 3)) :=
  spL.contDiff

lemma continuous_radius : Continuous radius :=
  continuous_rad.comp spL.continuous

variable {n : ℕ∞ω}

lemma cd_radius {x : X} (h : 0 < radius x) : ContDiffAt ℝ n radius x :=
  (contDiffAt_rad (radius_pos.mp h)).comp x cd_sp.contDiffAt

lemma cd_cone {x : X} (h : 0 < radius x) (i : Bool) : ContDiffAt ℝ n (cone i) x :=
  (contDiff_apply ..).contDiffAt.add (contDiffAt_const.mul (cd_radius h))

lemma grad_radius {x : X} (h : 0 < radius x) : grad radius x = tx 0 (dir (sp x)) := by
  have hx : spL x ≠ 0 := radius_pos.mp h
  funext i
  change fderiv ℝ (rad ∘ spL) x (Pi.single i 1) = _
  rw [fderiv_comp _ (differentiableAt_rad hx) spL.differentiableAt, spL.fderiv,
    ContinuousLinearMap.comp_apply, fderiv_rad hx]
  change dir (sp x) ⬝ᵥ sp (Pi.single i 1 : X) = _
  cases i using Fin.cases with
  | zero =>
    rw [show sp (Pi.single 0 1 : X) = 0 by ext; simp [sp], dotProduct_zero, tx_zero]
  | succ j =>
    rw [show sp (Pi.single j.succ 1 : X) = Pi.single j 1 by
          ext; simp [sp, Pi.single_apply],
        dotProduct_single, mul_one, tx_succ]

lemma grad_cone {x : X} (h : 0 < radius x) (i : Bool) :
    grad (cone i) x = tx 1 (sign i • dir (sp x)) := by
  have d := (cd_radius (n := 1) h).differentiableAt one_ne_zero
  have c := differentiableAt_const (sign i) (𝕜 := ℝ) (x := x)
  funext j
  unfold grad cone
  rw [pd_fun_add (differentiableAt_apply 0 x) (c.fun_mul d), pd_fun_mul c d,
    pd_const, zero_mul, zero_add]
  change pd j (fun x : X => id x 0) x + sign i * grad radius x j = _
  rw [grad_radius h, pd_apply differentiableAt_id, pd_id]
  cases j using Fin.cases <;> simp

lemma size_radius (x : Hy X) : ‖sp x‖ ≐ radius x := by
  unfold radius
  have h : Ev (‖sp x‖ ≤ rad (sp x)) := .of_forall (norm_le_rad _)
  have l : Ev (rad (sp x) ≤ √(3 : ℕ) * ‖sp x‖) := .of_forall (rad_le _)
  ugrow [h,l]

lemma radius_le (x : Hy X) : radius x ≲ ‖x‖ := by
  have h : Ev (‖sp x‖ ≤ ‖spL‖ * ‖x‖) := .of_forall (spL.le_opNorm _)
  ugrow [h,size_radius x]

lemma sj_rad {m : ℕ} {f : Hy (E → V m)}
    (hf : SmoothJetAt b (rad (f z)) f z) (hp : Ev (0 < rad (f z))) :
    SmoothJetAt b (rad (f z)) (fun y => rad (f y)) z := by
  have h : SmoothJetAt b 1 (fun y => (rad (f z))⁻¹ • f y) z := by jgrow [hf]
  have c := h.comp_left (g := rad) (A := 1) (.of_compact (isCompact_rad_eq 1)
    (fun _ (e : rad _ = 1) => contDiffAt_rad (rad_pos_iff.mp (by rw [e]; exact zero_lt_one)))
    (hp.mono fun p => show rad _ = 1 by rw [rad_smul, abs_of_pos (inv_pos.mpr p),
      inv_mul_cancel₀ p.ne']))
  have g : SmoothJetAt b (rad (f z)) (fun y => rad (f z) * rad ((rad (f z))⁻¹ • f y)) z := by
    jgrow [c]
  exact g.congr (hp.mono fun p => .of_forall fun y => by simp only [rad_smul,
    abs_of_pos (inv_pos.mpr p), mul_inv_cancel_left₀ p.ne'])

lemma mag_sp (s : Hy ℝ) (hl : r ≲[b] radius x) :
    Magnify b s r x (radius x) sp := by
  simp only [Magnify, sp_zoom]
  jgrow [sj_sp (sj_id_zero X), size_radius x, hl]

lemma mag_radius (s : Hy ℝ) (hp : Ev (0 < radius x)) (hl : r ≲[b] radius x) :
    Magnify b s r x (radius x) radius := by
  have h := mag_sp s hl
  have g : Magnify b s r x (radius (zoom s r x 0)) radius := by
    apply sj_rad (f := fun y => sp (zoom s r x y))
    · simp only [zoom_zero]; exact h
    · simp only [zoom_zero]; exact hp
  simpa only [zoom_zero] using g

lemma mag_dir (s : Hy ℝ) (hp : Ev (0 < radius x)) (hl : r ≲[b] radius x) :
    Magnify b s r x 1 (fun y => dir (sp y)) := by
  have hv : Ev (radius (zoom s r x 0) = radius x) := .of_forall (by simp)
  change Magnify b s r x 1 (fun y => (radius y)⁻¹ • sp y)
  jgrow [mag_radius s hp hl, mag_sp s hl, hp, hv]

lemma mag_grad_cone (s : Hy ℝ) (hp : Ev (0 < radius x)) (hl : r ≲[b] radius x) (i : Bool) :
    Magnify b s r x 1 (grad (cone i)) := by
  have h : Magnify b s r x 1 (fun y => tx 1 (sign i • dir (sp y))) :=
    sj_tx (by jgrow []) (by jgrow [mag_dir s hp hl])
  exact h.local_eq (hp.mono fun p => ((continuous_radius.tendsto _).eventually
    (lt_mem_nhds p)).mono fun _ q => grad_cone q i)

/-! ### Cutoffs -/

lemma sj_transition {f : Hy (E → ℝ)}
    (hc : Ev (ContinuousAt f z))
    (hf : Ev (f z ∈ Set.Icc 0 1) → SmoothJetAt b 1 f z) :
    SmoothJetAt b 1 (fun y => Real.smoothTransition (f y)) z := by
  by_cases h : Ev (f z < 0)
  · apply (JAt.zero (F := ℝ)).congr
    filter_upwards [h,hc] with i p c
    exact (c.tendsto.eventually (gt_mem_nhds p)).mono fun _ q =>
      Real.smoothTransition.zero_of_nonpos q.le
  by_cases k : Ev (1 < f z)
  · apply (JAt.const (F := ℝ) (c := 1) (by ugrow [])).congr
    filter_upwards [k,hc] with i p c
    exact (c.tendsto.eventually (lt_mem_nhds p)).mono fun _ q =>
      Real.smoothTransition.one_of_one_le q.le
  have e := (ev_not.mpr h).and (ev_not.mpr k)
  simp only [not_lt] at e
  exact (hf e).comp_left (.of_compact isCompact_Icc
    (fun _ _ => Real.smoothTransition.contDiff.contDiffAt) e)

/-- Cut *in* outside radius `d`, one from radius `2d`. -/
def shell (d : ℝ) (x : X) : ℝ := Real.smoothTransition (radius x / d - 1)

lemma shell_zero {d : ℝ} {x : X} (hd : 0 < d) (hx : radius x ≤ d) :
    shell d x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hd).mpr hx))

lemma shell_one {d : ℝ} {x : X} (hd : 0 < d) (hx : 2*d ≤ radius x) :
    shell d x = 1 :=
  Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr
    (by rw [one_add_one_eq_two]; exact (le_div_iff₀ hd).mpr hx))

lemma mag_shell (s : Hy ℝ) {d : Hy ℝ} (hd : Ev (0 < d)) (hr : r ≲[b] radius x + d) :
    Magnify b s r x 1 (shell d) := by
  apply sj_transition
  · apply Ev.of_forall
    intro i
    exact (((continuous_radius.comp (cd_zoom (n := 1) s r x).continuous).div_const d).sub
      (continuous_const (y := 1))).continuousAt
  intro h
  simp only [zoom_zero, Set.mem_Icc] at h
  have he : Ev (d ≤ radius x ∧ radius x ≤ 2*d) := by
    filter_upwards [hd,h] with i p g
    exact ⟨(one_le_div p).mp (sub_nonneg.mp g.1),
      (div_le_iff₀ p).mp (by linarith only [g.2])⟩
  have hp : Ev (0 < radius x) := by ugrow [hd,he]
  have hl : r ≲[b] radius x := by ugrow [hr,he,hp,hd]
  jgrow [mag_radius s hp hl, hd, he, hp]

lemma rr_def (K : ℝ) (x : X) :
    rr K x = K⁻¹ + shell K⁻¹ x * (radius x - K⁻¹) := by
  simp only [rr, shell, div_eq_inv_mul, inv_inv]

lemma rr_small {K : ℝ} {x : X} (hK : 0 < K) (hx : radius x ≤ K⁻¹) :
    rr K x = K⁻¹ := by
  simp [rr_def, shell_zero (inv_pos.mpr hK) hx]

lemma rr_large {K : ℝ} {x : X} (hK : 0 < K) (hx : 2*K⁻¹ ≤ radius x) :
    rr K x = radius x := by
  rw [rr_def, shell_one (inv_pos.mpr hK) hx, one_mul]
  abel

lemma rr_bounds {K : ℝ} (hK : 0 < K) (x : X) :
    K⁻¹ ≤ rr K x ∧ radius x ≤ 2 * rr K x ∧ rr K x ≤ radius x + K⁻¹ := by
  have p := inv_pos.mpr hK
  by_cases h : radius x ≤ K⁻¹
  · rw [rr_small hK h]
    exact ⟨le_rfl, by linarith, le_add_of_nonneg_left (radius_nonneg _)⟩
  by_cases g : 2*K⁻¹ ≤ radius x
  · rw [rr_large hK g]
    constructor
    · linarith
    constructor <;> linarith
  have a : 0 ≤ shell K⁻¹ x := Real.smoothTransition.nonneg _
  have b : shell K⁻¹ x ≤ 1 := Real.smoothTransition.le_one _
  have q := sub_nonneg.mpr (le_of_not_ge h)
  rw [rr_def]
  have l := le_add_of_nonneg_right (a := K⁻¹) (mul_nonneg a q)
  exact ⟨l, (le_of_not_ge g).trans (by gcongr),
    by linarith only [mul_le_of_le_one_left q b,p]⟩

lemma rr_pos {K : ℝ} (hK : 0 < K) (x : X) : 0 < rr K x :=
  (inv_pos.mpr hK).trans_le (rr_bounds hK x).1

lemma rr_size (W : Scale) (x : Hy X) :
    (rr W.K x ≐ radius x + W.K⁻¹) ∧ Ev (0 < rr W.K x ∧ 0 ≤ radius x) := by
  have h := W.K_pos.mono fun k => rr_bounds k x
  have r : Ev (0 ≤ radius x) := .of_forall (radius_nonneg _)
  exact ⟨by ugrow [h,W.K_pos,r], (W.K_pos.mono fun k => rr_pos k x).and r⟩

lemma rr_ne (W : Scale) (x : Hy X) : Ev (rr W.K x ≠ 0) :=
  W.K_pos.mono fun k => (rr_pos k x).ne'

lemma mag_rr (W : Scale) (x : Hy X) (s : Hy ℝ) :
    Magnify Budget.base s (rr W.K x) x (rr W.K x) (rr W.K) := by
  have rw := rr_size W x
  have hp := W.K_pos
  by_cases q : Ev (radius x < W.K⁻¹)
  · apply Magnify.local_eq (u := fun _ => W.K⁻¹) (by jgrow [hp,rw])
    filter_upwards [q,hp] with i h k
    exact ((continuous_radius.tendsto _).eventually (gt_mem_nhds h)).mono fun _ p =>
      rr_small k p.le
  have p := ev_not.mpr q
  have hr : Ev (0 < radius x) := by ugrow [p,hp]
  have l : rr W.K x ≲[Budget.base] radius x := by ugrow [p,rw,hp]
  have sh := mag_shell s (d := W.K⁻¹) (by ugrow [hp]) (b := Budget.base)
    (r := rr W.K x) (x := x) (by ugrow [rw])
  apply Magnify.local_eq (u := fun y => W.K⁻¹ + shell W.K⁻¹ y * (radius y - W.K⁻¹))
  · jgrow [sh, mag_radius s hr l, rw,hp]
  · exact .of_forall (.of_forall (rr_def _))

/-! ### Harmonics -/

section

variable (A B : E × E) (θ φ : ℝ)

lemma wavelet_zero : wavelet (0 : E × E) θ = 0 := by simp [wavelet]

lemma wavelet_add : wavelet (A + B) θ = wavelet A θ + wavelet B θ := by
  simp only [wavelet, Prod.fst_add, Prod.snd_add, smul_add]
  abel

lemma wavelet_smul (c : ℝ) : wavelet (c • A) θ = c • wavelet A θ := by
  simp [wavelet, smul_comm _ c, smul_add]

lemma wavelet_add_pi : wavelet A (θ + Real.pi) = -wavelet A θ := by
  simp [wavelet]
  abel

lemma wavelet_pow_shift :
    wavelet A (θ + Real.pi/2 + Real.pi/2) = -wavelet A θ := by
  rw [add_assoc, add_halves, wavelet_add_pi]

lemma wavelet_shift :
    wavelet A (θ + φ) =
      wavelet (wavelet A θ, wavelet A (θ + Real.pi/2)) φ := by
  simp only [wavelet, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [Real.cos_add, Real.sin_add]
  simp only [sub_smul, add_smul, smul_add, smul_smul, smul_neg, neg_smul, mul_comm]
  abel

lemma wavelet_map (L : E →L[ℝ] F) :
    wavelet (L A.1, L A.2) θ = L (wavelet A θ) := by simp [wavelet]

end

lemma cd_wavelet {A : E → F × F} {θ : E → ℝ} {x : E}
    (ha : ContDiffAt ℝ n A x) (ht : ContDiffAt ℝ n θ x) :
    ContDiffAt ℝ n (fun y => wavelet (A y) (θ y)) x :=
  (ht.cos.smul ha.fst).add (ht.sin.smul ha.snd)

lemma fderiv_wavelet {A : E → F × F} {θ : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ A x) (ht : DifferentiableAt ℝ θ x) (v : E) :
    fderiv ℝ (fun y => wavelet (A y) (θ y)) x v =
      wavelet (fderiv ℝ A x v) (θ x) +
      fderiv ℝ θ x v • wavelet (A x) (θ x + Real.pi/2) := by
  unfold wavelet
  rw [((ht.hasFDerivAt.cos.fun_smul ha.hasFDerivAt.fst).fun_add
    (ht.hasFDerivAt.sin.fun_smul ha.hasFDerivAt.snd)).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, smul_add, smul_eq_mul, smul_smul, mul_comm]
  exact add_add_add_comm ..

lemma pd_wavelet {A : X → F × F} {θ : X → ℝ} {x : X}
    (ha : DifferentiableAt ℝ A x) (ht : DifferentiableAt ℝ θ x) (i : Fin 4) :
    pd i (fun y => wavelet (A y) (θ y)) x =
      wavelet (pd i A x) (θ x) +
      pd i θ x • wavelet (A x) (θ x + Real.pi/2) :=
  fderiv_wavelet ha ht _

lemma pd_wavelet_fixed {A : X → F × F} {x : X}
    (ha : DifferentiableAt ℝ A x) (θ : ℝ) (i : Fin 4) :
    pd i (fun y => wavelet (A y) θ) x = wavelet (pd i A x) θ := by
  rw [pd_wavelet ha (differentiableAt_const _), pd_const, zero_smul, add_zero]

lemma j2_wavelet {A : X → F × F} {θ : X → ℝ} {x : X}
    (ha : ContDiffAt ℝ 2 A x) (ht : ContDiffAt ℝ 2 θ x) :
    j2 (fun y => wavelet (A y) (θ y)) x =
      j2 (fun y => wavelet (A y) (θ x)) x +
        crossJet (jCov θ x) (j1 (fun y => wavelet (A y) (θ x + Real.pi/2)) x) -
        (0, topHess (grad θ x) (wavelet (A x) (θ x))) := by
  have da := ha.differentiableAt (by decide)
  have dt := ht.differentiableAt (by decide)
  simp only [j2, j1, jCov, crossJet, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero]
  apply Prod.ext
  · refine Prod.ext rfl (funext fun i => ?_)
    simp only [Pi.add_apply, grad, modGrad]
    rw [pd_wavelet da dt, pd_wavelet_fixed da]
  funext i j
  have da' := ha.pd j (m := 1) le_rfl
  have dt' := ht.pd j (m := 1) le_rfl
  have e : pd j (fun y => wavelet (A y) (θ y)) =ᶠ[𝓝 x]
      fun y => wavelet (pd j A y) (θ y) +
        pd j θ y • wavelet (A y) (θ y + Real.pi/2) := by
    filter_upwards [ha.eventually (by decide), ht.eventually (by decide)] with y a t
    exact pd_wavelet (a.differentiableAt (by decide)) (t.differentiableAt (by decide)) j
  have c : pd j (fun y => wavelet (A y) (θ x)) =ᶠ[𝓝 x]
      fun y => wavelet (pd j A y) (θ x) :=
    (ha.eventually (by decide)).mono fun _ a =>
      pd_wavelet_fixed (a.differentiableAt (by decide)) _ _
  have d₁ := (cd_wavelet da' (ht.of_le (by decide))).differentiableAt one_ne_zero
  have d₂ := dt'.differentiableAt one_ne_zero
  have d₃ := (cd_wavelet ha (ht.add (contDiffAt_const (c := Real.pi/2)))).differentiableAt
    (by decide)
  simp only [hess, Pi.sub_apply, Pi.add_apply, topHess, grad]
  rw [e.pd_eq, c.pd_eq, pd_fun_add d₁ (d₂.fun_smul d₃), pd_fun_smul d₂ d₃,
    pd_wavelet (da'.differentiableAt one_ne_zero) dt,
    pd_wavelet da (dt.fun_add (differentiableAt_const _)), pd_fun_add dt (differentiableAt_const _),
    pd_const, add_zero, wavelet_pow_shift]
  simp only [pd_wavelet_fixed da, pd_wavelet_fixed (da'.differentiableAt one_ne_zero),
    smul_add, smul_neg, smul_smul, mul_comm]
  abel

lemma sj_trig (t : Hy ℝ) :
    SmoothJetAt Budget.base 1 Real.cos t ∧ SmoothJetAt Budget.base 1 Real.sin t := by
  have h₁ : SmoothJetAt Budget.base 1 Real.cos (-t + t) :=
    .of_compact (isCompact_singleton (x := 0)) (fun _ _ => contDiffAt_id.cos)
      (.of_forall (neg_add_cancel _))
  have h₂ : SmoothJetAt Budget.base 1 Real.sin (-t + t) :=
    .of_compact (isCompact_singleton (x := 0)) (fun _ _ => contDiffAt_id.sin)
      (.of_forall (neg_add_cancel _))
  have c := h₁.comp_add_left (x := t) (-t)
  have s := h₂.comp_add_left (x := t) (-t)
  have hc : Ev (|Real.cos t| ≤ 1) := .of_forall (Real.abs_cos_le_one _)
  have hs : Ev (|Real.sin t| ≤ 1) := .of_forall (Real.abs_sin_le_one _)
  constructor
  · apply JAt.congr (f := fun y => Real.cos t * Real.cos (-t+y) - Real.sin t * Real.sin (-t+y))
      (by jgrow [c,s,hc,hs])
    exact .of_forall (.of_forall fun _ => by simp only [← Real.cos_add, ← add_assoc,
      add_neg_cancel, zero_add])
  · apply JAt.congr (f := fun y => Real.sin t * Real.cos (-t+y) + Real.cos t * Real.sin (-t+y))
      (by jgrow [c,s,hc,hs])
    exact .of_forall (.of_forall fun _ => by simp only [← Real.sin_add, ← add_assoc,
      add_neg_cancel, zero_add])

lemma sj_wavelet {a : Hy (E → F × F)} {θ : Hy (E → ℝ)}
    (ha : SmoothJetAt b A a z)
    (ht : SmoothJetAt b 1 (fun y => θ y - θ z) z) :
    SmoothJetAt b A (fun y => wavelet (a y) (θ y)) z := by
  have c := ((sj_trig (θ z)).1.mono_budget (Budget.base_le b)).comp_centered (f := θ) ht
  have s := ((sj_trig (θ z)).2.mono_budget (Budget.base_le b)).comp_centered (f := θ) ht
  unfold wavelet
  jgrow [ha,c,s]

/-! ### Rotations -/

section

variable {f g : X → E} {x : X} (i j : Fin 3)

lemma cd_rot {m : ℕ∞ω} (hf : ContDiffAt ℝ n f x) (le : m + 1 ≤ n) :
    ContDiffAt ℝ m (rot i j f) x :=
  ((contDiff_apply ..).contDiffAt.smul (hf.pd _ le)).sub
    ((contDiff_apply ..).contDiffAt.smul (hf.pd _ le))

lemma rot_congr (h : f =ᶠ[𝓝 x] g) :
    rot i j f x = rot i j g x := by simp only [rot, h.pd_eq]

lemma rot_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    rot i j (fun y => f y + g y) x = rot i j f x + rot i j g x := by
  simp only [rot, pd_fun_add hf hg, smul_add]
  abel

lemma rot_comp {g : E → F} (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    rot i j (g ∘ f) x = fderiv ℝ g (f x) (rot i j f x) := by
  simp only [rot, pd_comp hg hf, map_sub, map_smul]

lemma rot_smul {c : X → ℝ} (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) :
    rot i j (fun y => c y • f y) x = rot i j c x • f x + c x • rot i j f x := by
  simp only [rot, pd_fun_smul hc hf, smul_add, smul_sub, sub_smul, smul_smul, smul_eq_mul, mul_comm]
  abel

lemma rot_bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : X → F}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    rot i j (fun y => L (f y) (g y)) x =
      L (rot i j f x) (g x) + L (f x) (rot i j g x) := by
  simp only [rot, pd_bilinear L hf hg, smul_add, map_sub, map_smul, sub_apply, smul_apply]
  abel

lemma rot_axis (h : ¬ 0 < radius x) (f : X → E) : rot i j f x = 0 := by
  have hz : sp x = 0 := not_not.mp (radius_pos.not.mp h)
  simp [rot, show ∀ k : Fin 3, x k.succ = 0 from fun k => congrFun hz k]

lemma rot_radius : rot i j radius x = 0 := by
  by_cases h : 0 < radius x
  · change x i.succ * grad radius x j.succ - x j.succ * grad radius x i.succ = 0
    simp only [grad_radius h, tx_succ, dir, sp, Pi.smul_apply, smul_eq_mul]
    ring
  exact rot_axis i j h _

lemma rot_cone (σ : Bool) : rot i j (cone σ) x = 0 := by
  by_cases h : 0 < radius x
  · change x i.succ * grad _ x j.succ - x j.succ * grad _ x i.succ = 0
    simp only [grad_cone h, tx_succ, dir, sp, Pi.smul_apply, smul_eq_mul]
    ring
  exact rot_axis i j h _

end

/-- Smoothly cut off radial functions have zero time and angular
derivatives. -/
lemma radial_cut {g : ℝ → E} (hg : ContDiff ℝ ∞ g)
    (h : g =ᶠ[𝓝 0] (fun _ => g 0)) :
    ContDiff ℝ ∞ (g ∘ radius) ∧
      pd 0 (g ∘ radius) = 0 ∧ (∀ i j, rot i j (g ∘ radius) = 0) := by
  suffices ∀ x : X, ContDiffAt ℝ ∞ (g ∘ radius) x ∧
      pd 0 (g ∘ radius) x = 0 ∧ (∀ i j, rot i j (g ∘ radius) x = 0) from
    ⟨contDiff_iff_contDiffAt.mpr (fun x => (this x).1), funext fun x => (this x).2.1,
      fun i j => funext fun x => (this x).2.2 i j⟩
  intro x
  by_cases hx : 0 < radius x
  · have d := cd_radius (n := ∞) hx
    have d₁ := hg.differentiable (by decide) (radius x)
    have d₂ := d.differentiableAt (by decide)
    refine ⟨hg.contDiffAt.comp x d, ?_, fun i j => ?_⟩
    · rw [pd_comp d₁ d₂, show pd 0 radius x = grad radius x 0 from rfl,
        grad_radius hx, tx_zero, map_zero]
    · rw [rot_comp i j d₁ d₂, rot_radius, map_zero]
  · have t := continuous_radius.tendsto x
    rw [le_antisymm (not_lt.mp hx) (radius_nonneg _)] at t
    have e : g ∘ radius =ᶠ[𝓝 x] (fun _ => g 0) := h.comp_tendsto t
    exact ⟨contDiffAt_const.congr_of_eventuallyEq e, e.pd_eq.trans (pd_const _),
      fun i j => rot_axis i j hx _⟩

private lemma core_eq {f : ℝ → ℝ} (hf : Continuous f) (h : f 0 < 0) :
    ∀ᶠ t in 𝓝 0, Real.smoothTransition (f t) = 0 :=
  ((hf.tendsto 0).eventually (gt_mem_nhds h)).mono fun _ p =>
    Real.smoothTransition.zero_of_nonpos p.le

lemma shell_info (d : ℝ) :
    ContDiff ℝ ∞ (shell d) ∧ pd 0 (shell d) = 0 ∧ (∀ i j, rot i j (shell d) = 0) := by
  have c := (contDiff_id (𝕜 := ℝ) (n := ∞) |>.div_const d).sub (contDiff_const (c := 1))
  apply radial_cut (Real.smoothTransition.contDiff.comp c)
  have h := core_eq c.continuous (by simp)
  exact h.mono fun _ g => g.trans h.self_of_nhds.symm

lemma rr_info (K : ℝ) :
    ContDiff ℝ ∞ (rr K) ∧ pd 0 (rr K) = 0 ∧ (∀ i j, rot i j (rr K) = 0) := by
  have c : ContDiff ℝ ∞ (fun t => K*t-1) := (contDiff_const.mul contDiff_id).sub contDiff_const
  apply radial_cut (g := fun t => K⁻¹ + Real.smoothTransition (K*t-1) * (t-K⁻¹))
  · exact contDiff_const.add ((Real.smoothTransition.contDiff.comp c).mul
      (contDiff_id.sub contDiff_const))
  · have h := core_eq c.continuous (by simp)
    filter_upwards [h] with x e
    rw [e, h.self_of_nhds, zero_mul, zero_mul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
