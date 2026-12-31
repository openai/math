module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Bnorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Recenter and its section; basic lemmas on conormal norms
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : V 4} {k : ℕ} {α : ℝ} {f g : V 4 → E}

abbrev BCoord := ℝ × ℝ × V 3

def decenter (z y : V 4) : BCoord :=
  (y 0 - z 0, (x y - x z) / x z, ang y - ang z)

private theorem dir_ang_eq (z : V 4) : dir (ang z) = ang z := by
  by_cases h : sp z = 0
  · simp [ang, h, dir]
  · exact dir_eq (rad_ang (x_lt_iff.mpr h))

theorem recenter_zero (z : V 4) : recenter z 0 = z := by
  simp [recenter, dir_ang_eq]

theorem decenter_self (z : V 4) : decenter z z = 0 := by
  simp [decenter]

theorem recenter_decenter (hz : x z ≠ 0) (y : V 4) : recenter z (decenter z y) = y := by
  simp only [recenter, decenter, add_sub_cancel, mul_add, mul_one,
    mul_div_cancel₀ _ hz, dir_ang_eq, polar_repr]

variable {n : ℕ∞ω}

private theorem ang_ne (hz : x z < 2) : ang z ≠ 0 :=
  rad_pos_iff.mp (by rw [rad_ang hz]; exact one_pos)

theorem contDiffAt_uncurry_recenter (hz : x z < 2) :
    ContDiffAt ℝ n (Function.uncurry recenter) (z, 0) := by
  let p : V 4 × BCoord := (z, 0)
  have hd : ContDiffAt ℝ n (fun a => dir (ang a.1 + a.2.2.2)) p :=
    ContDiffAt.comp p (contDiffAt_dir (by simpa [p] using ang_ne hz))
      (((contDiffAt_ang hz).comp p contDiffAt_fst).add contDiffAt_snd.snd.snd)
  have hx := (contDiffAt_x (k := n) hz).comp p contDiffAt_fst
  exact ((contDiffAt_apply ℝ ℝ 0 z).comp p contDiffAt_fst |>.add contDiffAt_snd.fst).tx
    ((contDiffAt_const.sub (hx.mul (contDiffAt_const.add contDiffAt_snd.snd.fst))).smul hd)

theorem contDiffAt_recenter (hz : x z < 2) :
    ContDiffAt ℝ n (recenter z) 0 :=
  (contDiffAt_uncurry_recenter hz).comp 0 (contDiffAt_const.prodMk contDiffAt_id)

theorem contDiffAt_decenter {y : V 4} (hy : x y < 2) :
    ContDiffAt ℝ n (decenter z) y :=
  ((contDiffAt_apply ℝ ℝ 0 y).sub contDiffAt_const).prodMk
    ((((contDiffAt_x hy).sub contDiffAt_const).div_const _).prodMk
      ((contDiffAt_ang hy).sub contDiffAt_const))

theorem continuousAt_recenter (z : V 4) : ContinuousAt (recenter z) 0 := by
  by_cases hz : sp z = 0
  · have hx : x z = 2 := by simp [x, hz]
    have hd (v : V 3) : ‖dir v‖ ≤ 1 := by
      rcases eq_or_ne v 0 with rfl|h
      · simp
      · exact (norm_le_rad _).trans (rad_dir h).le
    let a (v : BCoord) := 2 - x z * (1 + v.2.1)
    have ha : ContinuousAt a 0 :=
      continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.add
        continuousAt_snd.fst))
    have h0 : a 0 = 0 := by simp [a, hx]
    have hs : ContinuousAt (fun v => a v • dir (ang z + v.2.2)) 0 := by
      rw [ContinuousAt, h0, zero_smul]
      refine squeeze_zero_norm (a := fun v => ‖a v‖) (fun _ => (norm_smul_le ..).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hd _))) ?_
      simpa only [h0, norm_zero] using ha.norm.tendsto
    exact (continuousAt_const.add continuousAt_fst).tx hs
  · exact (contDiffAt_recenter (n := 0) (x_lt_iff.mpr hz)).continuousAt

theorem tendsto_recenter (z : V 4) : Tendsto (recenter z) (𝓝 0) (𝓝 z) := by
  simpa only [recenter_zero] using (continuousAt_recenter z).tendsto

theorem recenter_x_joint (hz : x z < 2) :
    ∀ᶠ a in 𝓝 (z, 0), x (recenter a.1 a.2) = x a.1 * (1 + a.2.2.1) := by
  have hx : ContinuousAt (fun a : V 4 × BCoord => x a.1 * (1 + a.2.2.1)) (z, 0) :=
    (continuous_x.comp continuous_fst).continuousAt.mul
      (continuousAt_const.add continuousAt_snd.snd.fst)
  have hc := (contDiffAt_ang (k := 0) hz).comp (z, (0 : BCoord)) contDiffAt_fst
  have hd : ContinuousAt (fun a : V 4 × BCoord => ang a.1 + a.2.2.2) (z, 0) :=
    hc.continuousAt.add continuousAt_snd.snd.snd
  filter_upwards [hx.eventually (gt_mem_nhds (a := 2) (by simpa using hz)),
    hd.eventually_ne (by simpa using ang_ne hz)] with _ h1 h2
  exact x_polar _ h1 (rad_dir h2)

theorem recenter_x (hz : x z < 2) :
    ∀ᶠ v in 𝓝 0, x (recenter z v) = x z * (1 + v.2.1) :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (recenter_x_joint hz)

/-! ## Time translation -/

theorem x_add_time (z : V 4) (t : ℝ) : x (z + tx t 0) = x z := by
  rw [x, sp_add, sp_tx, add_zero]
  rfl

theorem ang_add_time (z : V 4) (t : ℝ) : ang (z + tx t 0) = ang z := by
  rw [ang, sp_add, sp_tx, add_zero]
  rfl

theorem recenter_add_time (z : V 4) (t : ℝ) (v : BCoord) :
    recenter (z + tx t 0) v = recenter z v + tx t 0 := by
  rw [recenter, x_add_time, ang_add_time, Pi.add_apply, tx_zero, add_right_comm]
  rw [polar, recenter, polar, ← tx_add, add_zero]

theorem bnorm_add_time (k : ℕ) (f : V 4 → E) (z : V 4) (t : ℝ) :
    bnorm k (fun y => f (y + tx t 0)) z = bnorm k f (z + tx t 0) := by
  simp only [bnorm, Function.comp_def, recenter_add_time]

theorem bnorm2_add_time (k : ℕ) (α : ℝ) (f : V 4 → E) (z : V 4) (t : ℝ) :
    bnorm2 k α (fun y => f (y + tx t 0)) z = bnorm2 k α f (z + tx t 0) := by
  have h : fderiv ℝ (fun y => f (y + tx t 0)) = fun y => fderiv ℝ f (y + tx t 0) :=
    funext fun y => fderiv_comp_add_right ..
  rw [bnorm2, bnorm2, x_add_time, h,
    show fderiv ℝ (fun y => fderiv ℝ f (y + tx t 0)) =
      (fun y => fderiv ℝ (fderiv ℝ f) (y + tx t 0)) from
      funext fun y => fderiv_comp_add_right ..,
    bnorm_add_time, bnorm_add_time, bnorm_add_time]

/-! ## Norms -/

theorem contDiffAt_comp_recenter (hz : x z < 2) (hf : ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (f ∘ recenter z) 0 :=
  ContDiffAt.comp 0 (by simpa only [recenter_zero] using hf) (contDiffAt_recenter hz)

theorem bnorm_congr (he : f =ᶠ[𝓝 z] g) : bnorm k f z = bnorm k g z :=
  jnorm_congr (he.comp_tendsto (tendsto_recenter z))

theorem bnorm_mono {j : ℕ} (hj : j ≤ k) : bnorm j f z ≤ bnorm k f z :=
  jnorm_mono hj

theorem bnorm_nonneg (k : ℕ) (f : V 4 → E) (z : V 4) : 0 ≤ bnorm k f z :=
  jnorm_nonneg ..

theorem bnorm_zero : bnorm 0 f z = ‖f z‖ := by
  rw [bnorm, jnorm_zero, Function.comp_apply, recenter_zero]

theorem norm_le_bnorm (k : ℕ) (f : V 4 → E) (z : V 4) : ‖f z‖ ≤ bnorm k f z :=
  bnorm_zero.ge.trans (bnorm_mono k.zero_le)

theorem bnorm_neg : bnorm k (-f) z = bnorm k f z :=
  jnorm_neg

theorem bnorm_sub_comm (k : ℕ) (f g : V 4 → E) (z : V 4) :
    bnorm k (f - g) z = bnorm k (g - f) z := by
  rw [← bnorm_neg, neg_sub]

theorem bnorm_add (hz : x z < 2) (hf : ContDiffAt ℝ k f z) (hg : ContDiffAt ℝ k g z) :
    bnorm k (f + g) z ≤ bnorm k f z + bnorm k g z :=
  jnorm_add (contDiffAt_comp_recenter hz hf) (contDiffAt_comp_recenter hz hg)

theorem bnorm_const (k : ℕ) (c : E) (z : V 4) : bnorm k (fun _ => c) z = ‖c‖ :=
  jnorm_const ..

theorem bnorm2_congr (he : f =ᶠ[𝓝 z] g) : bnorm2 k α f z = bnorm2 k α g z := by
  rw [bnorm2, bnorm2, bnorm_congr he, bnorm_congr he.fderiv, bnorm_congr he.fderiv.fderiv]

-- The last slot is immaterial when its weight isn't positive.

theorem bnorm2_mono {j : ℕ} (hj : j ≤ k) : bnorm2 j α f z ≤ bnorm2 k α f z := by
  refine max_le_max (bnorm_mono hj) (max_le ((bnorm_mono hj).trans (le_max_left ..)) ?_)
  rcases le_total 0 ((x z)^α) with hp|hn
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (bnorm_mono hj) hp)
  · exact le_max_of_le_left ((mul_nonpos_of_nonpos_of_nonneg hn (bnorm_nonneg ..)).trans
      (bnorm_nonneg ..))

theorem bnorm2_antitone {β : ℝ} (hz : x z ∈ Ioc 0 1) (h : α ≤ β) :
    bnorm2 k β f z ≤ bnorm2 k α f z :=
  max_le_max le_rfl (max_le_max le_rfl (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2 h) (bnorm_nonneg ..)))

theorem bnorm_le_bnorm2 : bnorm k f z ≤ bnorm2 k α f z := le_max_left ..

theorem bnorm_fderiv_le_bnorm2 : bnorm k (fderiv ℝ f) z ≤ bnorm2 k α f z :=
  le_max_of_le_right (le_max_left ..)

theorem last_le_bnorm2 :
    (x z)^α * bnorm k (fderiv ℝ (fderiv ℝ f)) z ≤ bnorm2 k α f z :=
  le_max_of_le_right (le_max_right ..)

theorem bnorm2_nonneg (k : ℕ) (α : ℝ) (f : V 4 → E) (z : V 4) :
    0 ≤ bnorm2 k α f z :=
  (bnorm_nonneg ..).trans bnorm_le_bnorm2

private theorem deriv_neg_eq : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ => fderiv_neg

theorem bnorm_zero_fn : bnorm k (0 : V 4 → E) z = 0 := (bnorm_const ..).trans norm_zero

theorem bnorm2_neg : bnorm2 k α (-f) z = bnorm2 k α f z := by
  simp only [bnorm2, deriv_neg_eq, bnorm_neg]

theorem bnorm2_sub_comm (k : ℕ) (α : ℝ) (f g : V 4 → E) (z : V 4) :
    bnorm2 k α (f - g) z = bnorm2 k α (g - f) z := by
  rw [← bnorm2_neg, neg_sub]

theorem bnorm2_zero (k : ℕ) (α : ℝ) (z : V 4) :
    bnorm2 k α (0 : V 4 → E) z = 0 := by
  simp only [bnorm2, fderiv_zero, bnorm_zero_fn, mul_zero, max_self]

private theorem deriv_add_eq {m : ℕ} (hf : ContDiffAt ℝ (m+1) f z)
    (hg : ContDiffAt ℝ (m+1) g z) :
    fderiv ℝ (f + g) =ᶠ[𝓝 z] fderiv ℝ f + fderiv ℝ g :=
  ((hf.eventually (by simp)).and (hg.eventually (by simp))).mono fun _ h =>
    fderiv_add (h.1.differentiableAt (by simp)) (h.2.differentiableAt (by simp))

theorem bnorm2_add (hz : x z < 2) (hf : ContDiffAt ℝ (k+2) f z)
    (hg : ContDiffAt ℝ (k+2) g z) :
    bnorm2 k α (f + g) z ≤ bnorm2 k α f z + bnorm2 k α g z := by
  have hd : (k:ℕ∞ω) ≤ k+2 := le_self_add
  have hf' : ContDiffAt ℝ (k+1) (fderiv ℝ f) z := hf.fderiv_right (by rw [add_assoc]; rfl)
  have hg' : ContDiffAt ℝ (k+1) (fderiv ℝ g) z := hg.fderiv_right (by rw [add_assoc]; rfl)
  have he : (k:ℕ∞ω)+1 ≤ k+2 := by rw [show (2:ℕ∞ω) = 1+1 from rfl, ← add_assoc]; exact le_self_add
  have e := deriv_add_eq (hf.of_le he) (hg.of_le he)
  refine max_le ?_ (max_le ?_ ?_)
  · exact (bnorm_add hz (hf.of_le hd) (hg.of_le hd)).trans
      (add_le_add bnorm_le_bnorm2 bnorm_le_bnorm2)
  · rw [bnorm_congr e]
    exact (bnorm_add hz (hf'.of_le le_self_add) (hg'.of_le le_self_add)).trans
      (add_le_add bnorm_fderiv_le_bnorm2 bnorm_fderiv_le_bnorm2)
  · rcases le_total 0 ((x z)^α) with hp|hn
    · rw [bnorm_congr (e.fderiv.trans (deriv_add_eq hf' hg'))]
      refine (mul_le_mul_of_nonneg_left
        (bnorm_add hz (hf'.fderiv_right le_rfl) (hg'.fderiv_right le_rfl)) hp).trans ?_
      rw [mul_add]
      exact add_le_add last_le_bnorm2 last_le_bnorm2
    · exact (mul_nonpos_of_nonpos_of_nonneg hn (bnorm_nonneg ..)).trans
        (add_nonneg (bnorm2_nonneg ..) (bnorm2_nonneg ..))

theorem bnorm2_triangle {v : V 4 → E} (hz : x z < 2)
    (hf : ContDiffAt ℝ (k+2) f z) (hg : ContDiffAt ℝ (k+2) g z)
    (hv : ContDiffAt ℝ (k+2) v z) :
    bnorm2 k α (f - v) z ≤ bnorm2 k α (f - g) z + bnorm2 k α (g - v) z := by
  rw [← sub_add_sub_cancel f g v]
  exact bnorm2_add hz (hf.sub hg) (hg.sub hv)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
