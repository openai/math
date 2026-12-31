module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.BrightnessTen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasPhysical
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame

/-!
# Gas coefficients

Smoothness and homogeneity of the coefficients for brightness transport
and stress. Relations between masked/normalized and physical quantities.
Cf. V.C1.1.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Bichar MeasureTheory

/-! ## Smoothness -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}

theorem cd_vecMulVec {d : ℕ} {u v : E → V d} {x : E}
    (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y => vecMulVec (u y) (v y)) x :=
  contDiffAt_matrix.mpr fun i j => (contDiffAt_pi.mp hu i).mul (contDiffAt_pi.mp hv j)

theorem volume_pos {G : Mat 4 4} (h : Sliced G) : 0 < √(-G.det) :=
  Real.sqrt_pos.mpr (neg_pos.mpr h.det_neg)

section

variable {G : E → Mat 4 4} {j : E → Fin 4 → Mat 4 4}
  {θ : E → V 4} {p : E → V 3} {x : E}

variable (hG : ContDiffAt ℝ n G x) (hj : ContDiffAt ℝ n j x)
  (hθ : ContDiffAt ℝ n θ x) (hp : ContDiffAt ℝ n p x)
  (hs : Sliced (G x)) (hne : p x ≠ 0)

section
include hG hp hs hne

theorem contDiffAt_wav : ContDiffAt ℝ n (fun y => wav (G y) (p y)) x :=
  ((cd_wav hs hne).comp x (hG.prodMk hp) :)

theorem contDiffAt_aff : ContDiffAt ℝ n (fun y => aff (G y) (p y)) x :=
  ((cd_aff hs hne).comp x (hG.prodMk hp) :)

theorem contDiffAt_tang : ContDiffAt ℝ n (fun y => tang (G y) (p y)) x :=
  ((cd_tang hs hne).comp x (hG.prodMk hp) :)

theorem contDiffAt_vel : ContDiffAt ℝ n (fun y => Bichar.vel (G y) (p y)) x :=
  ((cd_vel hs hne).comp x (hG.prodMk hp) :)

theorem cd_bare : ContDiffAt ℝ n (fun y => bare (G y) (p y)) x := by
  have ht := contDiffAt_tang hG hp hs hne
  exact (contDiffAt_aff hG hp hs hne).neg.smul (cd_vecMulVec ht ht)

include hj

theorem cd_push : ContDiffAt ℝ n (fun y => push (G y) (j y) (p y)) x := by
  have ht := contDiffAt_tang hG hp hs hne
  exact contDiffAt_pi.mpr fun i => ((contDiffAt_aff hG hp hs hne).div_const _).mul
    ((contDiffAt_pi.mp hj i.succ).bil ht ht)

theorem cd_gain : ContDiffAt ℝ n (fun y => gain (G y) (j y) (p y)) x :=
  (hp.dotProduct (cd_push hG hj hp hs hne)).div (((contDiffAt_rad hne).comp x hp).pow _)
    (pow_ne_zero _ (rad_eq_zero.not.mpr hne))

theorem cd_turn : ContDiffAt ℝ n (fun y => turn (G y) (j y) (p y)) x :=
  (cd_push hG hj hp hs hne).sub ((cd_gain hG hj hp hs hne).smul hp)

include hθ in
theorem cd_rate : ContDiffAt ℝ n (fun y => rate (G y) (j y) (θ y) (p y)) x :=
  (contDiffAt_const.mul (hθ.dotProduct (contDiffAt_tang hG hp hs hne))).add
    (contDiffAt_const.mul (cd_gain hG hj hp hs hne))

end

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem cd_back_cut {f : E → W}
    (hc : ContinuousAt p x)
    (hf : ∀ y, f y ≠ 0 → 1/2 < rad (p y))
    (hne : p x ≠ 0 → ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n f x := by
  by_cases h : p x = 0
  · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    exact ((continuous_rad.continuousAt.comp hc).eventually
      (gt_mem_nhds (show rad (p x) < 1/2 by rw [h]; norm_num))).mono
        fun y hy => not_ne_iff.mp fun he => (hf y he).asymm hy
  · exact hne h

variable (hn : n ≤ ∞)

section

include hG hp hs hn

theorem cd_kernel : ContDiffAt ℝ n (fun y => kernel (G y) (p y)) x := by
  refine cd_back_cut hp.continuousAt (fun _ he => (kernel_support he).1) fun hne => ?_
  exact (((contDiff_mask_rad.of_le hn).contDiffAt.comp x hp).div
    (contDiffAt_const.mul (((contDiffAt_rad hne).comp x hp).pow _))
    (mul_ne_zero mass_pos.ne' (pow_ne_zero _ (rad_eq_zero.not.mpr hne)))).smul
      (cd_bare hG hp hs hne)

theorem cd_tensorKernel : ContDiffAt ℝ n (fun y => tensorKernel (G y) (p y)) x := by
  refine cd_back_cut hp.continuousAt
    (fun _ he => lt_trans (by norm_num) (tensorKernel_support he).1) fun hne => ?_
  have hw := contDiffAt_wav hG hp hs hne
  exact ((((contDiff_chi_rad.of_le hn).contDiffAt.comp x hp).pow 2).div
    ((contDiffAt_const.mul (hG.matrix_det.neg.sqrt (neg_ne_zero.mpr hs.det_ne))).mul
      (contDiffAt_aff hG hp hs hne).neg)
    (mul_pos (mul_pos mass_pos (volume_pos hs)) (neg_pos.mpr (aff_neg hs hne))).ne').smul
      (cd_vecMulVec hw hw)

theorem cd_densityKernel : ContDiffAt ℝ n (fun y => densityKernel (G y) (p y)) x := by
  refine cd_back_cut hp.continuousAt
    (fun _ he => lt_trans (by norm_num) (densityKernel_support he).1) fun hne => ?_
  exact ((((contDiff_chi_rad.of_le hn).contDiffAt.comp x hp).pow 2).div_const _).smul
    (cd_bare hG hp hs hne)

end

open EAlg in
theorem cd_kernelTen {T : E → Ten ℝ}
    (hT : ContDiffAt ℝ n T x) (hp : ContDiffAt ℝ n p x)
    (hs : Sliced (mat (T x))) (hn : n ≤ ∞) :
    ContDiffAt ℝ n (fun y => kernelTen (T y) (p y)) x :=
  (dualTen.contDiff.contDiffAt.comp x
    (cd_kernel (mat.contDiff.contDiffAt.comp x hT) hp hs hn) :)

theorem cd_cross {A : E → Mat 4 4} {σ : E → ℝ}
    (hG : ContDiffAt ℝ n G x) (hA : ContDiffAt ℝ n A x) (hσ : ContDiffAt ℝ n σ x)
    (hp : ContDiffAt ℝ n p x)
    (hs : Sliced (G x)) (hd : (A x).det ≠ 0) (hne : p x ≠ 0) :
    ContDiffAt ℝ n (fun y => cross (G y) (A y) (σ y) (p y)) x :=
  (hσ.smul ((hA.matrix_inv hd).matrix_transpose.matrix_mulVec
    (contDiffAt_wav hG hp hs hne))).sp

end

variable {x : V 4} {p : V 3} {g : Met}

theorem cd_jet_family {f : E → Met} {u : E} {z : E → V 4}
    (hf : ContDiffAt ℝ (n+1) (Function.uncurry f) (u, z u))
    (hz : ContDiffAt ℝ n z u) (hne : z u ≠ 0) :
    ContDiffAt ℝ n (fun v => jet (f v) (z v)) u :=
  contDiffAt_pi.mpr fun _ =>
    ((contDiffAt_rad hne).comp u hz).smul ((hf.fderiv hz le_rfl).clm_apply contDiffAt_const)

theorem cd_jet (hg : ContDiffAt ℝ (n+1) g x) (hx : x ≠ 0) :
    ContDiffAt ℝ n (jet g) x :=
  contDiffAt_pi.mpr fun i => (contDiffAt_rad hx).smul (hg.pd i le_rfl)

/-! ## Scaling -/

theorem turn_dot (G j) (p : V 3) : p ⬝ᵥ turn G j p = 0 := by
  by_cases hp : p = 0
  · rw [hp, zero_dotProduct]
  rw [turn, dotProduct_sub, dotProduct_smul, smul_eq_mul, gain, ← rad_sq,
    div_mul_cancel₀ _ (pow_ne_zero _ (rad_eq_zero.not.mpr hp)), sub_self]

variable {r : ℝ}

theorem cross_smul (G A σ p) (hr : 0 ≤ r) :
    cross G A σ (r • p) = r • cross G A σ p := by
  rw [cross, wav_smul _ _ hr, mulVec_smul, smul_comm σ, sp_smul, cross]

theorem cross_zero (G A σ) : cross G A σ 0 = 0 := by simp [cross]

section

variable (G : Mat 4 4) (j : Fin 4 → Mat 4 4) (θ : V 4) (p : V 3) (hr : 0 < r)
include hr

theorem bare_smul : bare G (r • p) = r • bare G p := by
  rw [bare, aff_smul _ _ hr.le, tang_smul _ _ hr, bare, smul_smul, mul_neg]

theorem push_smul : push G j (r • p) = r • push G j p := by
  funext i
  rw [push, tang_smul _ _ hr, aff_smul _ _ hr.le, Pi.smul_apply, push, smul_eq_mul]
  rarith

theorem gain_smul : gain G j (r • p) = gain G j p := by
  rw [gain, push_smul _ _ _ hr, smul_dotProduct, dotProduct_smul, rad_smul, abs_of_pos hr,
    smul_smul, smul_eq_mul, mul_pow, ← sq, mul_div_mul_left _ _ (pow_ne_zero _ hr.ne'), gain]

theorem turn_smul : turn G j (r • p) = r • turn G j p := by
  rw [turn, push_smul _ _ _ hr, gain_smul _ _ _ hr, turn, smul_sub, smul_comm r (gain ..)]

theorem rate_smul : rate G j θ (r • p) = rate G j θ p := by
  rw [rate, tang_smul _ _ hr, gain_smul _ _ _ hr, rate]

end

theorem tang_dir (G p) : tang G (dir p) = tang G p :=
  congrArg (tx _) (vel_dir G p)

theorem turn_dir (G j) (hp : p ≠ 0) :
    turn G j (dir p) = (rad p)⁻¹ • turn G j p :=
  turn_smul _ _ _ (inv_pos.mpr (rad_pos_iff.mpr hp))

theorem rate_dir (G j θ p) : rate G j θ (dir p) = rate G j θ p := by
  by_cases hp : p = 0
  · simp [hp]
  exact rate_smul _ _ _ _ (inv_pos.mpr (rad_pos_iff.mpr hp))

/-! ## Jet actions

`push` is physical momentum change, `turn` is its projection to momentum spheres.
-/

theorem push_jet (hg : DifferentiableAt ℝ g x) (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hp : p ≠ 0) :
    push (g x) (jet g x) p = rad x • force g x p := by
  funext i
  rw [push, jet, smul_bil, Pi.smul_apply, smul_eq_mul]
  change _ = rad x * -fderiv ℝ (fun y => ham (g y) p) x (Pi.single i.succ 1)
  rw [fderiv_ham_apply hg (differentiableAt_const p) hs hp, fderiv_const_apply,
    _root_.zero_apply, zero_dotProduct, hamVar, pd]
  rarith

theorem fderiv_rad_push (G j) (hp : p ≠ 0) :
    fderiv ℝ rad p (push G j p) = gain G j p * rad p := by
  rw [fderiv_rad hp, dir, smul_dotProduct, smul_eq_mul, gain]
  field_simp [rad_eq_zero.not.mpr hp]

theorem fderiv_dir_push (G j) (hp : p ≠ 0) :
    fderiv ℝ dir p (push G j p) = turn G j (dir p) := by
  rw [turn_dir _ _ hp, fderiv_dir hp, ← fderiv_rad hp, fderiv_rad_push _ _ hp,
    mul_smul, rad_smul_dir, turn]

theorem fderiv_rad_turn (G j) (hp : p ≠ 0) :
    fderiv ℝ rad p (turn G j p) = 0 := by
  rw [fderiv_rad hp, dir, smul_dotProduct, turn_dot, smul_zero]

theorem fderiv_dir_turn (G j) (hp : p ≠ 0) :
    fderiv ℝ dir p (turn G j p) = turn G j (dir p) := by
  rw [turn_dir _ _ hp, fderiv_dir hp, ← fderiv_rad hp, fderiv_rad_turn _ _ hp, zero_smul, sub_zero]

theorem fderiv_rad_scaled (hx : x ≠ 0) (v : V 4) :
    fderiv ℝ rad x (rad x • v) = (dir x ⬝ᵥ v) * rad x := by
  rw [map_smul, fderiv_rad hx, smul_eq_mul, _root_.mul_comm]

private theorem rad_diff {d : ℕ} {z : V d} (hz : z ≠ 0) : DifferentiableAt ℝ rad z :=
  ((contDiffAt_rad hz).differentiableAt_one)

private theorem dir_diff {d : ℕ} {z : V d} (hz : z ≠ 0) : DifferentiableAt ℝ dir z :=
  ((contDiffAt_dir hz).differentiableAt_one)

/-! ## Normalized transport -/

/-- Normalized transport in the profile of exponent `k`. We multiply the rate
by `k/2` to encode physical homogeneous degree `-2*k`, i.e. `promote k`. -/
def operator (k : ℕ) (g : Met) (U : V 4 → V 3 → ℝ) (x : V 4) (p : V 3) : ℝ :=
  fderiv ℝ (Function.uncurry U) (x, p) (rad x • tang (g x) p, turn (g x) (jet g x) p) -
    (k:ℝ)/2 * rate (g x) (jet g x) (dir x) p * U x p

theorem operator_two : operator 2 = transport := by
  funext g U x p
  rw [operator, transport]
  norm_num

variable {U B : V 4 → V 3 → ℝ} {k l : ℕ}

theorem pathDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {c : ℝ → E} {v : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (c t)) (hc : HasDerivAt c v t) :
    HasDerivAt (fun s => f (c s)) (fderiv ℝ f (c t) v) t :=
  hf.hasFDerivAt.comp_hasDerivAt t hc

theorem pathDiff₂ {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {c : ℝ → E} {d : ℝ → F} {v : E} {w : F} {t : ℝ}
    (hf : DifferentiableAt ℝ f (c t, d t))
    (hc : HasDerivAt c v t) (hd : HasDerivAt d w t) :
    HasDerivAt (fun s => f (c s, d s)) (fderiv ℝ f (c t, d t) (v, w)) t :=
  pathDiff hf (hc.prodMk hd)

theorem operator_profile (g : Met) (k : ℕ)
    (h : ∀ᶠ y in 𝓝 x, Profile l (U y))
    (hd : ∀ p, p ≠ 0 → DifferentiableAt ℝ (Function.uncurry U) (x, p)) :
    Profile l (operator k g U x) := by
  intro p
  by_cases hp : p = 0
  · subst p
    rw [dir_zero, rad_zero, chi_zero]
    by_cases hl : l = 0
    · rw [hl, pow_zero, one_mul]
    have he : Function.uncurry U =ᶠ[𝓝 (x, 0)] 0 := by
      have hc : ∀ᶠ p : V 3 in 𝓝 0, rad p < 3/4 :=
        continuous_rad.continuousAt.eventually (gt_mem_nhds (by norm_num))
      filter_upwards [continuousAt_fst.eventually h, continuousAt_snd.eventually hc] with z hu hz
      exact not_ne_iff.mp fun hne => (hu.support hl hne).1.asymm hz
    rw [zero_pow hl, zero_mul, operator, h.self_of_nhds.apply_zero hl, mul_zero, sub_zero, he.fderiv_eq]
    simp
  unfold operator
  rw [tang_dir, rate_dir, h.self_of_nhds p, mul_sub]
  rw [mul_left_comm (_ * _) (chi _ ^ _)]
  congr 1
  -- Compare along a curve with normalized tangent. Its radial momentum
  -- component is stationary, so no derivative of the mask contributes.
  obtain ⟨X, rfl, hX⟩ := exists_curve x (rad x • tang (g x) p)
  obtain ⟨P, rfl, hP⟩ := exists_curve p (turn (g (X 0)) (jet g (X 0)) p)
  have hr := pathDiff (rad_diff hp) hP
  rw [fderiv_rad_turn _ _ hp] at hr
  have hχ := (pathDiff ((contDiff_chi.pow l).differentiable (by simp) _) hr)
  rw [map_zero] at hχ
  have hb := pathDiff (dir_diff hp) hP
  rw [fderiv_dir_turn _ _ hp] at hb
  have hu := hχ.mul (pathDiff₂ (hd _ (dir_eq_zero.not.mpr hp)) hX hb)
  rw [zero_mul, zero_add] at hu
  have hd' := pathDiff₂ (hd _ hp) hX hP
  exact hd'.unique
    (hu.congr_of_eventuallyEq ((hX.continuousAt.eventually h).mono fun _ he => he _))

theorem transport_profile (g : Met)
    (h : ∀ᶠ y in 𝓝 x, Profile l (U y))
    (hd : ∀ p, p ≠ 0 → DifferentiableAt ℝ (Function.uncurry U) (x, p)) :
    Profile l (transport g U x) := operator_two ▸ operator_profile g 2 h hd

theorem differentiableAt_promote (hx : x ≠ 0) (hp : p ≠ 0)
    (hd : DifferentiableAt ℝ (Function.uncurry U) (x, dir p)) :
    DifferentiableAt ℝ (Function.uncurry (promote k U)) (x, p) := by
  have ha := hd.comp (x, p) (f := fun z => (z.1, dir z.2))
    (differentiableAt_fst.prodMk ((dir_diff hp).comp (f := Prod.snd) (x, p) differentiableAt_snd))
  have hb := (((rad_diff hx).comp (f := Prod.fst) (x, p) differentiableAt_fst).pow k).mul
    (((rad_diff hp).comp (f := Prod.snd) (x, p) differentiableAt_snd).pow (2*k))
  change DifferentiableAt ℝ (fun z : V 4 × V 3 => U z.1 (dir z.2) / (rad z.1 ^ k * rad z.2 ^ (2*k))) _
  simp only [div_eq_mul_inv]
  refine (ha.mul (hb.inv ?_) :)
  exact mul_ne_zero (pow_ne_zero _ (rad_eq_zero.not.mpr hx))
    (pow_ne_zero _ (rad_eq_zero.not.mpr hp))

private theorem pow_ratio {f : ℝ → ℝ} {r a : ℝ}
    (h : HasDerivAt f (a * f r) r) (k : ℕ) :
    HasDerivAt (fun t => f t ^ k) (k * a * f r ^ k) r := by
  refine (h.pow k).congr_deriv ?_
  cases k with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one, pow_succ]; rarith

private theorem denom_ratio {f g : ℝ → ℝ} {r a b : ℝ}
    (hf : HasDerivAt f (a * f r) r) (hg : HasDerivAt g (b * g r) r) (k : ℕ) :
    HasDerivAt (fun t => f t ^ k * g t ^ (2*k))
      (k/2 * (2*a+4*b) * (f r ^ k * g r ^ (2*k))) r := by
  refine ((pow_ratio hf k).mul (pow_ratio hg (2*k))).congr_deriv ?_
  push_cast
  rarith

private theorem div_ratio {f g : ℝ → ℝ} {r a b : ℝ}
    (hf : HasDerivAt f a r) (hg : HasDerivAt g (b * g r) r) (hne : g r ≠ 0) :
    HasDerivAt (fun t => f t / g t) ((a - b * f r) / g r) r := by
  refine (hf.div hg hne).congr_deriv ?_
  field_simp

/-- Liouville transport of a promoted profile is the promoted profile transport
times `(rad x)⁻¹`. No profile assumption needed (only reads `U` at unit direction). -/
theorem liouville_promote (hg : DifferentiableAt ℝ g x)
    (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hx : x ≠ 0) (hp : p ≠ 0)
    (hd : DifferentiableAt ℝ (Function.uncurry U) (x, dir p)) (k : ℕ) :
    rad x * liouville g (promote k U) x p = promote k (operator k g U) x p := by
  rw [liouville, ← smul_eq_mul, ← map_smul, Prod.smul_mk, ← push_jet hg hs hp]
  obtain ⟨X, rfl, hX⟩ := exists_curve x (rad x • tang (g x) p)
  obtain ⟨P, rfl, hP⟩ := exists_curve p (push (g (X 0)) (jet g (X 0)) p)
  have ha := pathDiff₂ (differentiableAt_promote (k := k) hx hp hd)
    hX hP
  have hr := pathDiff (rad_diff hx) hX
  have hm := pathDiff (rad_diff hp) hP
  have hb := pathDiff (dir_diff hp) hP
  rw [fderiv_rad_scaled hx] at hr
  rw [fderiv_rad_push _ _ hp] at hm
  rw [fderiv_dir_push _ _ hp] at hb
  have hu := div_ratio (pathDiff₂ hd hX hb) (denom_ratio hr hm k)
    (mul_ne_zero (pow_ne_zero _ (rad_eq_zero.not.mpr hx))
      (pow_ne_zero _ (rad_eq_zero.not.mpr hp)))
  conv_rhs => rw [promote, operator, tang_dir, rate_dir]
  exact ha.unique hu

theorem liouville_phys (hg : DifferentiableAt ℝ g x)
    (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hx : x ≠ 0) (hp : p ≠ 0)
    (hd : DifferentiableAt ℝ (Function.uncurry U) (x, dir p)) :
    rad x * liouville g (phys U) x p = phys (transport g U) x p := by
  simpa only [operator_two, promote_two] using liouville_promote hg hs hx hp hd 2

theorem operator_dir (hg : DifferentiableAt ℝ g x)
    (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hx : x ≠ 0) (hp : p ≠ 0)
    (hd : DifferentiableAt ℝ (Function.uncurry U) (x, dir p)) (k : ℕ) :
    operator k g U x (dir p) =
      rad x ^ (k+1) * rad p ^ (2*k) * liouville g (promote k U) x p := by
  have h := liouville_promote hg hs hx hp hd k
  conv_rhs at h => rw [promote]
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ (rad_eq_zero.not.mpr hx))
    (pow_ne_zero _ (rad_eq_zero.not.mpr hp)))] at h
  rw [← h, pow_succ]
  rarith

section

variable (hg : DifferentiableAt ℝ g x) (hs : ∀ᶠ y in 𝓝 x, Sliced (g y)) (hx : x ≠ 0)
include hg hs hx

section

variable (h : ∀ᶠ y in 𝓝 x, Profile l (U y))
  (hd : ∀ p, p ≠ 0 → DifferentiableAt ℝ (Function.uncurry U) (x, p))
include h hd

theorem operator_eq_liouville (hp : p ≠ 0) (k : ℕ) :
    operator k g U x p =
      chi (rad p)^l * rad x^(k+1) * rad p^(2*k) * liouville g (promote k U) x p := by
  rw [operator_profile g k h hd p,
    operator_dir hg hs hx hp (hd _ (dir_eq_zero.not.mpr hp))]
  rarith

theorem transport_eq_liouville (hp : p ≠ 0) :
    transport g U x p =
      chi (rad p)^l * rad x^3 * rad p^4 * liouville g (phys U) x p := by
  rw [← operator_two]
  exact operator_eq_liouville hg hs hx h hd hp 2

theorem operator_zero_iff (k : ℕ) :
    (∀ p, p ≠ 0 → operator k g U x p = 0) ↔
      (∀ p, p ≠ 0 → liouville g (promote k U) x p = 0) := by
  constructor
  · intro hz p hp
    apply (mul_eq_zero.mp _).resolve_left (rad_eq_zero.not.mpr hx)
    rw [liouville_promote hg hs hx hp (hd _ (dir_eq_zero.not.mpr hp)),
      promote, hz _ (dir_eq_zero.not.mpr hp), zero_div]
  · intro hz p hp
    rw [operator_eq_liouville hg hs hx h hd hp, hz p hp, mul_zero]

theorem transport_zero_iff :
    (∀ p, p ≠ 0 → transport g U x p = 0) ↔
      (∀ p, p ≠ 0 → liouville g (phys U) x p = 0) := by
  rw [← operator_two]
  exact operator_zero_iff hg hs hx h hd 2

end
end

theorem liouville_congr {B' : V 4 → V 3 → ℝ}
    (he : Function.uncurry B =ᶠ[𝓝 (x, p)] Function.uncurry B')
    (g : Met) :
    liouville g B x p = liouville g B' x p := by
  rw [liouville, liouville, he.fderiv_eq]

theorem liouville_promote_demote (g : Met)
    (hx : x ≠ 0) (hp : p ≠ 0) (h : ∀ᶠ y in 𝓝 x, Homo (-(2*(k:ℤ))) (B y)) :
    liouville g (promote k (demote k B)) x p = liouville g B x p := by
  refine liouville_congr ?_ g
  filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds hx),
    continuousAt_fst.eventually h, continuousAt_snd.eventually (eventually_ne_nhds hp)]
    with z h₁ h₂ h₃
  exact promote_demote h₁ h₂ h₃

theorem differentiableAt_demote (hx : x ≠ 0) (hp : p ≠ 0)
    (hd : DifferentiableAt ℝ (Function.uncurry B) (x, dir p)) :
    DifferentiableAt ℝ (Function.uncurry (demote k B)) (x, p) := by
  have ha := hd.comp (x, p) (f := fun z => (z.1, dir z.2))
    (differentiableAt_fst.prodMk ((dir_diff hp).comp (f := Prod.snd) (x, p) differentiableAt_snd))
  exact ((((contDiff_chi_rad.differentiable (by simp) p).comp
    (f := Prod.snd) (x, p) differentiableAt_snd).pow k).mul
      ((((rad_diff hx).comp (f := Prod.fst) (x, p) differentiableAt_fst).pow k).mul ha) :)

theorem operator_demote (hg : DifferentiableAt ℝ g x)
    (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hx : x ≠ 0) (hp : p ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, Homo (-(2*(k:ℤ))) (B y))
    (hd : ∀ q, q ≠ 0 → DifferentiableAt ℝ (Function.uncurry B) (x, q)) :
    operator k g (demote k B) x p =
      chi (rad p)^k * rad x^(k+1) * liouville g B x (dir p) := by
  have ha := fun q hq => differentiableAt_demote (k := k) hx hq
    (hd (dir q) (dir_eq_zero.not.mpr hq))
  have hu := operator_dir hg hs hx (dir_eq_zero.not.mpr hp)
    (ha _ (by rw [dir_dir]; exact dir_eq_zero.not.mpr hp)) k
  rw [liouville_promote_demote g hx (dir_eq_zero.not.mpr hp) h,
    dir_dir, rad_dir hp, one_pow, mul_one] at hu
  rw [operator_profile g k (Eventually.of_forall <| demote_profile k B) ha p, hu,
    _root_.mul_assoc]

theorem transport_demote (hg : DifferentiableAt ℝ g x)
    (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hx : x ≠ 0) (hp : p ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, Homo (-4) (B y))
    (hd : ∀ q, q ≠ 0 → DifferentiableAt ℝ (Function.uncurry B) (x, q)) :
    transport g (demote 2 B) x p = chi (rad p)^2 * rad x^3 * liouville g B x (dir p) := by
  rw [← operator_two]
  exact operator_demote hg hs hx hp h hd

/-! ## Tensor identities -/

theorem isSymm_tensorKernel (G p) : (tensorKernel G p).IsSymm := by
  rw [tensorKernel, Matrix.IsSymm, transpose_smul, transpose_vecMulVec]

theorem isSymm_densityKernel (G p) : (densityKernel G p).IsSymm :=
  (isSymm_bare G p).smul _

theorem isSymm_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → Mat 4 4} (h : ∀ p, (f p).IsSymm) :
    (∫ p, f p ∂μ).IsSymm := by
  have e : ∫ p, (f p)ᵀ ∂μ = (∫ p, f p ∂μ)ᵀ :=
    ((transposeLinearEquiv _ _ ℝ ℝ).toContinuousLinearEquiv.integral_comp_comm (μ := μ) f :)
  exact e.symm.trans (integral_congr_ae (Eventually.of_forall h))

theorem isSymm_tensor (G B) : (tensor G B).IsSymm :=
  isSymm_integral fun p => (isSymm_tensorKernel G p).smul _

theorem isSymm_density (G B) : (density G B).IsSymm :=
  isSymm_integral fun p => (isSymm_densityKernel G p).smul _

theorem isSymm_stress (G B) : (stress G B).IsSymm :=
  isSymm_integral fun p => (isSymm_kernel G p).smul _

variable {G : Mat 4 4}

theorem trace_tensorKernel (hs : Sliced G) (p) : (G⁻¹ * tensorKernel G p).trace = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  rw [tensorKernel, Matrix.mul_smul, mul_vecMulVec, trace_smul, trace_vecMulVec,
    dotProduct_comm, ← bil, (wav_spec hs hp).null, smul_zero]

theorem trace_tensor (hs : Sliced G) (B) : (G⁻¹ * tensor G B).trace = 0 := by
  unfold tensor
  by_cases hi : Integrable (fun p => B p • tensorKernel G p)
  · let L : Mat 4 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M => (G⁻¹ * M).trace
        map_add' := fun M N => by simp only [Matrix.mul_add, trace_add]
        map_smul' := fun c M => by simp only [Matrix.mul_smul, trace_smul, RingHom.id_apply] }
    change L (∫ p, B p • tensorKernel G p) = 0
    rw [← L.integral_comp_comm hi]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun p => by
      show L (B p • tensorKernel G p) = 0
      rw [map_smul, show L _ = _ from trace_tensorKernel hs p, smul_zero])
  · rw [integral_undef hi, Matrix.mul_zero, trace_zero]

theorem pull_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : Mat 4 4} (hA : A.det ≠ 0) (f : α → Mat 4 4) :
    pull (∫ p, f p ∂μ) A = ∫ p, pull (f p) A ∂μ := by
  let L : Mat 4 4 ≃ₗ[ℝ] Mat 4 4 :=
    { toFun := fun M => pull M A
      invFun := fun M => pull M A⁻¹
      left_inv := fun M => pull_pull_inv M hA
      right_inv := fun M => pull_inv_pull M hA
      map_add' := fun _ _ => add_pull ..
      map_smul' := fun _ _ => smul_pull .. }
  exact (L.toContinuousLinearEquiv.integral_comp_comm f).symm

theorem pull_densityKernel (hs : Sliced G) (p) :
    pull (densityKernel G p) G = √(-G.det) • tensorKernel G p := by
  by_cases hp : p = 0
  · simp [hp, pull]
  rw [densityKernel, bare, smul_pull, smul_pull, pull_vecMulVec, hs.isSymm.eq, tensorKernel,
    lower_tang hs hp, smul_vecMulVec, vecMulVec_smul]
  simp only [smul_smul]
  congr 1
  field_simp [(volume_pos hs).ne', (aff_neg hs hp).ne]

theorem pull_density (hs : Sliced G) (B) :
    pull (density G B) G = √(-G.det) • tensor G B := by
  rw [density, pull_integral hs.det_ne, tensor, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [smul_pull, pull_densityKernel hs, smul_comm]

theorem density_eq (hs : Sliced G) (B) :
    density G B = √(-G.det) • pull (tensor G B) G⁻¹ := by
  rw [← smul_pull, ← pull_density hs, pull_pull_inv _ hs.det_ne]

theorem stress_eq (hs : Sliced G) (hx : x ≠ 0) (hu : Profile 2 (U x)) :
    stress G (U x) = rad x^2 • √(-G.det) • pull (tensor G (phys U x)) G⁻¹ := by
  rw [← density_eq hs, density_phys hu, smul_inv_smul₀
    (pow_ne_zero _ (rad_eq_zero.not.mpr hx))]

/-! ## Integrability -/

section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {B : V 3 → ℝ} {K : V 3 → W}
  (hc : ∀ p, p ≠ 0 → ContinuousAt B p)

include hc

private theorem continuous_masked_smul
    (hk : Continuous K) (hs : ∀ p, K p ≠ 0 → rad p ∈ Ioo (1/2) (3/2)) :
    Continuous (fun p => B p • K p) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : p = 0
  · apply (continuousAt_const (y := (0 : W))).congr
    filter_upwards [continuous_rad.continuousAt.eventually
      (gt_mem_nhds (show rad p < 1/2 by rw [hp]; norm_num))] with q hq
    rw [show K q = 0 from not_ne_iff.mp fun he => (hs q he).1.asymm hq, smul_zero]
  exact (hc p hp).smul hk.continuousAt

private theorem integrable_masked_smul
    (hk : Continuous K) (hs : ∀ p, K p ≠ 0 → rad p ∈ Ioo (1/2) (3/2)) :
    Integrable (fun p => B p • K p) := by
  refine (continuous_masked_smul hc hk hs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3/2)) ?_)
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_rad p).trans (hs p ?_).2.le
  intro h
  exact hp (show B p • K p = 0 by rw [h, smul_zero])

omit hc

private theorem band_subset : Ioo (3/4:ℝ) (5/4) ⊆ Ioo (1/2) (3/2) :=
  Ioo_subset_Ioo (by norm_num) (by norm_num)

variable (hs : Sliced G)
include hs

theorem continuous_tensorKernel : Continuous (tensorKernel G) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (cd_tensorKernel contDiffAt_const contDiffAt_id hs le_rfl).continuousAt

theorem integrable_tensorKernel (hc : ∀ p, p ≠ 0 → ContinuousAt B p) :
    Integrable (fun p => B p • tensorKernel G p) :=
  integrable_masked_smul hc (continuous_tensorKernel hs)
    (fun _ h => band_subset (tensorKernel_support h))

theorem continuous_densityKernel : Continuous (densityKernel G) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (cd_densityKernel contDiffAt_const contDiffAt_id hs le_rfl).continuousAt

theorem integrable_densityKernel (hc : ∀ p, p ≠ 0 → ContinuousAt B p) :
    Integrable (fun p => B p • densityKernel G p) :=
  integrable_masked_smul hc (continuous_densityKernel hs)
    (fun _ h => band_subset (densityKernel_support h))

theorem continuous_kernel : Continuous (kernel G) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (cd_kernel contDiffAt_const contDiffAt_id hs le_rfl).continuousAt

theorem integrable_kernel (hc : ∀ p, p ≠ 0 → ContinuousAt B p) :
    Integrable (fun p => B p • kernel G p) :=
  integrable_masked_smul hc (continuous_kernel hs)
    (fun _ h => kernel_support h)

omit hs

theorem integrable_kernelTen {G : EAlg.Ten ℝ} (hs : Sliced (EAlg.mat G))
    (hc : ∀ p, p ≠ 0 → ContinuousAt B p) :
    Integrable (fun p => B p • kernelTen G p) :=
  integrable_masked_smul hc
    (continuous_iff_continuousAt.mpr fun _ =>
      (cd_kernelTen contDiffAt_const contDiffAt_id hs le_rfl).continuousAt)
    (fun _ h => kernelTen_support h)

end

theorem densityKernel_time (G p) :
    densityKernel G p 0 0 = chi (rad p)^2 / mass * (-aff G p) := by
  rw [densityKernel, bare, smul_smul, Matrix.smul_apply, vecMulVec_apply, tang_time,
    one_mul, smul_eq_mul, mul_one]

theorem density_pos (hs : Sliced G) {B : V 3 → ℝ}
    (hc : ∀ p, p ≠ 0 → ContinuousAt B p) (hn : ∀ p, p ≠ 0 → 0 ≤ B p)
    (hp : rad p = 1) (hb : B p ≠ 0) :
    0 < density G B 0 0 := by
  let L : Mat 4 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ 0 0)
  change 0 < L (∫ p, B p • densityKernel G p)
  have hi := integrable_densityKernel hs hc
  have hcont := continuous_masked_smul hc (continuous_densityKernel hs)
    (fun _ h => band_subset (densityKernel_support h))
  rw [← L.integral_comp_comm hi]
  refine integral_pos_of_integrable_nonneg_nonzero (x := p) (L.continuous.comp hcont)
    (L.integrable_comp hi) (fun q => ?_) ?_
  · show 0 ≤ (B q • densityKernel G q) 0 0
    by_cases hq : q = 0
    · simp [hq]
    rw [Matrix.smul_apply, smul_eq_mul, densityKernel_time]
    exact mul_nonneg (hn q hq) (mul_nonneg (div_nonneg (sq_nonneg _) mass_pos.le)
      (neg_pos.mpr (aff_neg hs hq)).le)
  · show (B p • densityKernel G p) 0 0 ≠ 0
    rw [Matrix.smul_apply, smul_eq_mul, densityKernel_time, hp, chi_one, one_pow]
    exact mul_ne_zero hb (mul_pos (one_div_pos.mpr mass_pos)
      (neg_pos.mpr (aff_neg hs (rad_pos_iff.mp (by rw [hp]; norm_num))))).ne'

theorem tensor_ne (hs : Sliced G) {B : V 3 → ℝ}
    (hc : ∀ p, p ≠ 0 → ContinuousAt B p) (hn : ∀ p, p ≠ 0 → 0 ≤ B p)
    (hh : Homo (-4) B) (hp : p ≠ 0) (hb : B p ≠ 0) :
    tensor G B ≠ 0 := by
  have hd := density_pos hs hc hn (rad_dir hp)
    (fun he => hb (by rw [hh.dir hp, he, mul_zero]))
  intro he
  rw [density_eq hs, he] at hd
  simp [pull] at hd

/-! ## Linearity -/

theorem tensor_add (hs : Sliced G) {B C : V 3 → ℝ}
    (hb : ∀ p, p ≠ 0 → ContinuousAt B p) (hc : ∀ p, p ≠ 0 → ContinuousAt C p) :
    tensor G (B+C) = tensor G B + tensor G C := by
  simp only [tensor, Pi.add_apply, add_smul]
  exact integral_add (integrable_tensorKernel hs hb) (integrable_tensorKernel hs hc)

theorem tensor_smul (G B) (r : ℝ) : tensor G (r • B) = r • tensor G B := by
  simp only [tensor, Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul]

theorem tensor_zero (G) : tensor G 0 = 0 := by simp [tensor]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
