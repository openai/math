module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Warp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Boundary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Computing the static models

Proofs for `Align.End`, `Align.Blend`, and `Align.Warp`.

* First we treat the EF chart and the compact model there.
* For the blend, we make a switch by averaging. The blend Jacobian
  is triangular in two steps. The stationary form of the metric
  (`seed_bil`) is convenient for checking signs and symmetry.
* For the warp, we check the metric identification first on the
  reciprocal chart, where it works on both sides of infinity.
  We compare radii using the tortoise relation and time signs using
  monotonicity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith
open _root_.Filter _root_.Set _root_.Matrix
open scoped _root_.ContDiff Matrix.Norms.Elementwise Topology

sb_fix_matrix

namespace Model

variable {z p q : V 4}

/-! ### EF chart -/

lemma cd_time : ContDiff ℝ ∞ (fun z : V 4 => z 0) :=
  contDiff_apply ℝ ℝ _

lemma cd_rad (hz : 0 < rad (sp z)) : ContDiffAt ℝ ∞ (fun p : V 4 => rad (sp p)) z :=
  (contDiffAt_rad (rad_pos_iff.mp hz)).comp z contDiff_sp.contDiffAt

lemma cd_dir (hz : 0 < rad (sp z)) : ContDiffAt ℝ ∞ (fun p : V 4 => dir (sp p)) z :=
  (contDiffAt_dir (rad_pos_iff.mp hz)).comp z contDiff_sp.contDiffAt

lemma cd_v (hz : 0 < rad (sp z)) : ContDiffAt ℝ ∞ v z :=
  (cd_rad hz).sub contDiffAt_const

lemma cd_ef (hz : 0 < v z) : ContDiffAt ℝ ∞ ef z :=
  let hr := radius_of_v hz.le
  let hv := (cd_v hr).inv hz.ne'
  (cd_time.contDiffAt.add hv).tx (hv.smul (cd_dir hr))

lemma cd_efInv (hp : 0 < rad (sp p)) : ContDiffAt ℝ ∞ efInv p :=
  (cd_time.contDiffAt.sub (cd_rad hp)).tx
    ((contDiffAt_const.add ((cd_rad hp).inv hp.ne')).smul (cd_dir hp))

lemma nz : (∞ : ℕ∞ω) ≠ 0 := by simp

lemma det_ne_left {f g : V 4 → V 4}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g (f p))
    (he : g ∘ f =ᶠ[𝓝 p] id) : (jacmat f p).det ≠ 0 := by
  intro h
  have h1 := congrArg det he.jacmat_eq
  rw [jacmat_comp (hg.differentiableAt nz) (hf.differentiableAt nz), jacmat_id,
    det_mul, h, mul_zero, det_one] at h1
  exact zero_ne_one h1

lemma det_ef (hz : 0 < v z) : (jacmat ef z).det ≠ 0 :=
  det_ne_left (cd_ef hz) (cd_efInv (ef_radius_pos hz))
    (((continuous_v.continuousAt).eventually (lt_mem_nhds hz)).mono fun _ => efInv_ef)

lemma det_efInv (hp : 0 < rad (sp p)) : (jacmat efInv p).det ≠ 0 :=
  det_ne_left (cd_efInv hp) (cd_ef (v_efInv_pos hp))
    (((cd_rad hp).continuousAt.eventually (lt_mem_nhds hp)).mono fun _ => ef_efInv)

/-- To compute a directional derivative, we can substitute an arbitrary curve. -/
lemma withCurve (p a : V 4) {P : Prop}
    (h : ∀ c : ℝ → V 4, c 0 = p → HasDerivAt c a 0 → P) : P := by
  apply h (fun t => p + t • a) (by rw [zero_smul, add_zero])
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add p

section
variable {c : ℝ → V 4} {a : V 4}

lemma along {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 4 → F} (hf : ContDiffAt ℝ ∞ f (c 0)) (hc : HasDerivAt c a 0) :
    HasDerivAt (fun t => f (c t)) (fderiv ℝ f (c 0) a) 0 :=
  (hf.differentiableAt nz).hasFDerivAt.comp_hasDerivAt _ hc

lemma along_rad (hc : HasDerivAt c a 0) (hr : 0 < rad (sp (c 0))) :
    HasDerivAt (fun t => rad (sp (c t))) (dir (sp (c 0)) ⬝ᵥ sp a) 0 := by
  have hx := rad_pos_iff.mp hr
  rw [← fderiv_rad hx]
  exact (differentiableAt_rad hx).hasFDerivAt.comp_hasDerivAt _ hc.sp

lemma along_v (hc : HasDerivAt c a 0) (hr : 0 < rad (sp (c 0))) :
    HasDerivAt (fun t => v (c t)) (dir (sp (c 0)) ⬝ᵥ sp a) 0 :=
  (along_rad hc hr).sub_const _

lemma Dv (hz : 0 < rad (sp z)) (a : V 4) :
    fderiv ℝ v z a = dir (sp z) ⬝ᵥ sp a := by
  refine withCurve z a fun c he hc => ?_
  subst z
  exact (along (cd_v hz) hc).unique (along_v hc hz)

/-- Radial component of a vector. -/
def dr (p a : V 4) : ℝ := dir (sp p) ⬝ᵥ sp a

/-- Angular component (not rescaled). -/
def angular (p a : V 4) : V 3 := sp a - dr p a • dir (sp p)

/-- Angular bilinear form (not rescaled). -/
def ang (p a b : V 4) : ℝ := sp a ⬝ᵥ sp b - dr p a * dr p b

/-- Reassemble in the spatial Jacobian of a radial change of coordinates. -/
def push (p a : V 4) (R dR : ℝ) : V 3 :=
  dR • dir (sp p) + (R / rad (sp p)) • angular p a

lemma along_push {R : ℝ → ℝ} {dR : ℝ} (hc : HasDerivAt c a 0) (hr : 0 < rad (sp (c 0)))
    (hR : HasDerivAt R dR 0) :
    HasDerivAt (fun t => R t • dir (sp (c t))) (push (c 0) a (R 0) dR) 0 := by
  have hx := rad_pos_iff.mp hr
  rw [push, div_eq_mul_inv, mul_smul, add_comm]
  exact hR.smul (by
    unfold angular dr
    rw [← fderiv_dir hx]
    exact (differentiableAt_dir hx).hasFDerivAt.comp_hasDerivAt _ hc.sp)
end

lemma Def (hz : 0 < v z) (a : V 4) :
    jacmat ef z *ᵥ a =
      let dR := -(dr z a) / v z ^ 2
      tx (a 0 + dR) (push z a (v z)⁻¹ dR) := by
  refine withCurve z a fun c he hc => ?_
  subst z
  rw [jacmat_mulVec]
  have hr := radius_of_v hz.le
  have hR := (along_v hc hr).inv hz.ne'
  exact (along (cd_ef hz) hc).unique
    (((hasDerivAt_pi.mp hc 0).add hR).tx (along_push hc hr hR))

lemma dir_sq (hp : 0 < rad (sp p)) : dir (sp p) ⬝ᵥ dir (sp p) = 1 :=
  rad_eq_one.mp (rad_dir (rad_pos_iff.mp hp))

lemma dot_angular (hp : 0 < rad (sp p)) (a : V 4) :
    dir (sp p) ⬝ᵥ angular p a = 0 := by
  rw [angular, dotProduct_sub, dotProduct_smul, dir_sq hp, smul_eq_mul, mul_one, dr, sub_self]

lemma angular_pair (hp : 0 < rad (sp p)) (a b : V 4) :
    angular p a ⬝ᵥ angular p b = ang p a b := by
  rw [angular, sub_dotProduct, smul_dotProduct, dot_angular hp, smul_zero,
    sub_zero, angular, dotProduct_sub, dotProduct_smul, dotProduct_comm (sp a) (dir _),
    smul_eq_mul, mul_comm, ang, dr, dr]

lemma ang_nonneg (hp : 0 < rad (sp p)) (a : V 4) : 0 ≤ ang p a a := by
  rw [← angular_pair hp, ← rad_sq]
  exact sq_nonneg _

lemma sp_ne {a : V 4} (ht : a 0 = 0) (ha : a ≠ 0) : sp a ≠ 0 := by
  intro h
  apply ha
  rw [← tx_sp a, ht, h, tx_single_zero, Pi.single_zero]

lemma dot_push (hp : 0 < rad (sp p)) (a : V 4) (R u : ℝ) :
    dir (sp p) ⬝ᵥ push p a R u = u := by
  rw [push, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dot_angular hp, smul_zero, add_zero, dir_sq hp, smul_eq_mul, mul_one]

lemma push_pair (hp : 0 < rad (sp p)) (a b : V 4) (R u w : ℝ) :
    push p a R u ⬝ᵥ push p b R w = u * w + (R / rad (sp p)) ^ 2 * ang p a b := by
  rw [push, add_dotProduct, smul_dotProduct, smul_dotProduct, dot_push hp, push,
    dotProduct_add, dotProduct_smul, dotProduct_smul, angular_pair hp, dotProduct_comm,
    dot_angular hp, smul_zero, zero_add, sq, mul_assoc]
  rfl

/-! ### Static metric -/

lemma bil_dot (a b : V 4) : a ⬝ᵥ b = a 0 * b 0 + sp a ⬝ᵥ sp b :=
  Fin.sum_univ_succ _

lemma tx_dot (u : ℝ) (x : V 3) (a : V 4) :
    tx u x ⬝ᵥ a = u * a 0 + x ⬝ᵥ sp a := by
  rw [bil_dot, tx_zero, sp_tx]

lemma bil_schw (p a b : V 4) :
    bil (schw p) a b =
      -(a 0 * b 0) + sp a ⬝ᵥ sp b +
      (2 / rad (sp p)) * (a 0 - dr p a) * (b 0 - dr p b) := by
  rw [schw, add_bil, smul_bil, bil_eta, bil_vecMulVec, mul_assoc]
  simp only [tx_dot, one_mul, neg_dotProduct, ← sub_eq_add_neg, dr]

lemma cd_outer {a b : V 4 → V 4} (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) :
    ContDiffAt ℝ ∞ (fun z => vecMulVec (a z) (b z)) p :=
  contDiffAt_matrix.mpr fun i j => (contDiffAt_pi.mp ha i).mul (contDiffAt_pi.mp hb j)

lemma cd_schw (hp : 0 < rad (sp p)) : ContDiffAt ℝ ∞ schw p := by
  have hd := (contDiffAt_const (c := (1:ℝ))).tx (cd_dir hp).neg
  exact contDiffAt_const.add ((contDiffAt_const.div (cd_rad hp) hp.ne').smul (cd_outer hd hd))

lemma eta_tx (t : ℝ) (x : V 3) : eta 4 *ᵥ tx t x = tx (-t) x := by
  funext i
  rw [eta_mulVec_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [ite_eq_left rfl, tx_zero, tx_zero]
  · rw [ite_eq_right j.succ_ne_zero, tx_succ, tx_succ]

lemma inv_schw (hp : 0 < rad (sp p)) :
    (schw p)⁻¹ =
      let l := tx 1 (dir (sp p))
      eta 4 - (2 / rad (sp p)) • Matrix.vecMulVec l l := by
  let l := tx 1 (dir (sp p))
  let d := tx 1 (-dir (sp p))
  let k := 2 / rad (sp p)
  have hl : eta 4 *ᵥ l = -d := by
    rw [eta_tx 1 _, ← tx_neg, neg_neg]
  have hd : d ᵥ* eta 4 = -l := by
    rw [← mulVec_transpose, (isSymm_eta 4).eq, eta_tx 1 _, tx_neg]
  have ho : d ⬝ᵥ l = 0 := by
    unfold d l
    rw [tx_dot, tx_zero, one_mul, sp_tx, neg_dotProduct, dir_sq hp, add_neg_cancel]
  apply Matrix.inv_eq_right_inv
  change (eta 4 + k • vecMulVec d d) * (eta 4 - k • vecMulVec l l) = 1
  rw [add_mul, mul_sub, eta_mul_eta, mul_smul_comm, mul_vecMulVec, hl, neg_vecMulVec,
    smul_mul_assoc, mul_sub, vecMulVec_mul, hd, vecMulVec_neg,
    mul_smul_comm, vecMulVec_mul_vecMulVec, ho, zero_smul, vecMulVec_zero, smul_zero,
    sub_zero, sub_add_cancel]

lemma sp_sq {a : V 4} (ht : a 0 = 0) (ha : a ≠ 0) : 0 < sp a ⬝ᵥ sp a := by
  rw [← rad_sq]
  exact pow_pos (rad_pos_iff.mpr (sp_ne ht ha)) 2

lemma dr_tx (hp : 0 < rad (sp p)) (t u : ℝ) : dr p (tx t (u • dir (sp p))) = u := by
  rw [dr, sp_tx, dotProduct_smul, dir_sq hp, smul_eq_mul, mul_one]

lemma sliced_schw (hp : 0 < rad (sp p)) : Sliced (schw p) := by
  let k := 2 / rad (sp p)
  have hk : 0 < k := div_pos (by norm_num) hp
  refine sliced_of_pos (u := tx (k+1) (k • dir (sp p))) ?_ ?_ ?_
  · exact (isSymm_eta 4).add (IsSymm.smul (transpose_vecMulVec ..) _)
  · rw [bil_schw, tx_zero, sp_tx, smul_dotProduct, dotProduct_smul, dir_sq hp, dr_tx hp,
      add_sub_cancel_left, mul_one, mul_one, smul_eq_mul, smul_eq_mul, mul_one]
    change -_ + _ + k < 0
    rarith [hk]
  · intro a ht ha
    rw [bil_schw, ht, mul_zero, neg_zero, zero_add, mul_assoc]
    exact add_pos_of_pos_of_nonneg (sp_sq ht ha) (mul_nonneg hk.le (mul_self_nonneg _))

/-! ### Compact model -/

lemma cd_end (hz : 0 < rad (sp z)) : ContDiffAt ℝ ∞ schwEnd z := by
  let U : V 4 := tx 1 0
  have hu : ContDiffAt ℝ ∞ (fun _ => U) z := contDiffAt_const
  have hd := (contDiffAt_const (c := (0:ℝ))).tx (cd_dir hz)
  have hv := cd_v hz
  have hv2 := (hv.pow 2).mul (((contDiffAt_const (c := (2:ℝ))).mul hv).sub
    (contDiffAt_const (c := (1:ℝ))))
  exact (((hv2.smul (cd_outer hu hu)).add (cd_outer hu hd)).add (cd_outer hd hu)).add
    ((((cd_rad hz).pow 2).inv (pow_ne_zero 2 hz.ne')).smul
      ((contDiffAt_const.sub (cd_outer hu hu)).sub (cd_outer hd hd)))

lemma bil_end (z a b : V 4) :
    bil (schwEnd z) a b =
      (v z ^ 2 * (2 * v z - 1)) * (a 0 * b 0) +
        a 0 * dr z b + b 0 * dr z a + ang z a b / rad (sp z) ^ 2 := by
  simp only [schwEnd, add_bil, sub_bil, smul_bil, bil_one, bil_vecMulVec, tx_dot, one_mul,
    zero_mul, zero_add, zero_dotProduct, add_zero]
  rw [mul_comm (b 0), bil_dot a b, add_sub_cancel_left, div_eq_inv_mul]
  rfl

lemma ang_comm (p a b : V 4) : ang p a b = ang p b a := by
  rw [ang, ang, dotProduct_comm, mul_comm]

lemma lorentz_end (hz : 0 < rad (sp z)) : Lorentz (schwEnd z) := by
  let k := v z ^ 2 * (2 * v z - 1)
  refine SpacelikeKer.lorentz (p := tx ((k - 1)/2) (dir (sp z))) ?_ ?_ ?_
  · intro a he ha
    rw [bil_end]
    change 0 < k * _ + _ + _ + _
    rw [tx_dot] at he
    change _ + dr z a = 0 at he
    have hd : dr z a = -((k - 1) / 2 * a 0) := by rw [eq_neg_iff_add_eq_zero, add_comm, he]
    rw [hd]
    have e (l t : ℝ) : l * (t * t) + t * (-((l - 1) / 2 * t)) +
        t * (-((l - 1) / 2 * t)) = t ^ 2 := by rarith
    rw [e]
    have hp := pow_pos hz 2
    by_cases ht : a 0 = 0
    · rw [ang, hd, ht, mul_zero, neg_zero, mul_zero, sub_zero]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos (sp_sq ht ha) hp)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht)
      (div_nonneg (ang_nonneg hz a) hp.le)
  · exact isSymm_iff_bil.mpr fun a b => by
      rw [bil_end, bil_end, ang_comm, add_right_comm (_ * _) (_ * _), mul_comm (a 0) (b 0)]
  · refine ⟨tx 1 ((-(k+1)/2) • dir (sp z)), ?_⟩
    rw [bil_end, tx_zero, ang, dr_tx hz, sp_tx, smul_dotProduct, dotProduct_smul, dir_sq hz,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_one, sub_self, zero_div]
    change k + _ + _ + _ < 0
    rarith

lemma normalized_end (hz : v z = 0) : EndNormalized schwEnd z := by
  have hr : rad (sp z) = 1 := sub_eq_zero.mp hz
  constructor
  · intro a b
    simp only [bil_end, hz, sq, zero_mul, zero_add, ang, dr, dir_eq hr, hr, mul_one, div_one]
  · intro x y hx hy
    let c := fun t : ℝ => tx (z 0) ((1+t) • sp z)
    have hc : HasDerivAt c (tx 0 (sp z)) 0 := by
      apply (hasDerivAt_const ..).tx
      simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).const_add 1).smul_const (sp z))
    have hc0 : c 0 = z := by unfold c; rw [add_zero, one_smul, tx_sp]
    have he : (fun t => bil (schwEnd (c t)) (tx 0 x) (tx 0 y))
        =ᶠ[𝓝 0] (fun t => (x ⬝ᵥ y) / (1+t)^2) := by
      filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 from neg_neg_of_pos one_pos)] with t ht
      have hp : 0 < 1 + t := by rw [add_comm]; exact neg_lt_iff_pos_add.mp ht
      unfold c
      simp only [bil_end, ang, tx_zero, dr, sp_tx, dir_smul hp, dir_eq hr, hx, hy,
        mul_zero, zero_add, sub_zero, rad_smul, abs_of_pos hp, hr, mul_one]
    have hr' : 0 < rad (sp (c 0)) := by rw [hc0, hr]; exact one_pos
    have h := (along (cd_end hr') hc).bil
      (hasDerivAt_const 0 (tx 0 x)) (hasDerivAt_const 0 (tx 0 y))
    simp only [bil_zero_left, bil_zero_right, add_zero, hc0] at h
    apply h.unique
    have d := (hasDerivAt_const (0:ℝ) (x ⬝ᵥ y)).div
      (((hasDerivAt_id' (0:ℝ)).const_add 1).pow 2) (by simp)
    simpa [mul_comm] using d.congr_of_eventuallyEq he

lemma bil_schw_push (hp : 0 < rad (sp p)) (hθ : dir (sp q) = dir (sp p))
    (a b : V 4) (R u w r s : ℝ) :
    bil (schw q) (tx (u + r) (push p a R r)) (tx (w + s) (push p b R s)) =
      (2 / rad (sp q) - 1) * (u * w) - u * s - w * r +
        (R / rad (sp p)) ^ 2 * ang p a b := by
  simp only [bil_schw, dr, tx_zero, sp_tx, push_pair hp, hθ, dot_push hp, add_sub_cancel_right]
  generalize (R / rad (sp p)) ^ 2 * ang p a b = A
  generalize 2 / rad (sp q) = k
  rarith

lemma scri_eq (hz : 0 < v z) : scriPull schw z = schwEnd z := by
  apply bil_ext
  intro a b
  rw [scriPull, smul_bil, Coord.pullback, bil_pull, Def hz, Def hz, bil_end,
    bil_schw_push (radius_of_v hz.le) (ef_dir hz), ef_radius hz, div_inv_eq_mul]
  have hr := radius_of_v hz.le
  field_simp
  rarith

lemma delay_arg {μ r : ℝ} (hr : 2 * μ < r) : r / 2 - μ ≠ 0 := by rarith [hr]

lemma cd_delay {x : ℝ × ℝ} (hx : 2 * x.1 < x.2) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => massDelay y.1 y.2) x :=
  (contDiffAt_const.mul contDiffAt_fst).mul
    (((contDiffAt_snd.div_const _).sub contDiffAt_fst).log (delay_arg hx))

lemma Ddelay {μ r : ℝ} (hr : 2 * μ < r) :
    HasDerivAt (massDelay μ) (2 * μ / (r - 2 * μ)) r := by
  have e : r / 2 - μ = (r - 2 * μ) / 2 := by rarith
  have h := ((((hasDerivAt_id' r).div_const 2).sub_const μ).log (delay_arg hr)).const_mul (2 * μ)
  rw [e, div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0), ← mul_div_assoc, mul_one] at h
  exact h

public theorem makeEndAPI : EndAPI where
  smooth_v := cd_v
  fderiv_v := Dv
  smooth_ef := cd_ef
  smooth_efInv := cd_efInv
  jacmat_ef hz a := by
    rw [Def hz]
    dsimp only [push, angular, dr]
    rw [div_eq_mul_inv (v _)⁻¹, mul_inv]
  det_ef_ne_zero := det_ef
  det_efInv_ne_zero := det_efInv
  smooth_massDelay := cd_delay
  hasDerivAt_massDelay := Ddelay
  smooth_schw := cd_schw
  bil_schw := bil_schw
  inv_schw := inv_schw
  sliced_schw := sliced_schw
  smooth_schwEnd := cd_end
  bil_schwEnd := bil_end
  lorentz_schwEnd := lorentz_end
  normalized_schwEnd := normalized_end
  scriPull_schw := scri_eq

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Align.Model.makeEndAPI

/-! ### A switch with controlled derivative

Average a smooth transition over an interval of length 1/5; the derivative
then costs at most 5. -/

open intervalIntegral

lemma switch_spec : Switch switchFn := by
  apply Classical.epsilon_spec
  let f (x : ℝ) := Real.smoothTransition (10 * x - 1)
  let I (x : ℝ) := ∫ t in (0:ℝ)..x, f t
  let F (x : ℝ) := 5 * (I x - I (x - 1/5))
  have hf : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h := hf.continuous
  have hd (x) : HasDerivAt I (f x) x :=
    integral_hasDerivAt_right (h.intervalIntegrable ..)
      (h.stronglyMeasurableAtFilter ..) h.continuousAt
  have hi : ContDiff ℝ ∞ I :=
    (contDiff_succ_iff_deriv (n := ∞)).mpr
      ⟨fun x => (hd x).differentiableAt, by simp,
        (show deriv I = f from funext fun x => (hd x).deriv).symm ▸ hf⟩
  have eval (x c : ℝ) (he : ∀ t, x-1/5 ≤ t → t ≤ x → f t = c) : F x = c := by
    have e : EqOn f (fun _ => c) (uIcc (x-1/5) x) := by
      rw [uIcc_of_le (by rarith)]
      exact fun _ ht => he _ ht.1 ht.2
    unfold F I
    rw [← integral_add_adjacent_intervals (h.intervalIntegrable 0 (x-1/5))
      (h.intervalIntegrable _ x), add_sub_cancel_left, integral_congr e, integral_const,
      smul_eq_mul]
    rarith
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (hi.sub (hi.comp (contDiff_id.sub contDiff_const)))
  · intro x
    have d : HasDerivAt F (5 * (f x - f (x-1/5) * 1)) x :=
      ((hd x).sub ((hd _).comp x ((hasDerivAt_id' x).sub_const _))).const_mul _
    rw [d.deriv, mul_one]
    have hle : f (x-1/5) ≤ f x := Real.smoothTransition.monotone (by rarith)
    have hlo : 0 ≤ f (x-1/5) := Real.smoothTransition.nonneg _
    have hhi : f x ≤ 1 := Real.smoothTransition.le_one _
    constructor <;> rarith [hle, hlo, hhi]
  · exact fun x hx => eval _ _ fun _ _ htx =>
      Real.smoothTransition.zero_of_nonpos (by rarith [hx, htx])
  · exact fun x hx => eval _ _ fun _ hxt _ =>
      Real.smoothTransition.one_of_one_le (by rarith [hx, hxt])

variable {x t r : ℝ}

lemma switch_mem (x : ℝ) : switchFn x ∈ Icc 0 1 := by
  have h := monotone_of_deriv_nonneg (switch_spec.smooth.differentiable nz)
    (fun y => (switch_spec.deriv_mem y).1)
  have h1 := h (min_le_left x (1/10))
  have h2 := h (le_max_left x (4/10))
  rw [switch_spec.low _ (min_le_right ..)] at h1
  rw [switch_spec.high _ (le_max_right ..)] at h2
  exact ⟨h1, h2⟩

lemma cd_A : ContDiff ℝ ∞ blendA :=
  (contDiff_const.sub switch_spec.smooth).sub (switch_spec.smooth.comp contDiff_id.neg)

lemma cd_B : ContDiff ℝ ∞ blendB :=
  switch_spec.smooth.sub (switch_spec.smooth.comp contDiff_id.neg)

lemma low (hx : |x| ≤ 1/10) : blendA x = 1 ∧ blendB x = 0 := by
  rw [blendA, blendB, switch_spec.low _ ((le_abs_self _).trans hx),
    switch_spec.low _ ((neg_le_abs _).trans hx), sub_zero, sub_zero, sub_zero]
  exact ⟨rfl, rfl⟩

lemma A_abs (x : ℝ) : blendA x = 1 - switchFn |x| := by
  have h : blendA x = blendA |x| := by
    rcases abs_choice x with h|h
    · rw [h]
    · rw [h, blendA_neg]
  rw [h, blendA, switch_spec.low (-|x|) (by rarith [abs_nonneg x]), sub_zero]

lemma A_mem (x : ℝ) : blendA x ∈ Icc 0 1 := by
  rw [A_abs]
  exact ⟨sub_nonneg.mpr (switch_mem _).2, sub_le_self _ (switch_mem _).1⟩

lemma A_high (hx : 4/10 ≤ |x|) : blendA x = 0 := by
  rw [A_abs, switch_spec.high _ hx, sub_self]

lemma B_mem (x : ℝ) : blendB x ∈ Icc (-1) 1 :=
  ⟨by simpa only [blendB, zero_sub] using sub_le_sub (switch_mem x).1 (switch_mem (-x)).2,
    (sub_le_self _ (switch_mem _).1).trans (switch_mem _).2⟩

lemma B_high (hx : 4/10 ≤ x) : blendB x = 1 := by
  rw [blendB, switch_spec.high _ hx, switch_spec.low _ (by rarith [hx]), sub_zero]

/-- Also control the derivative multiplied by the (unbounded) ratio. -/
lemma switch_x (x : ℝ) : |x * deriv switchFn x| ≤ 10 := by
  have key {c : ℝ} (h : switchFn =ᶠ[𝓝 x] fun _ => c) :
      |x * deriv switchFn x| ≤ 10 := by
    rw [h.deriv_eq, deriv_const, mul_zero, abs_zero]
    norm_num
  rcases lt_or_ge x (1/10) with hx|hx
  · exact key ((gt_mem_nhds hx).mono fun _ hy => switch_spec.low _ hy.le)
  rcases lt_or_ge (4/10) x with hy|hy
  · exact key ((lt_mem_nhds hy).mono fun _ hz => switch_spec.high _ hz.le)
  rw [abs_mul, abs_of_nonneg (switch_spec.deriv_mem x).1]
  have ha : |x| ≤ 1 := abs_le.mpr ⟨by rarith [hx, hy], by rarith [hx, hy]⟩
  exact (mul_le_of_le_one_left (switch_spec.deriv_mem x).1 ha).trans
    (switch_spec.deriv_mem x).2

lemma A_deriv (x : ℝ) :
    |deriv blendA x| ≤ 20 ∧ |x * deriv blendA x| ≤ 20 := by
  have h (y : ℝ) := (switch_spec.smooth.differentiable nz y).hasDerivAt
  have d : HasDerivAt blendA
      (-deriv switchFn x - deriv switchFn (-x) * -1) x :=
    ((h x).const_sub 1).sub ((h _).comp _ (hasDerivAt_id' x).neg)
  rw [d.deriv]
  constructor
  · obtain ⟨hl, hu⟩ := switch_spec.deriv_mem x
    obtain ⟨hl', hu'⟩ := switch_spec.deriv_mem (-x)
    rw [abs_le]
    constructor <;> rarith [hl, hu, hl', hu']
  · rw [abs_le]
    constructor <;> rarith [abs_le.mp (switch_x x), abs_le.mp (switch_x (-x))]

lemma B_deriv (x : ℝ) :
    0 ≤ deriv blendB x ∧ |x * deriv blendB x| ≤ 20 := by
  have h (y : ℝ) := (switch_spec.smooth.differentiable nz y).hasDerivAt
  have d : HasDerivAt blendB
      (deriv switchFn x - deriv switchFn (-x) * -1) x :=
    (h x).sub ((h _).comp _ (hasDerivAt_id' x).neg)
  rw [d.deriv]
  constructor
  · rarith [(switch_spec.deriv_mem x).1, (switch_spec.deriv_mem (-x)).1]
  · rw [abs_le]
    constructor <;> rarith [abs_le.mp (switch_x x), abs_le.mp (switch_x (-x))]

/-! ### Scalar radial coordinate and stationary clock

The change is triangular in two steps: increase radius at fixed time;
then adjust the time at fixed areal radius.
-/

def corr (r : ℝ) := 1 + 1 / (4*r)
def corr' (r : ℝ) := -1 / (4*r^2)
def freq (r : ℝ) := 1 - 2 / r

def area (t r : ℝ) := r + blendA (t/r) * corr r
def areaT (t r : ℝ) := deriv blendA (t/r) * (corr r / r)
def areaR (t r : ℝ) :=
  1 + (blendA (t/r) * corr' r
    - ((t/r) * deriv blendA (t/r)) * (corr r / r))

def tau (t r : ℝ) := t + blendB (t/r) * massDelay 1 r
def tauT (t r : ℝ) := 1 + deriv blendB (t/r) * (massDelay 1 r / r)
def tauR (t r : ℝ) :=
  blendB (t/r) * (2/(r-2))
    - ((t/r) * deriv blendB (t/r)) * (massDelay 1 r / r)

section
variable {T R : ℝ → ℝ} {u w : ℝ}

lemma corr_deriv (hr : 0 < r) : HasDerivAt corr (corr' r) r := by
  unfold corr corr'
  apply HasDerivAt.const_add
  have alg : -1 / (4 * r ^ 2) = (0 * (4 * r) - 1 * (4 * 1)) / (4 * r) ^ 2 := by
    field_simp
    rw [mul_zero, zero_sub]
  rw [alg]
  exact (hasDerivAt_const r (1:ℝ)).div ((hasDerivAt_id' r).const_mul 4)
    (mul_ne_zero (by norm_num) hr.ne')

lemma correction_deriv (ht : HasDerivAt T u x) (hr : HasDerivAt R w x) (hr0 : 0 < R x)
    {f g : ℝ → ℝ} {df dg : ℝ}
    (hf : HasDerivAt f df (T x / R x)) (hg : HasDerivAt g dg (R x)) :
    HasDerivAt (fun t => f (T t / R t) * g (R t))
      (df * (g (R x) / R x) * u +
        (f (T x / R x) * dg - ((T x / R x) * df) * (g (R x) / R x)) * w) x := by
  have alg (a b : ℝ) :
      df * (b / R x) * u + (a * dg - ((T x / R x) * df) * (b / R x)) * w =
      (df * ((u * R x - T x * w) / R x ^ 2)) * b + a * (dg * w) := by
    field_simp
    rarith
  rw [alg]
  exact (hf.comp x (ht.div hr hr0.ne')).mul (hg.comp x hr)

lemma area_deriv (ht : HasDerivAt T u x) (hr : HasDerivAt R w x) (hr0 : 0 < R x) :
    HasDerivAt (fun t => area (T t) (R t))
      (areaT (T x) (R x) * u + areaR (T x) (R x) * w) x := by
  rw [areaR, add_mul, one_mul, add_left_comm]
  exact hr.add (correction_deriv ht hr hr0
    (cd_A.differentiable nz _).hasDerivAt (corr_deriv hr0))

lemma tau_deriv (ht : HasDerivAt T u x) (hr : HasDerivAt R w x) (hr2 : 2 < R x) :
    HasDerivAt (fun t => tau (T t) (R t))
      (tauT (T x) (R x) * u + tauR (T x) (R x) * w) x := by
  have hd := Ddelay (show 2 * 1 < R x by rwa [mul_one])
  rw [mul_one] at hd
  rw [tauT, add_mul, one_mul, add_assoc]
  exact ht.add (correction_deriv ht hr (by rarith [hr2])
    (cd_B.differentiable nz _).hasDerivAt hd)
end

lemma one_of_large (hr : 9000 < r) : 1 ≤ r := by rarith [hr]
lemma pos_of_large (hr : 9000 < r) : 0 < r := one_pos.trans_le (one_of_large hr)
lemma two_of_large (hr : 9000 < r) : 2 < r := by rarith [hr]

lemma corr_mem (hr : 1 ≤ r) : corr r ∈ Icc 0 2 := by
  have h : 0 < 4*r := by rarith [hr]
  have hu : 1 / (4*r) ≤ 1 := (div_le_one h).mpr (by rarith [hr])
  unfold corr
  exact ⟨(add_pos one_pos (one_div_pos.mpr h)).le, by rarith [hu]⟩

lemma area_mem (t : ℝ) (hr : 1 ≤ r) : area t r ∈ Icc r (r + 2) :=
  ⟨le_add_of_nonneg_right (mul_nonneg (A_mem _).1 (corr_mem hr).1),
    add_le_add le_rfl
      ((mul_le_of_le_one_left (corr_mem hr).1 (A_mem _).2).trans (corr_mem hr).2)⟩

lemma abs_prod {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a*b| ≤ c*d := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma area_bounds (t : ℝ) (hr : 9000 < r) :
    |areaT t r| ≤ 1/10 ∧ 0 < areaR t r := by
  have h := corr_mem (one_of_large hr)
  have h0 := pos_of_large hr
  have hc : |corr r / r| ≤ 1/1000 := by
    rw [abs_of_nonneg (div_nonneg h.1 h0.le), div_le_iff₀ h0]
    rarith [h.2, hr]
  refine ⟨(abs_prod (A_deriv _).1 hc).trans (by norm_num), ?_⟩
  have hd : |corr' r| ≤ 1/4 := by
    rw [corr', abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (one_of_large hr)))
  have hb : |blendA (t/r)| ≤ 1 := (abs_of_nonneg (A_mem _).1).trans_le (A_mem _).2
  rw [areaR]
  rarith [abs_le.mp (abs_prod hb hd), abs_le.mp (abs_prod (A_deriv (t/r)).2 hc)]

lemma delay_mem (hr : 9000 < r) : massDelay 1 r ∈ Icc 0 (r / 300) := by
  have hx : 1 ≤ r/2 - 1 := by rarith [hr]
  rw [massDelay, mul_one]
  refine ⟨mul_nonneg (by norm_num) (Real.log_nonneg hx), ?_⟩
  have hp := one_pos.trans_le hx
  have h := Real.log_le_sub_one_of_pos (div_pos hp (show (0:ℝ) < 2^10 from by positivity))
  rw [Real.log_div hp.ne' (by positivity), Real.log_pow] at h
  push_cast at h
  rarith [hr, h, Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

lemma tau_diff (t : ℝ) (hr : 9000 < r) : |tau t r - t| ≤ massDelay 1 r := by
  rw [tau, add_sub_cancel_left, abs_mul, abs_of_nonneg (delay_mem hr).1]
  exact mul_le_of_le_one_left (delay_mem hr).1 (abs_le.mpr (B_mem _))

lemma tauT_lower (t : ℝ) (hr : 9000 < r) : 1 ≤ tauT t r :=
  le_add_of_nonneg_right
    (mul_nonneg (B_deriv _).1 (div_nonneg (delay_mem hr).1 (pos_of_large hr).le))

lemma tauT_pos (t : ℝ) (hr : 9000 < r) : 0 < tauT t r :=
  one_pos.trans_le (tauT_lower t hr)

lemma tauR_bound (t : ℝ) (hr : 9000 < r) : |tauR t r| ≤ 1/10 := by
  have hp := pos_of_large hr
  have hx : |2/(r-2)| ≤ 1/100 := by
    have h : 0 < r - 2 := by rarith [hr]
    rw [abs_of_pos (by positivity), div_le_iff₀ h]
    rarith [hr]
  have hd : |massDelay 1 r / r| ≤ 1/300 := by
    rw [abs_of_nonneg (div_nonneg (delay_mem hr).1 hp.le), div_le_iff₀ hp]
    rarith [(delay_mem hr).2]
  rw [tauR]
  exact (abs_sub ..).trans ((add_le_add (abs_prod (abs_le.mpr (B_mem _)) hx)
    (abs_prod (B_deriv _).2 hd)).trans (by norm_num))

lemma freq_mem (hr : 9000 < r) : freq r ∈ Icc (1/2) 1 := by
  have hp := pos_of_large hr
  have h : 2/r ≤ 1/2 := (div_le_iff₀ hp).mpr (by rarith [hr])
  unfold freq
  exact ⟨by rarith [h], sub_le_self _ (by positivity)⟩

lemma freq_pos (hr : 9000 < r) : 0 < freq r :=
  lt_of_lt_of_le (by norm_num) (freq_mem hr).1

lemma freq_inv (hr : 9000 < r) : (freq r)⁻¹ = 1 + 2 / (r-2) := by
  have hp := pos_of_large hr
  have h2 := sub_pos.mpr (two_of_large hr)
  rw [freq, one_sub_div hp.ne', inv_div]
  field_simp
  rarith

lemma area_hasDeriv (t : ℝ) (hr : 9000 < r) : HasDerivAt (area t) (areaR t r) r := by
  simpa only [mul_zero, zero_add, mul_one] using
    (area_deriv (hasDerivAt_const r t) (hasDerivAt_id' r) (pos_of_large hr))

lemma area_mono (t : ℝ) : StrictMonoOn (area t) (Ioi 9000) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ hx => (area_hasDeriv t hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have h := interior_subset hx
  rw [(area_hasDeriv t h).deriv]
  exact (area_bounds _ h).2

lemma area_surj (t : ℝ) (hx : 10000 < x) : ∃ r, 9000 < r ∧ area t r = x := by
  have hl : 9000 < x - 2 := by rarith [hx]
  have hc : ContinuousOn (area t) (Icc (x-2) x) := fun _ hr =>
    (area_hasDeriv t (hl.trans_le hr.1)).continuousAt.continuousWithinAt
  have hmem : x ∈ Icc (area t (x-2)) (area t x) :=
    ⟨(area_mem t (one_of_large hl)).2.trans_eq (sub_add_cancel ..),
      (area_mem t (show 1 ≤ x by rarith [hx])).1⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by rarith) hc hmem
  exact ⟨r, hl.trans_le hr.1, he⟩

lemma tau_hasDeriv (t : ℝ) (hr : 9000 < r) :
    HasDerivAt (fun u => tau u r) (tauT t r) t := by
  simpa only [mul_one, mul_zero, add_zero] using
    (tau_deriv (hasDerivAt_id' t) (hasDerivAt_const t r) (two_of_large hr))

lemma tau_mono (hr : 9000 < r) : StrictMono (fun t => tau t r) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(tau_hasDeriv t hr).deriv]
  exact tauT_pos t hr

lemma tau_surj (hr : 9000 < r) (x : ℝ) : ∃ t, tau t r = x := by
  let d := massDelay 1 r
  have hl := (abs_le.mp (tau_diff (x-d) hr)).2
  have hu := (abs_le.mp (tau_diff (x+d) hr)).1
  have hmem : x ∈ Icc (tau (x-d) r) (tau (x+d) r) :=
    ⟨by rarith [hl], by rarith [hu]⟩
  have h : x-d ≤ x+d := by rarith [(delay_mem hr).1]
  obtain ⟨t, -, he⟩ := intermediate_value_Icc h
    (fun t _ => (tau_hasDeriv t hr).continuousAt.continuousWithinAt) hmem
  exact ⟨t, he⟩

/-! ### Coordinates -/

def clock (p : V 4) := tau (p 0) (blendRadius p)

lemma radius_eq (p : V 4) : blendRadius p = area (p 0) (rad (sp p)) := rfl

lemma radius_mem (hp : 1 ≤ rad (sp p)) :
    blendRadius p ∈ Icc (rad (sp p)) (rad (sp p) + 2) :=
  area_mem _ hp

lemma radius_large (hp : 9000 < rad (sp p)) : 9000 < blendRadius p :=
  hp.trans_le (radius_mem (one_of_large hp)).1

lemma radius_pos (hp : 1 ≤ rad (sp p)) : 0 < blendRadius p :=
  one_pos.trans_le (hp.trans (radius_mem hp).1)

lemma clock_neg (p : V 4) : clock (Canvas.timeFlip p) = -clock p := by
  rw [clock, blendRadius_timeFlip, Canvas.timeFlip_coord, clock, tau, neg_div,
    blendB_neg, neg_mul, tau, neg_add]

lemma cd_radius (hp : 0 < rad (sp p)) : ContDiffAt ℝ ∞ blendRadius p :=
  let hr := cd_rad hp
  hr.add ((cd_A.contDiffAt.comp _ (cd_time.contDiffAt.div hr hp.ne')).mul
    (contDiffAt_const.add (contDiffAt_const.div (contDiffAt_const.mul hr)
      (mul_ne_zero (by norm_num) hp.ne'))))

lemma cd_delay_radius (hp : 9000 < rad (sp p)) :
    ContDiffAt ℝ ∞ (fun p => massDelay 1 (blendRadius p)) p :=
  let h : 2 * (1:ℝ) < blendRadius p := by
    rw [mul_one]
    exact two_of_large (radius_large hp)
  (cd_delay (x := (1, blendRadius p)) h).comp p (f := fun p => (1, blendRadius p))
    (contDiffAt_const.prodMk (cd_radius (pos_of_large hp)))

lemma cd_clock (hp : 9000 < rad (sp p)) : ContDiffAt ℝ ∞ clock p :=
  cd_time.contDiffAt.add
    ((cd_B.contDiffAt.comp p
      (cd_time.contDiffAt.div (cd_radius (pos_of_large hp))
        (pos_of_large (radius_large hp)).ne')).mul (cd_delay_radius hp))

lemma smooth_blend {w : ℝ × V 4} (hm : w.1 ≤ 2) (hp : 9000 < rad (sp w.2)) :
    ContDiffAt ℝ ∞ (Function.uncurry efBlend) w := by
  have ht := cd_time.contDiffAt.comp w contDiffAt_snd
  have hr := (cd_radius (pos_of_large hp)).comp w contDiffAt_snd
  have h := radius_large hp
  have hb := cd_B.contDiffAt.comp w (ht.div hr (pos_of_large h).ne')
  have hd := (cd_delay (x := (w.1, blendRadius w.2)) (by dsimp; rarith [hm, h])).comp w
    (contDiffAt_fst.prodMk hr)
  exact (ht.add ((hb.sub contDiffAt_const).mul hd)).tx
    (hr.smul ((cd_dir (pos_of_large hp)).comp w contDiffAt_snd))

lemma cd_blend (hp : 9000 < rad (sp p)) : ContDiffAt ℝ ∞ (efBlend 1) p :=
  (smooth_blend (w := (1,p)) (show (1:ℝ) ≤ 2 by norm_num) hp).comp p
    (f := fun p => (1,p)) (contDiffAt_const.prodMk contDiffAt_id)

lemma blend_eq (p : V 4) :
    efBlend 1 p = tx (clock p - massDelay 1 (blendRadius p)) (blendRadius p • dir (sp p)) := by
  simp only [efBlend, clock, tau, sub_mul, one_mul, add_sub_assoc]

lemma blend_time (p : V 4) :
    efBlend 1 p 0 = clock p - massDelay 1 (blendRadius p) := by rw [blend_eq, tx_zero]

lemma blend_rad (μ : ℝ) (hp : 1 ≤ rad (sp p)) :
    rad (sp (efBlend μ p)) = blendRadius p := by
  rw [sp_efBlend, rad_smul, abs_of_pos (radius_pos hp),
    rad_dir (rad_pos_iff.mp (one_pos.trans_le hp)), mul_one]

lemma blend_dir (μ : ℝ) (hp : 1 ≤ rad (sp p)) :
    dir (sp (efBlend μ p)) = dir (sp p) := by
  rw [sp_efBlend, dir_smul (radius_pos hp), dir_dir]

lemma radius_high (hp : 4/10 ≤ |p 0 / rad (sp p)|) : blendRadius p = rad (sp p) := by
  rw [radius_eq, area, A_high hp, zero_mul, add_zero]

lemma past (μ : ℝ) (hp : 1 ≤ rad (sp p)) (ht : rad (sp p) * (4/10) ≤ p 0) :
    efBlend μ p = p := by
  have h : 4/10 ≤ p 0 / rad (sp p) := by
    rw [le_div_iff₀ (one_pos.trans_le hp), mul_comm]; exact ht
  simp only [efBlend, radius_high (h.trans (le_abs_self _)), B_high h, sub_self, zero_mul,
    add_zero, rad_smul_dir, tx_sp]

lemma future (μ : ℝ) (hp : 1 ≤ rad (sp p)) (ht : p 0 ≤ -(rad (sp p) * (4/10))) :
    efBlend μ p = tx (p 0 - 2 * massDelay μ (rad (sp p))) (sp p) := by
  have h : 4/10 ≤ -(p 0 / rad (sp p)) := by
    rw [← neg_div, le_div_iff₀ (one_pos.trans_le hp), mul_comm]
    rarith [ht]
  have hb := B_high h
  rw [blendB_neg, neg_eq_iff_eq_neg] at hb
  simp only [efBlend, radius_high (h.trans (neg_le_abs _)), hb,
    show (-1:ℝ) - 1 = -2 by norm_num, neg_mul, ← sub_eq_add_neg, rad_smul_dir]

lemma blend_inj_radial (hp : 9000 < rad (sp p)) (hq : 9000 < rad (sp q))
    (ht : efBlend 1 p 0 = efBlend 1 q 0)
    (hr : rad (sp (efBlend 1 p)) = rad (sp (efBlend 1 q))) :
    p 0 = q 0 ∧ rad (sp p) = rad (sp q) := by
  rw [blend_rad 1 (one_of_large hp), blend_rad 1 (one_of_large hq)] at hr
  rw [blend_time, blend_time, clock, clock, hr, sub_left_inj] at ht
  have he := (tau_mono (radius_large hq)).injective ht
  rw [radius_eq, radius_eq, he] at hr
  exact ⟨he, (area_mono _).injOn hp hq hr⟩

lemma point_eq (ht : p 0 = q 0) (hr : rad (sp p) = rad (sp q)) (hd : dir (sp p) = dir (sp q)) :
    p = q := by
  rw [← tx_sp p, ← rad_smul_dir (sp p), ht, hr, hd, rad_smul_dir, tx_sp]

lemma inv_blend (hp : 9000 < rad (sp p)) : blendInv (efBlend 1 p) = p := by
  let q := blendInv (efBlend 1 p)
  have h : 9000 < rad (sp q) ∧ efBlend 1 q = efBlend 1 p :=
    Classical.epsilon_spec (show ∃ q, 9000 < rad (sp q) ∧ efBlend 1 q = efBlend 1 p
      from ⟨p, hp, rfl⟩)
  obtain ⟨ht, hr⟩ := blend_inj_radial h.1 hp (by rw [h.2]) (by rw [h.2])
  apply point_eq ht hr
  rw [← blend_dir 1 (one_of_large h.1), h.2, blend_dir 1 (one_of_large hp)]

lemma blend_inv (hq : 10000 < rad (sp q)) :
    9000 < rad (sp (blendInv q)) ∧ efBlend 1 (blendInv q) = q := by
  have h : 9000 < rad (sp q) := by rarith [hq]
  obtain ⟨t, ht⟩ := tau_surj h (q 0 + massDelay 1 (rad (sp q)))
  obtain ⟨r, hr, he⟩ := area_surj t hq
  let p := tx t (r • dir (sp q))
  have hp : rad (sp p) = r := by
    rw [sp_tx, rad_smul, abs_of_pos (pos_of_large hr),
      rad_dir (rad_pos_iff.mp (pos_of_large h)), mul_one]
  have harea : blendRadius p = rad (sp q) := by rw [radius_eq, hp, show p 0 = t from rfl, he]
  have heq : efBlend 1 p = q := by
    rw [blend_eq, clock, harea, show p 0 = t from rfl, ht, add_sub_cancel_right,
      sp_tx, dir_smul (pos_of_large hr), dir_dir, rad_smul_dir, tx_sp]
  have hp' := hp.symm ▸ hr
  rw [← heq, inv_blend hp']
  exact ⟨hp', rfl⟩

/-! ### Blend metric in stationary form -/

def dR (p a : V 4) : ℝ := fderiv ℝ blendRadius p a
def dT (p a : V 4) : ℝ := fderiv ℝ clock p a

lemma dR_eq (hp : 9000 < rad (sp p)) (a : V 4) :
    dR p a = areaT (p 0) (rad (sp p)) * a 0 + areaR (p 0) (rad (sp p)) * dr p a := by
  refine withCurve p a fun c e hc => ?_
  subst p
  have h := pos_of_large hp
  exact (along (cd_radius h) hc).unique
    (area_deriv (hasDerivAt_pi.mp hc 0) (along_rad hc h) h)

lemma dT_eq (hp : 9000 < rad (sp p)) (a : V 4) :
    dT p a = tauT (p 0) (blendRadius p) * a 0 + tauR (p 0) (blendRadius p) * dR p a := by
  refine withCurve p a fun c e hc => ?_
  subst p
  exact (along (cd_clock hp) hc).unique
    (tau_deriv (hasDerivAt_pi.mp hc 0) (along (cd_radius (pos_of_large hp)) hc)
      (two_of_large (radius_large hp)))

lemma blend_jac (hp : 9000 < rad (sp p)) (a : V 4) :
    jacmat (efBlend 1) p *ᵥ a =
      tx (dT p a - (freq (blendRadius p))⁻¹ * dR p a + dR p a)
        (push p a (blendRadius p) (dR p a)) := by
  refine withCurve p a fun c e hc => ?_
  subst p
  rw [jacmat_mulVec]
  apply (along (cd_blend hp) hc).unique
  have h := pos_of_large hp
  have hr := radius_large hp
  have hd := Ddelay (μ := 1) (r := blendRadius (c 0)) (by rw [mul_one]; exact two_of_large hr)
  rw [mul_one] at hd
  have hR := along (cd_radius h) hc
  simp only [blend_eq]
  rw [freq_inv hr, add_mul, one_mul, add_comm (dR ..) (_ * _), ← sub_sub, sub_add_cancel]
  exact ((along (cd_clock hp) hc).sub (hd.comp (0:ℝ) hR)).tx (along_push hc h hR)

lemma static_alg {k : ℝ} (hk : k ≠ 0) (u w r s : ℝ) :
    -k * ((u - k⁻¹ * r) * (w - k⁻¹ * s)) -
        (u - k⁻¹ * r) * s - (w - k⁻¹ * s) * r =
      -k * (u*w) + k⁻¹ * (r*s) := by
  field_simp
  rarith

lemma seed_bil (hp : 9000 < rad (sp p)) (a b : V 4) :
    bil (seedStatic p) a b =
      - freq (blendRadius p) * (dT p a * dT p b) +
        (freq (blendRadius p))⁻¹ * (dR p a * dR p b) +
        (blendRadius p / rad (sp p)) ^ 2 * ang p a b := by
  have h := one_of_large hp
  have e (r : ℝ) : 2/r-1 = -freq r := (neg_sub ..).symm
  rw [seedStatic, Coord.pullback, bil_pull, blend_jac hp, blend_jac hp,
    bil_schw_push (pos_of_large hp) (blend_dir _ h), blend_rad _ h, e,
    static_alg (freq_pos (radius_large hp)).ne']

lemma cd_seed (hp : 9000 < rad (sp p)) : ContDiffAt ℝ ∞ seedStatic p := by
  have hb := cd_blend hp
  have hr : 0 < rad (sp (efBlend 1 p)) := by
    rw [blend_rad 1 (one_of_large hp)]
    exact pos_of_large (radius_large hp)
  exact ((cd_schw hr).comp p hb).pull (hb.jacmat le_rfl)

lemma time_neg (hp : 9000 < rad (sp p)) :
    bil (seedStatic p) (tx 1 0) (tx 1 0) < 0 := by
  let a : V 4 := tx 1 0
  have ha : dr p a = 0 := by rw [dr, sp_tx, dotProduct_zero]
  have hr0 : |dR p a| ≤ 1/10 := by
    rw [dR_eq hp, ha, mul_zero, add_zero, show a 0 = 1 from rfl, mul_one]
    exact (area_bounds _ hp).1
  have hr := radius_large hp
  have ht : 1/2 ≤ dT p a := by
    rw [dT_eq hp, show a 0 = 1 from rfl, mul_one]
    rarith [abs_le.mp (abs_prod (tauR_bound (p 0) hr) hr0), tauT_lower (p 0) hr]
  have hlo := mul_le_mul (freq_mem hr).1
    (mul_self_le_mul_self (by norm_num) ht) (mul_self_nonneg _) (freq_pos hr).le
  have h2 : (freq (blendRadius p))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (freq_pos hr) (by norm_num), ← one_div]
    exact (freq_mem hr).1
  have hup := mul_le_mul h2 (abs_le.mp (abs_prod hr0 hr0)).2 (mul_self_nonneg _) (by norm_num)
  change bil (seedStatic p) a a < 0
  rw [seed_bil hp, ang, ha, sp_tx, dotProduct_zero, mul_zero, sub_zero, mul_zero, add_zero]
  rarith [hlo, hup]

lemma sliced_seed (hp : 9000 < rad (sp p)) : Sliced (seedStatic p) := by
  refine sliced_of_pos ?_ (time_neg hp) ?_
  · exact isSymm_iff_bil.mpr fun a b => by
      rw [seed_bil hp, seed_bil hp, ang_comm, mul_comm (dT ..) (dT ..), mul_comm (dR ..) (dR ..)]
  intro a ht ha
  have hr := radius_large hp
  rw [seed_bil hp, dT_eq hp, ht, mul_zero, zero_add,
    mul_mul_mul_comm _ (dR ..), ← mul_assoc (-_), ← add_mul]
  have h : 0 < -freq (blendRadius p) *
      (tauR (p 0) (blendRadius p) * tauR (p 0) (blendRadius p)) +
      (freq (blendRadius p))⁻¹ := by
    have hb := tauR_bound (p 0) hr
    have h1 : 1 ≤ (freq (blendRadius p))⁻¹ := by
      rw [le_inv_comm₀ one_pos (freq_pos hr), inv_one]
      exact (freq_mem hr).2
    rarith [h1, mul_le_mul (freq_mem hr).2 (abs_le.mp (abs_prod hb hb)).2
      (mul_self_nonneg _) zero_le_one]
  by_cases hz : dr p a = 0
  · rw [ang, hz, mul_zero, sub_zero]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h.le (mul_self_nonneg _))
      (mul_pos (pow_pos (div_pos (pos_of_large hr) (pos_of_large hp)) _) (sp_sq ht ha))
  have hd : dR p a ≠ 0 := by
    rw [dR_eq hp, ht, mul_zero, zero_add]
    exact mul_ne_zero (area_bounds _ hp).2.ne' hz
  exact add_pos_of_pos_of_nonneg (mul_pos h (mul_self_pos.mpr hd))
    (mul_nonneg (sq_nonneg _) (ang_nonneg (pos_of_large hp) a))

lemma det_blend (hp : 9000 < rad (sp p)) : (jacmat (efBlend 1) p).det ≠ 0 := by
  have h := (sliced_seed hp).det_ne
  rw [seedStatic, Coord.pullback, pull_det_ne_iff] at h
  exact h.2

lemma cd_of_left {f g : V 4 → V 4} (hf : ContDiffAt ℝ ∞ f p)
    (hd : (jacmat f p).det ≠ 0) (hg : ∀ᶠ x in 𝓝 p, g (f x) = x) :
    ContDiffAt ℝ ∞ g (f p) := by
  have hb : Function.Bijective (fderiv ℝ f p) := by
    rw [← show (jacmat f p).mulVec = ⇑(fderiv ℝ f p) from funext (jacmat_mulVec f p)]
    exact ⟨mulVec_injective_iff_det_ne.mpr hd, mulVec_surjective_iff_det_ne.mpr hd⟩
  let e : V 4 ≃L[ℝ] V 4 :=
    (LinearEquiv.ofBijective (fderiv ℝ f p).toLinearMap hb).toContinuousLinearEquiv
  have he : HasFDerivAt f (e : V 4 →L[ℝ] V 4) p := (hf.differentiableAt nz).hasFDerivAt
  exact (hf.to_localInverse he nz).congr_of_eventuallyEq
    ((hf.hasStrictFDerivAt' he nz).localInverse_unique hg)

lemma cd_blendInv (hq : 10000 < rad (sp q)) : ContDiffAt ℝ ∞ blendInv q := by
  obtain ⟨hp, he⟩ := blend_inv hq
  rw [← he]
  exact cd_of_left (cd_blend hp) (det_blend hp)
    (((cd_rad (pos_of_large hp)).continuousAt.eventually (lt_mem_nhds hp)).mono
      fun _ => inv_blend)

open Canvas

lemma flip_d (hp : 9000 < rad (sp p)) (a : V 4) :
    dR (timeFlip p) (timeFlip a) = dR p a ∧ dT (timeFlip p) (timeFlip a) = -dT p a := by
  have hn : 9000 < rad (sp (timeFlip p)) := by rwa [sp_timeFlip]
  refine withCurve p a fun c e hc => ?_
  subst p
  have hd : HasDerivAt (fun t => timeFlip (c t)) (timeFlip a) 0 :=
    (matCL 4 4 (eta 4)).hasFDerivAt.comp_hasDerivAt _ hc
  constructor
  · apply (along (cd_radius (pos_of_large hn)) hd).unique
    simp only [blendRadius_timeFlip]
    exact along (cd_radius (pos_of_large hp)) hc
  · apply (along (cd_clock hn) hd).unique
    simp only [clock_neg]
    exact (along (cd_clock hp) hc).neg

lemma rev_seed (hp : 9000 < rad (sp p)) : rev seedStatic p = seedStatic p := by
  have hn : 9000 < rad (sp (timeFlip p)) := by rwa [sp_timeFlip]
  apply bil_ext
  intro a b
  rw [rev, bil_pull, seed_bil hn, seed_bil hp, ← timeFlip, ← timeFlip]
  simp only [(flip_d hp a).1, (flip_d hp b).1, (flip_d hp a).2, (flip_d hp b).2,
    neg_mul_neg, blendRadius_timeFlip, ang, dr, sp_timeFlip]

lemma past_seed (hp : 9000 < rad (sp p)) (ht : rad (sp p) / 2 ≤ p 0) :
    seedStatic p = schw p := by
  have hr := (cd_rad (pos_of_large hp)).continuousAt
  have he : efBlend 1 =ᶠ[𝓝 p] id := by
    have h := (hr.mul_const (4/10)).eventually_lt (cd_time.continuous.continuousAt)
      (by rarith [hp, ht])
    filter_upwards [hr.eventually (lt_mem_nhds hp), h] with x hx ht
    exact past 1 (one_of_large hx) ht.le
  rw [seedStatic, Coord.pullback, he.jacmat_eq, he.eq_of_nhds, jacmat_id, pull_one, id_eq]

public theorem makeBlendAPI : BlendAPI where
  switch := switch_spec
  smooth_blendA := cd_A
  smooth_blendB := cd_B
  blendA_mem := A_mem
  blendB_mem := B_mem
  blendA_low h := (low h).1
  blendB_low h := (low h).2
  blendA_high := A_high
  blendB_high := B_high
  blendRadius_mem := radius_mem
  smooth_efBlend := smooth_blend
  efBlend_radius μ _ h := blend_rad μ h
  efBlend_past μ _ h := past μ h
  efBlend_future μ _ h := future μ h
  det_efBlend := det_blend
  blendInv_efBlend := inv_blend
  smooth_blendInv := cd_blendInv
  blendInv_large h := (blend_inv h).1
  efBlend_blendInv h := (blend_inv h).2
  smooth_seedStatic := cd_seed
  sliced_seedStatic := sliced_seed
  seedStatic_neg h := by
    rw [← bil_single (seedStatic _) 0 0, ← tx_single_zero]
    exact time_neg h
  rev_seedStatic := rev_seed
  seedStatic_past := past_seed

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Align.Model.makeBlendAPI

end Model

/-! ## Warp -/

open Static

namespace Warping
open Static.Raw (areal star)
open Model

variable {p q : V 4} {x : V 3}

/-! ### Isotropic metric near time zero -/

variable {ρ t : ℝ}

lemma areal_add (hρ : 0 < ρ) : areal 1 ρ = ρ + corr ρ := by
  rw [areal, corr]
  field_simp
  rarith

lemma low_ratio (hρ : 0 < ρ) (ht : |t| < ρ / 10) : |t / ρ| ≤ 1 / 10 := by
  rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
  rarith [ht]

lemma area_low (hρ : 0 < ρ) (ht : |t| < ρ / 10) : area t ρ = areal 1 ρ := by
  rw [area, (low (low_ratio hρ ht)).1, one_mul, areal_add hρ]

lemma area_zero (hρ : 0 < ρ) : area 0 ρ = areal 1 ρ :=
  area_low hρ (by rw [abs_zero]; rarith [hρ])

lemma clock_low (hp : 9000 < rad (sp p)) (ht : |p 0| < rad (sp p) / 10) :
    clock p = p 0 := by
  have hr := pos_of_large (radius_large hp)
  have ht' : |p 0| < blendRadius p / 10 := by rarith [ht, (radius_mem (one_of_large hp)).1]
  rw [clock, tau, (low (low_ratio hr ht')).2, zero_mul, add_zero]

lemma low_d (hp : 9000 < rad (sp p)) (ht : |p 0| < rad (sp p) / 10) (a : V 4) :
    dT p a = a 0 ∧ dR p a = (1 - (Raw.A 1 (rad (sp p)))^2) * dr p a := by
  have hr := pos_of_large hp
  have hc := (cd_rad hr).continuousAt
  have he := (hc.eventually (lt_mem_nhds hp)).and
    ((cd_time.continuous.continuousAt.abs).eventually_lt (hc.div_const 10) ht)
  refine withCurve p a fun c e d => ?_
  subst p
  have he' := d.continuousAt.eventually he
  constructor
  · exact (along (cd_clock hp) d).unique ((hasDerivAt_pi.mp d 0).congr_of_eventuallyEq
      (he'.mono fun _ h => clock_low h.1 h.2))
  · apply (along (cd_radius hr) d).unique
    have D := (Raw.d_areal 1 hr.ne').comp (0:ℝ) (along_rad d hr)
    exact D.congr_of_eventuallyEq (he'.mono fun _ h => area_low (pos_of_large h.1) h.2)

lemma bil_diag (t s : ℝ) (a b : V 4) :
    bil (diagonal (tx t (fun _ => s))) a b =
      t * (a 0 * b 0) + s * (sp a ⬝ᵥ sp b) := by
  rw [bil, bil_dot, mulVec_diagonal, tx_zero]
  have h : sp (diagonal (tx t (fun _ => s)) *ᵥ b) = s • sp b := by
    funext i
    rw [sp_apply, mulVec_diagonal, tx_succ]
    rfl
  rw [h, dotProduct_smul, smul_eq_mul, mul_left_comm (a 0)]

lemma iso_alg (u : ℝ) (hp : 0 < 1 + u) (hm : 0 < 1 - u) :
    (((1 - u) / (1 + u))^2)⁻¹ * (1 - u^2)^2 = (1 + u)^4 := by
  rw [show 1 - u^2 = (1-u)*(1+u) by rarith]
  field_simp

lemma seed_iso (hp : 9000 < rad (sp p)) (ht : |p 0| < rad (sp p) / 10) :
    seedStatic p = iso 1 p := by
  have hr := pos_of_large hp
  have hi : Raw.GoodIso 1 (rad (sp p)) := by
    rw [Raw.GoodIso, abs_one, abs_of_pos hr]
    rarith [hp]
  apply bil_ext
  intro a b
  rw [seed_bil hp, (low_d hp ht a).1, (low_d hp ht b).1,
    (low_d hp ht a).2, (low_d hp ht b).2, radius_eq, area_low hr ht,
    show freq = Raw.H 1 from by ext; rw [freq, Raw.H, mul_one],
    hi.H_areal, Raw.areal_eq, iso, bil_diag]
  rw [add_assoc, mul_mul_mul_comm _ (dr p a), ← sq (1 - _^2),
    ← mul_assoc (_⁻¹), iso_alg _ hi.plus hi.minus,
    mul_div_cancel_left₀ _ hr.ne', ← pow_mul]
  rw [show 2*2 = (4:ℕ) from rfl, ← mul_add, ang, add_sub_cancel]
  rfl

/-! ### Warp to the reciprocal chart -/

def vhat (p : V 4) := Far.y p / L 1 p

lemma outer_large (hx : Outer 1 x) : 20000 < rad x := by rarith [hx.2]

lemma small (hp : Zone 1 p) : |vhat p| ≤ 1/1000 := by
  rw [vhat, y_ratio hp.sp_ne, abs_div, abs_div, abs_of_pos hp.L_pos,
    abs_of_pos hp.outer.rad_pos, div_le_iff₀ hp.L_pos, div_le_iff₀ hp.outer.rad_pos]
  have h : |p 0| ≤ 3 := abs_le.mpr ⟨by rarith [hp.2.1], by rarith [hp.2.2]⟩
  have ha := outer_large hp.outer
  have hb := hp.L_bounds.1
  rarith [h, ha, hb, ha * hb]

lemma one_pos' (hp : Zone 1 p) : 0 < 1 + vhat p := by rarith [abs_le.mp (small hp)]

lemma end_rad (hp : Zone 1 p) : rad (sp (warpEnd p)) = 1 + vhat p := by
  rw [warpEnd_space, rad_smul, rad_dir hp.sp_ne, mul_one]
  exact abs_of_pos (one_pos' hp)

lemma end_dir (hp : Zone 1 p) : dir (sp (warpEnd p)) = dir (sp p) := by
  rw [warpEnd_space, dir_smul, dir_dir]
  exact one_pos' hp

lemma end_v (hp : Zone 1 p) : v (warpEnd p) = vhat p := by
  rw [v, end_rad hp, add_sub_cancel_left]

lemma end_pos (hp : Zone 1 p) : 0 < v (warpEnd p) ↔ 0 < p 0 := by
  rw [end_v hp, vhat, div_pos_iff_of_pos_right hp.L_pos, Far.y_pos]

lemma cd_hat (hp : Zone 1 p) : ContDiffAt ℝ ∞ vhat p :=
  (Far.contDiffAt_y hp.sp_ne).div hp.L_smooth.cd hp.L_pos.ne'

lemma cd_U (hp : Zone 1 p) : ContDiffAt ℝ ∞ (ret 1 ∘ sp) p :=
  hp.outer.ret_smooth.cd.comp p contDiff_sp.contDiffAt

lemma cd_end (hp : Zone 1 p) : ContDiffAt ℝ ∞ warpEnd p :=
  (cd_U hp).tx ((contDiffAt_const.add (cd_hat hp)).smul (cd_dir hp.outer.rad_pos))

def du (p a : V 4) : ℝ := fderiv ℝ (ret 1 ∘ sp) p a

def dv (p a : V 4) : ℝ := fderiv ℝ vhat p a

lemma du_eq (hp : Zone 1 p) (a : V 4) :
    du p a = Raw.alpha (z 1 (sp p)) * rad (sp p) * (Far.dt p ⬝ᵥ a) :=
  (hp.outer.da_U a).eq

lemma dv_eq (hp : Zone 1 p) (a : V 4) :
    dv p a =
      (1 - 2 * vhat p) *
        ((vhat p)^2 / 2 * du p a +
         (Far.dy p ⬝ᵥ a) / ((1 - 2 * Far.y p) * (L 1 p)^2)) := by
  have h := hp.d_y_div_L a
  rw [mul_one, Far.fderiv_y] at h
  exact h

lemma dv_pos (hp : Zone 1 p) : 0 < pd 0 vhat p := by
  change 0 < dv p (Pi.single 0 1)
  have hu := hp.H_unit
  rw [mul_one] at hu
  rw [dv_eq hp, du_eq hp, dotProduct_single_one, dotProduct_single_one,
    Far.dt_zero hp.sp_ne, mul_zero, mul_zero, zero_add, Far.dy_zero hp.sp_ne]
  exact mul_pos (by rarith [abs_le.mp (small hp)])
    (div_pos (Real.exp_pos _) (mul_pos hu (pow_pos hp.L_pos 2)))

lemma jac_end (hp : Zone 1 p) (a : V 4) :
    jacmat warpEnd p *ᵥ a =
      tx (du p a) (push p a (1 + vhat p) (dv p a)) := by
  refine withCurve p a fun c e d => ?_
  subst p
  rw [jacmat_mulVec]
  exact (along (cd_end hp) d).unique
    ((along (cd_U hp) d).tx (along_push d hp.outer.rad_pos
      ((along (cd_hat hp) d).const_add 1)))

lemma d_ang (hp : Zone 1 p) (a : V 4) :
    fderiv ℝ Raw.ang p a = (rad (sp p))⁻¹ • angular p a := by
  refine withCurve p a fun c e d => ?_
  subst p
  have h : ContDiffAt ℝ ∞ Raw.ang (c 0) := cd_dir hp.outer.rad_pos
  apply (along h d).unique
  rw [angular, dr, ← fderiv_dir hp.sp_ne]
  exact (differentiableAt_dir hp.sp_ne).hasFDerivAt.comp_hasDerivAt _ d.sp

lemma ang_end (hp : Zone 1 p) (a b : V 4) :
    ang (warpEnd p) (jacmat warpEnd p *ᵥ a) (jacmat warpEnd p *ᵥ b) /
        rad (sp (warpEnd p))^2 =
      fderiv ℝ Raw.ang p a ⬝ᵥ fderiv ℝ Raw.ang p b := by
  have hr := hp.outer.rad_pos
  simp only [ang, jac_end hp, end_rad hp, dr, sp_tx, end_dir hp, dot_push hr,
    push_pair hr, add_sub_cancel_left]
  rw [d_ang hp, d_ang hp, smul_dotProduct, dotProduct_smul, angular_pair hr,
    smul_eq_mul, smul_eq_mul]
  have hv := one_pos' hp
  field_simp
  rfl

lemma dr_end (hp : Zone 1 p) (a : V 4) :
    dr (warpEnd p) (jacmat warpEnd p *ᵥ a) = dv p a := by
  rw [dr, end_dir hp, jac_end hp, sp_tx, dot_push hp.outer.rad_pos]

lemma cross (hp : Zone 1 p) (a b : V 4) :
    (L 1 p)^2 * (du p a *
      ((vhat p)^2 / 2 * (2 * vhat p - 1) * du p b + dv p b)) =
      lap 1 p * rad (sp p) * (Far.dt p ⬝ᵥ a) * (Far.dy p ⬝ᵥ b) := by
  have alg (x u y : ℝ) :
      x^2/2 * (2*x-1) * u + (1 - 2*x) * (x^2/2 * u + y) = (1 - 2*x) * y := by rarith
  rw [dv_eq hp, alg, du_eq hp, hp.lap_eq, mul_one, mul_div_assoc]
  change _ = (_ * ((1 - 2 * vhat p) / _) * _ * _ * _)
  rw [div_mul_eq_div_div]
  have h := hp.L_pos
  field_simp

lemma metric_end [Static.API] (hp : Zone 1 p) :
    h 1 p = L 1 p ^ 2 • Coord.pullback warpEnd schwEnd p := by
  apply bil_ext
  intro a b
  rw [hp.zoneFacts.bil_h, smul_bil, Coord.pullback, bil_pull, bil_end,
    ang_end hp, dr_end hp, dr_end hp, end_v hp, jac_end hp, jac_end hp, tx_zero, tx_zero]
  rarith [cross hp a b, cross hp b a]

lemma facts_end [Static.API] (hp : Zone 1 p) : WarpEndFacts p where
  smooth := cd_end hp
  det := by
    have hd := hp.zoneFacts.metric.isUnit_det.ne_zero
    rw [metric_end hp, det_smul, Coord.pullback] at hd
    exact (pull_det_ne_iff.mp (right_ne_zero_of_mul hd)).2
  defining := end_v hp
  direction := end_dir hp
  small := by rw [end_v hp, show (0.001:ℝ)=1/1000 by norm_num]; exact small hp
  sign := end_pos hp
  derivative_pos := by
    have e : v ∘ warpEnd =ᶠ[𝓝 p] vhat := hp.eventually.mono fun _ => end_v
    rw [pd, e.fderiv_eq]
    exact dv_pos hp
  metric := metric_end hp

lemma hat_mono (hx : Outer 1 x) :
    StrictMonoOn (fun t => vhat (tx t x)) (Ioo (-1/4) (9/4)) := by
  have hz {t : ℝ} (ht : t ∈ Ioo (-1/4) (9/4)) : Zone 1 (tx t x) :=
    ⟨by rwa [sp_tx], ht⟩
  have d := fun {t} ht => hasDerivAt_tx_left ((cd_hat (hz (t := t) ht)).differentiableAt nz)
  refine strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun _ ht => (d ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [(d (interior_subset ht)).deriv]
  exact dv_pos (hz (interior_subset ht))

lemma injective_end (hp : Zone 1 p) (hq : Zone 1 q) (e : warpEnd p = warpEnd q) : p = q := by
  have he : ret 1 (sp p) = ret 1 (sp q) := by rw [← warpEnd_time, ← warpEnd_time, e]
  rw [ret, ret, neg_inj] at he
  have ha := (Raw.star_mono zero_le_one).injOn hp.outer.areal_bound hq.outer.areal_bound he
  have hr : rad (sp p) = rad (sp q) := by
    rw [← hp.outer.iso_good.iso_areal, ha, hq.outer.iso_good.iso_areal]
  have hs : sp p = sp q := by
    rw [← rad_smul_dir (sp p), hr, ← end_dir hp, e, end_dir hq, rad_smul_dir]
  have ht : p 0 = q 0 :=
    (hat_mono hp.outer).injOn hp.2 hq.2 (by
      rw [tx_sp p, hs, tx_sp q, ← end_v hp, e, end_v hq])
  rw [← tx_sp p, ht, hs, tx_sp]

/-! ### Return to physical points -/

lemma star_delay (hρ : 2 < ρ) : star 1 ρ = ρ + massDelay 1 ρ := by
  rw [Raw.star, massDelay, mul_one, Raw.entropy,
    show ρ / 2 - 1 = (ρ - 2)/2 by rarith,
    Real.log_div (sub_pos.mpr hρ).ne' (by norm_num)]
  rarith

lemma ret_mem (hx : Outer 1 x) :
    -ret 1 x ∈ Icc (rad x) (2 * rad x) := by
  have h := outer_large hx
  have hm := area_mem 0 (show 1 ≤ rad x by rarith [h])
  rw [area_zero hx.rad_pos] at hm
  have ha : 9000 < areal 1 (rad x) := by rarith [h, hm.1]
  have hd := delay_mem ha
  rw [ret, neg_neg, star_delay (two_of_large ha)]
  constructor <;> rarith [hm.1, hm.2, hd.1, hd.2, h]

def Inside (p : V 4) : Prop := Zone 1 p ∧ 0 < p 0

namespace Inside
variable (hp : Inside p)
include hp

lemma zone : Zone 1 p := hp.1
lemma outer : Outer 1 (sp p) := hp.1.outer
lemma near : ∀ᶠ q in 𝓝 p, Inside q :=
  hp.zone.eventually.and (cd_time.continuous.continuousAt.eventually (lt_mem_nhds hp.2))

lemma vpos : 0 < v (warpEnd p) := (end_pos hp.zone).mpr hp.2
lemma ypos : 0 < Far.y p := Far.y_pos.mpr hp.2

lemma r_near : (4/5) * rad (sp p) < r 1 p := by
  let u := (4/5) * rad (sp p)
  have hρ := outer_large hp.outer
  have hy : (4/9) * rad (sp p) < 1 / Far.y p := by
    rw [lt_div_iff₀ hp.ypos, mul_assoc, hp.zone.mul_y]
    rarith [hp.zone.2.2]
  have hstar : 1 / Far.y p ≤ Raw.star 1 (1 / Far.y p) := by
    rw [star_delay (by rarith [hρ, hy]), massDelay, mul_one]
    exact le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Real.log_nonneg (by rarith [hρ, hy])))
  have hu : 9000 < u := by unfold u; rarith [hρ]
  have hb : Bulk 1 p := ⟨hp.zone, hp.2.ne'⟩
  have hr : r 1 p ∈ Ioi (2 * 1) := hp.zone.r_lower hp.2
  have hu' : u ∈ Ioi (2 * 1) := mem_Ioi.mpr (by rarith [hu])
  apply ((Raw.star_mono zero_le_one).lt_iff_lt hu' hr).mp
  rw [star_delay (two_of_large hu), hb.star_r]
  have hd := (delay_mem hu).2
  unfold u at hd ⊢
  rarith [hρ, hy, hstar, hd, (ret_mem hp.outer).1]

lemma r_large : 16000 < r 1 p := by rarith [hp.r_near, outer_large hp.outer]
lemma r9 : 9000 < r 1 p := by rarith [hp.r_large]

lemma rinv : (v (warpEnd p))⁻¹ = r 1 p := by rw [end_v hp.zone, vhat, inv_div, r]

lemma meridian : rad (sp (ef (warpEnd p))) = r 1 p := by rw [ef_radius hp.vpos, hp.rinv]

lemma meridian_time : ef (warpEnd p) 0 = ret 1 (sp p) + r 1 p := by
  rw [ef_time, warpEnd_time, hp.rinv]

lemma reach : 10000 < rad (sp (ef (warpEnd p))) := by
  rw [hp.meridian]
  rarith [hp.r_large]

lemma map9 : 9000 < rad (sp (warpMap p)) := (blend_inv hp.reach).1

lemma blend : efBlend 1 (warpMap p) = ef (warpEnd p) := (blend_inv hp.reach).2

lemma area_eq : blendRadius (warpMap p) = r 1 p := by
  rw [← blend_rad 1 (one_of_large hp.map9), hp.blend, hp.meridian]

lemma time_eq : tau (warpMap p 0) (r 1 p) = ret 1 (sp p) + star 1 (r 1 p) := by
  have h := hp.meridian_time
  rw [← hp.blend, blend_time, clock, hp.area_eq] at h
  rw [star_delay (two_of_large hp.r9), ← add_assoc, ← h, sub_add_cancel]

lemma direction : dir (sp (warpMap p)) = dir (sp p) := by
  rw [← blend_dir 1 (one_of_large hp.map9), hp.blend, ef_dir hp.vpos, end_dir hp.zone]

lemma slim : r 1 p ≤ rad (sp (warpMap p)) + 2 := by
  rw [← hp.area_eq]
  exact (radius_mem (one_of_large hp.map9)).2

lemma large : 15000 < rad (sp (warpMap p)) := by rarith [hp.r_large, hp.slim]

lemma time_bound : |warpMap p 0| ≤ 10 * rad (sp (warpMap p)) := by
  have hd := tau_diff (warpMap p 0) hp.r9
  rw [hp.time_eq, star_delay (two_of_large hp.r9), abs_le] at hd
  rw [abs_le]
  have h := ret_mem hp.outer
  constructor <;> rarith [h.1, h.2, hd, (delay_mem hp.r9).2, hp.slim, hp.r_near, hp.large]

lemma cone (ht : p 0 ≤ 1/10) : warpMap p = ef (warpEnd p) := by
  have hr : 5 * rad (sp p) < r 1 p := by
    rw [r, lt_div_iff₀ hp.ypos, mul_assoc, hp.zone.mul_y]
    rarith [hp.zone.L_bounds.1, ht]
  have ht' : rad (sp (ef (warpEnd p))) * (4/10) ≤ ef (warpEnd p) 0 := by
    rw [hp.meridian, hp.meridian_time]
    rarith [hr, hp.r_large, (ret_mem hp.outer).2]
  have h : 9000 < rad (sp (ef (warpEnd p))) := by rarith [hp.reach]
  have he := inv_blend h
  rw [past 1 (one_of_large h) ht'] at he
  exact he

omit hp in
lemma tau_zero (ρ : ℝ) : tau 0 ρ = 0 := by
  rw [tau, zero_div, blendB, neg_zero, sub_self, zero_mul, add_zero]

omit hp in
lemma on_bottom (hx : Outer 1 x) : Inside (bottom 1 x) :=
  ⟨hx.bottom_bulk.1, hx.F_pos⟩

lemma ahead (ht : p 0 ≤ F 1 (sp p)) :
    0 ≤ warpMap p 0 ∧ rad (sp p) ≤ rad (sp (warpMap p)) := by
  have hb := on_bottom hp.outer
  have he : areal 1 (rad (sp p)) ≤ r 1 p := by
    rw [← hp.outer.r_bottom, ← hb.rinv, ← hp.rinv]
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le hp.vpos
    rw [end_v hp.zone, end_v hb.zone]
    simpa only [tx_sp, bottom, tx_zero] using
      (hat_mono hp.outer).monotoneOn hp.zone.2 hb.zone.2 ht
  constructor
  · apply (tau_mono hp.r9).le_iff_le.mp
    rw [hp.time_eq, tau_zero, ret, add_comm, ← sub_eq_add_neg]
    exact sub_nonneg.mpr ((Raw.star_mono zero_le_one).monotoneOn
      hp.outer.areal_bound (hp.zone.r_lower hp.2) he)
  · have h9 : 9000 < rad (sp p) := by rarith [outer_large hp.outer]
    apply ((area_mono (warpMap p 0)).le_iff_le (mem_Ioi.mpr h9) (mem_Ioi.mpr hp.map9)).mp
    rw [← radius_eq, hp.area_eq]
    refine le_trans ?_ he
    rw [area, areal_add hp.outer.rad_pos]
    exact add_le_add le_rfl
      (mul_le_of_le_one_left (corr_mem (one_of_large h9)).1 (A_mem _).2)

omit hp in
lemma map_bottom (hx : Outer 1 x) : warpMap (bottom 1 x) = tx 0 x := by
  have hb := on_bottom hx
  have ht : warpMap (bottom 1 x) 0 = 0 := by
    apply (tau_mono hb.r9).injective
    dsimp only
    rw [hb.time_eq, tau_zero, hx.r_bottom, sp_bottom, ret, neg_add_cancel]
  apply point_eq ht
  · rw [sp_tx]
    have h9 : 9000 < rad x := by rarith [outer_large hx]
    apply (area_mono (warpMap (bottom 1 x) 0)).injOn hb.map9 h9
    rw [← radius_eq, hb.area_eq, hx.r_bottom, ht, area_zero hx.rad_pos]
  · rw [hb.direction, sp_bottom, sp_tx]

lemma cd_map : ContDiffAt ℝ ∞ warpMap p :=
  (cd_blendInv hp.reach).comp p ((cd_ef hp.vpos).comp p (cd_end hp.zone))

lemma injective_map (hq : Inside q) (e : warpMap p = warpMap q) : p = q := by
  apply injective_end hp.zone hq.zone
  rw [← efInv_ef hp.vpos, ← hp.blend, e, hq.blend, efInv_ef hq.vpos]

lemma radial_map (he : p 0 = q 0) (hr : rad (sp p) = rad (sp q)) :
    warpMap p 0 = warpMap q 0 ∧ rad (sp (warpMap p)) = rad (sp (warpMap q)) := by
  have hq : Inside q := by
    rw [Inside, Zone, Outer, ← hr, ← he]
    exact hp
  have h : r 1 p = r 1 q := by
    simp only [r, L, z, y_ratio hp.zone.sp_ne, y_ratio hq.zone.sp_ne, he, hr]
  apply blend_inj_radial hp.map9 hq.map9
  · rw [hp.blend, hq.blend, hp.meridian_time, hq.meridian_time, h, ret, ret, hr]
  · rw [hp.blend, hq.blend, hp.meridian, hq.meridian, h]

/-- Clock sign. Along the outgoing ray,
`tauT * dt = (star' - tauR) * dr`. -/
lemma derivative_neg : jacmat warpMap p 0 0 < 0 := by
  refine withCurve p (Pi.single 0 1) fun c e d => ?_
  subst p
  rw [jacmat_apply]
  have hb : Bulk 1 (c 0) := ⟨hp.zone, hp.2.ne'⟩
  have hd := hasDerivAt_pi.mp (along hp.cd_map d) 0
  have hv : 0 < vhat (c 0) := (end_v hp.zone).symm ▸ hp.vpos
  let dr' := -(pd 0 vhat (c 0)) / vhat (c 0)^2
  have dn : dr' < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (dv_pos hp.zone)) (pow_pos hv _)
  have hr : HasDerivAt (fun t => r 1 (c t)) dr' 0 :=
    ((along (cd_hat hp.zone) d).inv hv.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun _ => (inv_div ..).symm)
  have hu : HasDerivAt (fun t => ret 1 (sp (c t))) 0 0 := by
    have h : du (c 0) (Pi.single 0 1) = 0 := by
      rw [du_eq hp.zone, dotProduct_single_one, Far.dt_zero hp.zone.sp_ne, mul_zero]
    nth_rw 1 [← h]
    exact along (cd_U hp.zone) d
  have hleft := tau_deriv hd hr (two_of_large hp.r9)
  have hright := hu.add (hb.r_good.d_star.comp (0:ℝ) hr)
  have he := hleft.unique (hright.congr_of_eventuallyEq
    ((d.continuousAt.eventually hp.near).mono fun _ ht => time_eq ht))
  rw [zero_add, ← eq_sub_iff_add_eq, ← sub_mul, Raw.H, mul_one] at he
  let T := warpMap (c 0) 0
  have h1 : 1 ≤ (freq (r 1 (c 0)))⁻¹ := by
    rw [le_inv_comm₀ one_pos (freq_pos hp.r9), inv_one]
    exact (freq_mem hp.r9).2
  have h2 : 0 < (freq (r 1 (c 0)))⁻¹ - tauR T (r 1 (c 0)) := by
    rarith [h1, abs_le.mp (tauR_bound T hp.r9)]
  by_contra! h
  exact (he.trans_lt (mul_neg_of_pos_of_neg h2 dn)).not_ge
    (mul_nonneg (tauT_pos T hp.r9).le h)

lemma chain :
    jacmat (efBlend 1) (warpMap p) * jacmat warpMap p =
      jacmat ef (warpEnd p) * jacmat warpEnd p := by
  have he : efBlend 1 ∘ warpMap =ᶠ[𝓝 p] ef ∘ warpEnd := hp.near.mono fun _ h => blend h
  rw [← jacmat_comp ((cd_blend hp.map9).differentiableAt nz)
      (hp.cd_map.differentiableAt nz), he.jacmat_eq,
    jacmat_comp ((cd_ef hp.vpos).differentiableAt nz) ((cd_end hp.zone).differentiableAt nz)]

lemma det [Static.API] : (jacmat warpMap p).det ≠ 0 := by
  intro he
  have h := congrArg Matrix.det hp.chain
  rw [det_mul, det_mul, he, mul_zero] at h
  exact mul_ne_zero (det_ef hp.vpos) (facts_end hp.zone).det h.symm

lemma metric [Static.API] :
    Coord.pullback warpMap seedStatic p = Far.phys (h 1) p := by
  rw [Coord.pullback, seedStatic, Coord.pullback, ← pull_mul, hp.chain, hp.blend,
    Far.phys, metric_end hp.zone, Coord.pullback, ← scri_eq hp.vpos, scriPull, Coord.pullback,
    smul_pull, ← pull_mul, end_v hp.zone, vhat, smul_smul, smul_smul]
  have hy := hp.ypos
  have hl := hp.zone.L_pos
  have he : (Far.y p)⁻¹^2 * L 1 p ^ 2 * (Far.y p / L 1 p)^2 = 1 := by field_simp
  rw [he, one_smul]

lemma facts [Static.API] : WarpMapFacts p where
  smooth := hp.cd_map
  det := hp.det
  blend := hp.blend
  cone := hp.cone
  large := hp.large
  direction := hp.direction
  time_bound := hp.time_bound
  ahead := hp.ahead
  derivative_neg := hp.derivative_neg
  metric := hp.metric

end Inside

public theorem makeWarpAPI [Static.API] : WarpAPI where
  seedStatic_iso := seed_iso
  end_facts := facts_end
  end_injective := fun _ hp _ hq => injective_end hp hq
  map_facts hp ht := Inside.facts ⟨hp, ht⟩
  map_injective := fun _ hp _ hq => Inside.injective_map hp hq
  map_bottom := Inside.map_bottom
  map_radial hp ht := Inside.radial_map ⟨hp, ht⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Align.Warping.makeWarpAPI

end Warping

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align
