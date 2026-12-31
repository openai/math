module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectExteriorTNewtonAnsatz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The Newton orbit with moving satellites

Now we want two satellite sources just outside the orbit, at a prescribed
small gap from the crossings on the axis. This looks singular as the
gap goes to zero. We prove C¹ dependence through this limit, in suitably
rescaled parameters.

In the source denominators we substitute a primitive from the
corresponding end. Thus for *any* candidate state near the circle the
separation is at least of order gap plus distance from that end; and the
singular force varies well as a weighted continuous function (weight
vanishing like distance to the power 1/4). Taking the primitive then
accommodates two factors of this weight. We apply the same implicit
function theorem as before, in the same Banach space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton

set_option autoImplicit false

@[expose] public section

noncomputable section

open Newton.Extensions
open scoped RealArith

open Filter Set Topology
open scoped ContDiff ComplexConjugate FastInstances FastInstances.Normed
open Complex (I)
open scoped Real

def edge (j : Fin 2) : Arc := ![start, finish] j
def side (j : Fin 2) : ℝ := ![1, -1] j

lemma side_sq (j : Fin 2) : side j ^ 2 = 1 := by
  fin_cases j <;> norm_num [side]

lemma edge_cos (j : Fin 2) : Real.cos (edge j) = side j := by
  fin_cases j
  · exact Real.cos_zero
  · exact Real.cos_pi

lemma edge_sin (j : Fin 2) : Real.sin (edge j) = 0 := by
  fin_cases j
  · exact Real.sin_zero
  · exact Real.sin_pi

lemma edge_cis (j : Fin 2) : cis (edge j) = (side j : ℂ) :=
  Complex.ext (edge_cos _) (edge_sin _)

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ∞ω}

/-! ## Taking the primitive

We show smoothness into continuous paths, given smoothness of the
integrand after weighting. Use an elementary substitution.
-/

def weight (s : Arc) := √(√((s : ℝ) * (π - s)))

lemma weight_cont : Continuous weight :=
  (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)).sqrt.sqrt

lemma weight_bound (j : Fin 2) (s : Arc) :
    weight s ^ 4 ≤ 4 * |(s : ℝ) - edge j| := by
  have hp : 0 ≤ π - s := sub_nonneg.mpr s.2.2
  rw [weight, show 4 = 2*2 from rfl, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg s.2.1 hp)]
  fin_cases j
  · change _ ≤ 4 * |(s : ℝ) - 0|
    rw [mul_comm, sub_zero, abs_of_nonneg s.2.1]
    exact mul_le_mul_of_nonneg_right (by linarith [s.2.1, Real.pi_le_four]) s.2.1
  · change _ ≤ 4 * |(s : ℝ) - π|
    rw [abs_sub_comm, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (s.2.2.trans Real.pi_le_four) hp

private def slow (s : ℝ) := π/2 * (1 - Real.cos s)

private def down : C(Arc, Arc) where
  toFun s := ⟨slow s, by
    have hp := Real.pi_pos
    constructor
    · exact mul_nonneg (by linarith) (sub_nonneg.mpr (Real.cos_le_one _))
    · unfold slow
      nlinarith [Real.neg_one_le_cos s]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp continuous_subtype_val)))

private def up : C(Arc, Arc) where
  toFun s := ⟨Real.arccos (1 - 2*s/π), Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  continuous_toFun := Continuous.subtype_mk (Real.continuous_arccos.comp
    (continuous_const.sub ((continuous_const.mul continuous_subtype_val).div_const π))) _

private lemma slow_up (s : Arc) : slow (up s) = s := by
  have hp := Real.pi_pos
  have h₁ : -(1:ℝ) ≤ 1 - 2*s/π := by
    have : 2*(s:ℝ)/π ≤ 2 := (div_le_iff₀ hp).mpr (by linarith [s.2.2])
    linarith
  have h₂ : 1 - 2*(s:ℝ)/π ≤ 1 :=
    sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) s.2.1) hp.le)
  change π/2 * (1 - Real.cos (Real.arccos _)) = _
  rw [Real.cos_arccos h₁ h₂]
  field_simp
  rarith

private lemma slow_deriv (s : Arc) :
    HasDerivAt slow (weight (down s)^2) s := by
  refine (((Real.hasDerivAt_cos s).const_sub 1).const_mul (π/2)).congr_deriv ?_
  rw [neg_neg, weight, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hp : 0 ≤ π/2 * Real.sin s := mul_nonneg (by positivity)
    (Real.sin_nonneg_of_nonneg_of_le_pi s.2.1 s.2.2)
  change _ = √(slow s * (π - slow s))
  have e : slow s * (π - slow s) = (π/2 * Real.sin s)^2 := by
    unfold slow
    rarith [(Real.sin_sq_add_cos_sq s) * (π/2)^2]
  rw [e, Real.sqrt_sq hp]

lemma weighted_prim [CompleteSpace F] {f : E → Arc → F} {x : E}
    (hc : ∀ᶠ y in 𝓝 x, Continuous (f y))
    (hw : Traces k (fun y s => weight s ^ 2 • f y s) x) :
    ContDiffAt ℝ k (fun y => prim (pack (f y))) x := by
  obtain ⟨g, hg, he⟩ := hw
  let comp := ContinuousMap.compCLM ℝ F (α := Arc) (β := Arc)
  apply (((hg.nmap (comp down)).nmap prim).nmap (comp up)).congr_of_eventuallyEq
  filter_upwards [he, hc] with y hy hf
  refine ContinuousMap.ext fun s => ?_
  have hd (t : Arc) : HasDerivAt (anti (pack (f y)) ∘ slow) ((comp down) (g y) t) t := by
    refine (HasDerivAt.scomp (t:ℝ) (h := slow)
      (anti_deriv_at (pack (f y)) (down t)) (slow_deriv t)).congr_deriv ?_
    rw [pack_eq hf]
    exact (hy _).symm
  change anti (pack (f y)) s = anti ((comp down) (g y)) (up s)
  have e : slow 0 = 0 := by simp [slow]
  rw [anti_of_deriv _ hd, Function.comp_apply, Function.comp_apply, slow_up, e, anti_zero,
    sub_zero]

/-! ## The singular kernel -/

def spin : Trail ℂ :=
  ⟨fun s => I * cis s, continuous_const.mul (cis_cont.comp continuous_subtype_val)⟩

def gap (h : ℝ) := h ^ 16

namespace Kernel

abbrev Data := ℝ × Trail ℂ

def zone : Set Data := {x | |x.1| < 1 ∧ ‖x.2 - spin‖ < 1/8}

lemma zone_open : IsOpen zone :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const)

lemma zone_base : zone ∈ 𝓝 ((0,spin) : Data) :=
  zone_open.mem_nhds ⟨by simp, by norm_num⟩

def chord (j : Fin 2) : Trail ℂ →L[ℝ] Trail ℂ :=
  prim - plain.comp ((evAt (edge j)).comp prim)

def den (j : Fin 2) (x : Data) (s : Arc) : ℂ :=
  conj (chord j x.2 s) - (side j * gap x.1 : ℝ)

def kernel (j : Fin 2) (x : Data) (s : Arc) : ℂ :=
  (x.1 ^ 15 : ℝ) * (den j x s)⁻¹

def coat (j : Fin 2) (x : Data) : Trail ℂ :=
  pack (fun s => weight s * kernel j x s)

variable {x : Data}

private lemma chord_spin (j : Fin 2) (s : Arc) :
    chord j spin s = cis s - cis (edge j) := by
  have hd (s : Arc) : HasDerivAt cis (spin s) s := (cis_tan s).deriv
  change anti spin s - anti spin (edge j) = _
  rw [anti_of_deriv _ hd, anti_of_deriv _ hd, sub_sub_sub_cancel_right]

private lemma chord_bound (s t : Arc) :
    |(s : ℝ)-t| ≤ 2 * ‖cis s - cis t‖ := by
  let u := ((s:ℝ)-t)/2
  have ha : |u| ≤ π/2 := by
    unfold u
    exact abs_le.mpr ⟨by linarith [s.2.1,t.2.2], by linarith [s.2.2,t.2.1]⟩
  have hb : (1/2:ℝ) ≤ 2/π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  have hc := (mul_le_mul_of_nonneg_right hb (abs_nonneg u)).trans
    (Real.mul_abs_le_abs_sin ha)
  have he : ‖cis s - cis t‖^2 = (2 * |Real.sin u|)^2 := by
    rw [← dot_self, mul_pow, sq_abs]
    change (Real.cos s - Real.cos t)*_ + _ = _
    simp only [cis, Complex.sub_im, Complex.sub_re]
    have hd := Real.cos_two_mul' u
    rw [show 2*u = (s:ℝ)-t by unfold u; rarith, Real.cos_sub] at hd
    rarith [hd, Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t,
      Real.sin_sq_add_cos_sq u]
  rw [(sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp he,
    show (s:ℝ)-t = 2*u by unfold u; rarith, abs_mul, abs_of_pos (by norm_num)]
  linarith

private lemma side_norm (j : Fin 2) : |side j| = 1 :=
  (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, side_sq, one_pow])

lemma separation (hx : x ∈ zone) (j : Fin 2) (s : Arc) :
    |(s:ℝ) - edge j| + gap x.1 ≤ 10 * ‖den j x s‖ := by
  have hp : 0 ≤ gap x.1 := by unfold gap; positivity
  let a := conj (cis s - cis (edge j))
  let b : ℂ := (side j * gap x.1 : ℝ)
  let d := a - b
  have hg : gap x.1 ≤ ‖d‖ := by
    have h := norm_sub_le (conj (cis s)) d
    have e : conj (cis s) - d = (side j * (1 + gap x.1) : ℝ) := by
      unfold d a b
      rw [edge_cis, map_sub, Complex.conj_ofReal]
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, side_norm, one_mul,
      abs_of_nonneg (add_nonneg zero_le_one hp), RCLike.norm_conj, cis_norm] at h
    exact le_of_add_le_add_left h
  have hc := norm_add_le d b
  have e : d+b = a := sub_add_cancel ..
  rw [e, show ‖a‖ = _ from RCLike.norm_conj _, show ‖b‖ = gap x.1 by
    unfold b
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, side_norm, one_mul, abs_of_nonneg hp]]
    at hc
  have h : ‖den j x s - d‖ ≤ 1/8 * |(s:ℝ)-edge j| := by
    rw [den]
    change ‖_ - b - (a - b)‖ ≤ _
    rw [sub_sub_sub_cancel_right, show a = conj (chord j spin s) by rw [chord_spin],
      ← map_sub, RCLike.norm_conj]
    change ‖(chord j x.2 - chord j spin) s‖ ≤ _
    rw [← map_sub]
    exact (norm_anti_sub _ _ _).trans (mul_le_mul_of_nonneg_right hx.2.le (abs_nonneg _))
  rw [norm_sub_rev] at h
  linarith only [hg, hc, h, chord_bound s (edge j), norm_sub_norm_le d (den j x s)]

lemma den_ne (hx : x ∈ zone) (hn : x.1 ≠ 0) (j : Fin 2) (s : Arc) :
    den j x s ≠ 0 := by
  have : 0 < gap x.1 := by unfold gap; positivity
  exact norm_pos_iff.mp (by linarith [separation hx j s, abs_nonneg ((s:ℝ)-edge j)])

lemma off (hx : x ∈ zone) (hn : x.1 ≠ 0) (j : Fin 2) :
    Traces ω (kernel j) x := by
  have hh : Traces ω (fun y : Data => fun _ => y.1) x := .base contDiffAt_fst
  have hd : Traces ω (den j) x :=
    (Traces.mk (contDiffAt_snd.nmap (chord j))).conjg.sub
      ((Traces.const _).mul (hh.pow 16)).ofReal
  exact (hh.pow 15).ofReal.mul (hd.inv (den_ne hx hn j))

lemma cont (hx : x ∈ zone) (j : Fin 2) : Continuous (kernel j x) := by
  by_cases hn : x.1 = 0
  · have e : kernel j x = fun _ => 0 := by ext; simp [kernel, hn]
    rw [e]
    exact continuous_const
  exact (off hx hn j).cont.self_of_nhds

lemma coat_off (hx : x ∈ zone) (hn : x.1 ≠ 0) (j : Fin 2) :
    ContDiffAt ℝ ω (coat j) x :=
  ((Traces.curve weight_cont).ofReal.mul (off hx hn j)).packed

lemma coat_at (hx : x ∈ zone) (j : Fin 2) (s : Arc) :
    coat j x s = weight s * kernel j x s :=
  congrFun (pack_eq ((Complex.continuous_ofReal.comp weight_cont).mul (cont hx j))) s

private lemma product (hx : x ∈ zone) (j : Fin 2) (s : Arc) :
    coat j x s * den j x s = (weight s * x.1 ^ 15 : ℝ) := by
  rw [coat_at hx, kernel, Complex.ofReal_mul]
  by_cases hn : x.1 = 0
  · simp [hn]
  rw [mul_assoc, mul_assoc, inv_mul_cancel₀ (den_ne hx hn j s), mul_one]

private lemma cross (hx : x ∈ zone) (j : Fin 2) (s : Arc) :
    |weight s| * |x.1| ^ 12 ≤ 40 * ‖den j x s‖ := by
  let a := |x.1| ^ 4
  have ha : 0 ≤ a := by unfold a; positivity
  have hg : a ^ 4 = gap x.1 := by
    unfold a gap
    rw [← pow_mul]
    exact (by decide : Even 16).pow_abs _
  rw [show 12 = 4 * 3 from rfl, pow_mul]
  change |weight s| * a ^ 3 ≤ _
  have h := separation hx j s
  rcases le_total |weight s| a with h₁|h₁
  · apply (mul_le_mul_of_nonneg_right h₁ (pow_nonneg ha 3)).trans
    rw [← pow_succ', hg]
    linarith [abs_nonneg ((s:ℝ)-edge j), norm_nonneg (den j x s)]
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h₁ 3) (abs_nonneg _)).trans
    rw [← pow_succ', (by decide : Even 4).pow_abs]
    apply (weight_bound j s).trans
    linarith [show 0 ≤ gap x.1 by rw [← hg]; positivity]

private lemma bound (hx : x ∈ zone) (j : Fin 2) :
    ‖coat j x‖ ≤ 40 * |x.1| ^ 3 := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  by_cases hn : x.1 = 0
  · simp [coat_at hx, kernel, hn]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (den_ne hx hn j s))
  rw [← norm_mul, product hx, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
  rarith [mul_le_mul_of_nonneg_right (cross hx j s) (show 0 ≤ |x.1| ^ 3 by positivity)]

private lemma flat (hx : x ∈ zone) (h : x.1 = 0) (j : Fin 2) :
    HasFDerivAt (coat j) (0 : Data →L[ℝ] Trail ℂ) x := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc => ?_)
  have e := bound hx j
  rw [h] at e
  norm_num at e
  have he := show ContinuousAt (fun y : Data => 40 * |y.1| ^ 2) x from
    (continuous_const.mul (continuous_fst.abs.pow 2)).continuousAt
  filter_upwards [zone_open.mem_nhds hx,
    he (gt_mem_nhds (show 40 * |x.1| ^ 2 < c by simpa [h]))] with y hy hy'
  rw [e, zero_apply, sub_zero, sub_zero]
  apply (bound hy j).trans
  rw [pow_succ, ← mul_assoc]
  apply mul_le_mul (le_of_lt hy') _ (abs_nonneg _) hc.le
  simpa [h] using (show ‖(y-x).1‖ ≤ ‖y-x‖ from le_max_left ..)

private lemma dpow {f : ℝ → ℝ} {t x y : ℝ} (h : Tan t f x y) (n : ℕ) :
    Tan t (fun s => f s ^ n) (x ^ n) (n * x ^ (n-1) * y) := by
  obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, h.fun_pow _⟩

private def dden (j : Fin 2) (x y : Data) (s : Arc) : ℂ :=
  conj (chord j y.2 s) - (side j * (16 * x.1 ^ 15 * y.1) : ℝ)

private lemma d_product (hx : x ∈ zone) (hn : x.1 ≠ 0) (j : Fin 2) (s : Arc) (y : Data) :
    fderiv ℝ (coat j) x y s * den j x s =
      (weight s * (15 * x.1 ^ 14 * y.1) : ℝ) - coat j x s * dden j x y s := by
  have h := Tan.line x y
  have hh := h.map (ContinuousLinearMap.fst ..)
  have hd : Tan 0 (fun t => den j (x + t • y) s) (den j x s) (dden j x y s) := by
    exact ((((h.map (ContinuousLinearMap.snd ..)).map (chord j)).map (evAt s)).conjg).sub
      ((dpow hh 16).lmul _).ofReal
  have hc := ((h.bind ((coat_off hx hn j).differentiableAt
    (by simp)).hasFDerivAt).map (evAt s)).mul hd
  apply eq_sub_of_add_eq
  have he := ((dpow hh 15).lmul (weight s)).ofReal
  apply hc.deriv.unique
  refine he.deriv.congr_of_eventuallyEq ?_
  have h0 : Tendsto (fun t : ℝ => x + t • y) (𝓝 0) (𝓝 x) :=
    by simpa [ContinuousAt] using h.deriv.continuousAt
  exact (h0.eventually (show ∀ᶠ z in 𝓝 x, z ∈ zone from zone_open.mem_nhds hx)).mono
    fun _ hz => product hz j s

private lemma d_den (hx : x ∈ zone) (j : Fin 2) (s : Arc) (y : Data) (hy : ‖y‖ = 1) :
    |x.1| * ‖dden j x y s‖ ≤ 160 * ‖den j x s‖ := by
  have h₁ : |y.1| ≤ 1 := hy ▸ (show |y.1| ≤ ‖y‖ from le_max_left ..)
  have h₂ : ‖y.2‖ ≤ 1 := hy ▸ (show ‖y.2‖ ≤ ‖y‖ from le_max_right ..)
  have h : ‖dden j x y s‖ ≤ |(s:ℝ)-edge j| + 16 * |x.1|^15 := by
    unfold dden
    apply (norm_sub_le ..).trans
    rw [RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul, side_norm, one_mul,
        abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 16)]
    exact add_le_add ((norm_anti_sub ..).trans (mul_le_of_le_one_left (abs_nonneg _) h₂))
      (mul_le_of_le_one_right (by positivity) h₁)
  have hg : gap x.1 = |x.1| ^ 16 := ((by decide : Even 16).pow_abs _).symm
  have he := separation hx j s
  rw [hg] at he
  apply (mul_le_mul_of_nonneg_left h (abs_nonneg x.1)).trans
  rarith [he, mul_le_mul_of_nonneg_right (show |x.1| ≤ 16 from hx.1.le.trans (by norm_num))
    (abs_nonneg ((s:ℝ)-edge j))]

private lemma d_bound (hx : x ∈ zone) (j : Fin 2) :
    ‖fderiv ℝ (coat j) x‖ ≤ 7000 * |x.1| ^ 2 := by
  by_cases hn : x.1 = 0
  · rw [(flat hx hn j).fderiv, norm_zero]
    positivity
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun y hy =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
  have h₁ : |y.1| ≤ 1 := hy ▸ (show |y.1| ≤ ‖y‖ from le_max_left ..)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (den_ne hx hn j s))
  rw [← norm_mul, d_product hx hn]
  apply (norm_sub_le ..).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
    abs_of_pos (by norm_num : (0:ℝ) < 15)]
  have hc := ((coat j x).norm_coe_le_norm s).trans (bound hx j)
  rarith [mul_le_mul_of_nonneg_right hc (norm_nonneg (dden j x y s)),
    mul_le_mul_of_nonneg_right (d_den hx j s y hy) (sq_nonneg |x.1|),
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ |weight s| * |x.1|^14 by positivity),
    mul_le_mul_of_nonneg_right (cross hx j s) (sq_nonneg |x.1|)]

lemma smooth (j : Fin 2) : ContDiffOn ℝ 1 (coat j) zone := by
  rw [← zero_add (1 : ℕ∞ω), contDiffOn_succ_iff_fderiv_of_isOpen zone_open, contDiffOn_zero]
  refine ⟨?_, by simp, ?_⟩
  · intro y hy
    apply DifferentiableAt.differentiableWithinAt
    by_cases hn : y.1 = 0
    · exact (flat hy hn j).differentiableAt
    · exact (coat_off hy hn j).differentiableAt (by simp)
  · intro y hy
    apply ContinuousAt.continuousWithinAt
    by_cases hn : y.1 = 0
    · rw [ContinuousAt, (flat hy hn j).fderiv]
      have he : ContinuousAt (fun z : Data => 7000 * |z.1| ^ 2) y :=
        (continuous_const.mul (continuous_fst.abs.pow 2)).continuousAt
      simp [ContinuousAt, hn] at he
      apply squeeze_zero_norm' _ he
      filter_upwards [zone_open.mem_nhds hy] with _ hz
      simpa using d_bound hz j
    · exact (coat_off hy hn j).continuousAt_fderiv (by simp)

lemma regular (hx : x ∈ zone) (hk : k = 1 ∨ x.1 ≠ 0) (j : Fin 2) :
    Traces k (fun y s => weight s * kernel j y s) x := by
  refine ⟨coat j, ?_, ?_⟩
  · rcases hk with rfl | hn
    · exact (smooth j).contDiffAt (zone_open.mem_nhds hx)
    · exact (coat_off hx hn j).of_le le_top
  · filter_upwards [zone_open.mem_nhds hx] with _ hy
    exact coat_at hy j

end Kernel

/-! ## Weighted right hand side -/

lemma logRate_smul (l : ℝ) (x : Phase) (w : ℝ) (g : ℂ) :
    logRate l x (w*g) = w * logRate l x g := by
  unfold logRate dot
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rarith

lemma bend_smul (l : ℝ) (x : Phase) (w : ℝ) (g : ℂ) :
    bend l x (w*g) = w * bend l x g := by
  unfold bend dot
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rarith

lemma stiffness_smul (l : ℝ) (x : Phase) (w : ℝ) (g : ℂ) :
    stiffness l x (w*g) = w^2 * stiffness l x g := by
  unfold stiffness dot
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rarith

private lemma rhs_smul (l : ℝ) (x : Phase) (w : ℝ) (g : ℂ) :
    Phase.mk
      (((w^2 : ℝ) : ℂ) * (l * (I*x.n))) (w * (l * (I*(w*g))))
      (w^2*x.pu)
      (2*w*logRate l x (w*g)*x.pu - stiffness l x (w*g)*x.u + w^2*pin x)
      (w^2*x.pv)
      (2*w*logRate l x (w*g)*x.pv - stiffness l x (w*g)*x.v + w*(l*bend l x (w*g))) =
    w^2 • rhs l x g := by
  rw [logRate_smul, stiffness_smul, bend_smul]
  apply Phase.ext
  · rfl
  · change w * (l * (I*(w*g))) = w^2 • ((l:ℂ) * (I*g))
    rw [Complex.real_smul, Complex.ofReal_pow]
    ring
  · exact (Phase.uL.map_smul (w^2) (rhs l x g)).symm
  · rw [show (w^2 • rhs l x g).pu = _ from Phase.puL.map_smul ..]
    change 2*w*(w*logRate l x g)*x.pu - (w^2*stiffness l x g)*x.u + w^2*pin x =
      w^2*(2*logRate l x g*x.pu - stiffness l x g*x.u + pin x)
    rarith
  · exact (Phase.vL.map_smul (w^2) (rhs l x g)).symm
  · rw [show (w^2 • rhs l x g).pv = _ from Phase.pvL.map_smul ..]
    change 2*w*(w*logRate l x g)*x.pv - (w^2*stiffness l x g)*x.v + w*(l*(w*bend l x g)) =
      w^2*(2*logRate l x g*x.pv - stiffness l x g*x.v + l*bend l x g)
    rarith

namespace Traces

lemma comp {x : E} {f : E → F} {g : F → Arc → G}
    (hg : Traces k g (f x)) (hf : ContDiffAt ℝ k f x) :
    Traces k (fun y => g (f y)) x := by
  obtain ⟨_, hm, he⟩ := hg
  exact ⟨_, hm.ncomp hf rfl, hf.continuousAt.eventually he⟩

variable {x : E} {l : E → Arc → ℝ} {f : E → Arc → Phase} {g : E → Arc → ℂ}

lemma rhs_weighted (hl : Traces k l x) (hf : Traces k f x)
    (hg : Traces k (fun y s => (weight s : ℂ) * g y s) x)
    (hm : ∀ s, (f x s).m ≠ 0) (hu : ∀ s, (f x s).u ≠ 0) :
    Traces k (fun y s => weight s ^ 2 • Newton.rhs (l y s) (f y s) (g y s)) x := by
  have hw := curve (k := k) (x := x) weight_cont
  have ht := hw.pow 2
  have hr := ((const 2).mul hw).mul (hl.logRate hf hg hm)
  have hq := hl.stiffness hf hg hm
  have hb := hl.bend hf hg hm
  exact (phase
    (ht.ofReal.mul (hl.ofReal.mul ((const I).mul hf.n)))
    (hw.ofReal.mul (hl.ofReal.mul ((const I).mul hg)))
    (ht.mul hf.pu) (((hr.mul hf.pu).sub (hq.mul hf.u)).add (ht.mul (hf.pin hu)))
    (ht.mul hf.pv) (((hr.mul hf.pv).sub (hq.mul hf.v)).add (hw.mul (hl.mul hb)))).eq
      (fun _ _ => rhs_smul ..)

end Traces

/-! ## The moving problem

Parameters: regular bank, period parameter, and the variables h and κ.
Gap h^16 and satellite strengths κ h^15. Later κ itself will have a
factor h; the extra flexibility is useful for tuning.
-/

def crossings : Track →L[ℝ] Two :=
  ContinuousLinearMap.pi fun j =>
    Complex.reCLM.comp (Phase.zL.comp (evAt (edge j)))

def sats (c : Two) (h : ℝ) : Two :=
  fun j => c j + side j * gap h

abbrev Moving := (Bank × ℝ) × ℝ × Two

namespace Moving

def bank (p : Moving) := p.1.1
def ell (p : Moving) := p.1.2
def h (p : Moving) := p.2.1
def κ (p : Moving) := p.2.2
def power (p : Moving) : Two := fun j => p.κ j * p.h ^ 15
def reg (p : Moving) := p.bank.par p.ell
def base : Moving := ((0,1),0)

abbrev Problem := Moving × Track

def actual (y : Problem) : Param :=
  ((y.1.bank, sats (crossings y.2) y.1.h, y.1.power), y.1.ell)

def dz (y : Problem) (s : Arc) : ℂ :=
  y.1.ell * (I * (y.2 s).n)

def data (y : Problem) : Kernel.Data := (y.1.h, pack (dz y))

def g (y : Problem) (s : Arc) : ℂ :=
  y.1.bank.field (y.2 s).z + ∑ j, y.1.κ j * Kernel.kernel j (data y) s

def vector (y : Problem) (s : Arc) : Phase :=
  rhs y.1.ell (y.2 s) (g y s)

def defect (y : Problem) : Track :=
  y.2 - step (y.2, pack (vector y))

def slip (y : Problem) (s : Arc) : ℝ :=
  (bend y.1.ell (y.2 s) (g y s) * (y.2 s).v - y.1.ell) / (y.2 s).m

def delay (y : Problem) := prim (pack (slip y))

def track (p : Moving) := solve defect (p,0) circle

variable {p : Moving} {y : Problem}

lemma reg_cd : ContDiffAt ℝ k reg p :=
  (contDiffAt_fst.fst.prodMk contDiffAt_const).prodMk contDiffAt_fst.snd

lemma actual_cd : ContDiffAt ℝ k actual y := by
  have hh : ContDiffAt ℝ k (fun z : Problem => z.1.h) y := contDiffAt_fst.snd.fst
  have hp : ContDiffAt ℝ k (fun z : Problem => z.1.power) y :=
    contDiffAt_pi.mpr fun j =>
      (contDiffAt_fst.snd.snd.nmap (ContinuousLinearMap.proj j)).mul (hh.pow 15)
  have hc : ContDiffAt ℝ k (fun z : Problem => sats (crossings z.2) z.1.h) y :=
    contDiffAt_pi.mpr fun j =>
      ((contDiffAt_snd.nmap crossings).nmap (ContinuousLinearMap.proj j)).add
        (contDiffAt_const.mul (hh.pow 16))
  exact (contDiffAt_fst.fst.fst.prodMk (hc.prodMk hp)).prodMk contDiffAt_fst.fst.snd

private lemma params : Traces k (fun z : Problem => fun _ => z.1) y :=
  .base contDiffAt_fst

private lemma state : Traces k (fun z : Problem => fun s => z.2 s) y :=
  .mk contDiffAt_snd

lemma dz_traces : Traces k dz y :=
  params.fst.snd.ofReal.mul ((Traces.const I).mul state.n)

lemma data_cd : ContDiffAt ℝ k data y :=
  contDiffAt_fst.snd.fst.prodMk dz_traces.packed

lemma data_at (s : Arc) : (data y).2 s = dz y s :=
  congrFun (pack_eq (dz_traces (k := ω)).cont.self_of_nhds) s

lemma data_base : data (base,circle) = (0,spin) := by
  refine Prod.ext rfl (ContinuousMap.ext fun s => ?_)
  rw [data_at]
  change (↑(1:ℝ) : ℂ) * (spin s) = _
  rw [Complex.ofReal_one, one_mul]

structure Zone (y : Problem) : Prop where
  ready : Ready y.1.reg y.2
  data_mem : data y ∈ Kernel.zone

lemma zone_base : Zone (base,circle) :=
  ⟨circle_good.toReady, data_base ▸ mem_of_mem_nhds Kernel.zone_base⟩

lemma Zone.eventually (hy : Zone y) : ∀ᶠ z in 𝓝 y, Zone z := by
  have hc : ContDiffAt ℝ 1 (fun z : Problem => (z.1.reg,z.2)) y :=
    (reg_cd.ncomp contDiffAt_fst rfl).prodMk contDiffAt_snd
  filter_upwards [hc.continuousAt.eventually hy.ready.eventually,
    (data_cd (k := ω)).continuousAt (Kernel.zone_open.mem_nhds hy.data_mem)]
    with z h₁ h₂ using ⟨h₁,h₂⟩

lemma Zone.bank_traces (hy : Zone y) :
    Traces k (fun z : Problem => fun s => z.1.bank.field (z.2 s).z) y :=
  params.fst.fst.bank state.z (fun s => (hy.ready.ok s).clear.1)

lemma Zone.g_weight (hy : Zone y) (hk : k = 1 ∨ y.1.h ≠ 0) :
    Traces k (fun z s => weight s * g z s) y := by
  have hj (j : Fin 2) : Traces k
      (fun z : Problem => fun s => weight s * (z.1.κ j * Kernel.kernel j (data z) s)) y :=
    ((params.snd.snd.get j).ofReal.mul ((Kernel.regular hy.data_mem hk j).comp data_cd)).eq
      fun _ _ => mul_left_comm ..
  refine (((Traces.curve weight_cont).ofReal.mul hy.bank_traces).add
    (Traces.sum hj Finset.univ)).eq fun z s => ?_
  rw [g, mul_add, Finset.mul_sum]

lemma Zone.g_cont (hy : Zone y) : Continuous (g y) :=
  ((hy.bank_traces (k := 1)).cont.self_of_nhds).add
    (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (Kernel.cont hy.data_mem j))

lemma Zone.vector_cont (hy : Zone y) : Continuous (vector y) :=
  ((Traces.const (x := y) (k := 1) y.1.ell).rhs (.curve y.2.continuous)
    (.curve hy.g_cont) (fun s => (hy.ready.ok s).m.ne')
    (fun s => (hy.ready.ok s).u.ne')).cont.self_of_nhds

lemma Zone.defect_cd (hy : Zone y) (hk : k = 1 ∨ y.1.h ≠ 0) :
    ContDiffAt ℝ k defect y :=
  contDiffAt_snd.sub (((contDiffAt_snd.nmap seed).nmap plain).add
    (weighted_prim (hy.eventually.mono fun _ hz => hz.vector_cont)
      (params.fst.snd.rhs_weighted state (hy.g_weight hk)
        (fun s => (hy.ready.ok s).m.ne') (fun s => (hy.ready.ok s).u.ne'))))

lemma Zone.slip_cont (hy : Zone y) : Continuous (slip y) :=
  let hm := fun s => (hy.ready.ok s).m.ne'
  let hx := Traces.curve (x := y) (k := 1) y.2.continuous
  let hb := (Traces.const y.1.ell).bend hx (.curve hy.g_cont) hm
  (((hb.mul hx.v).sub (.const y.1.ell)).div hx.m hm).cont.self_of_nhds

lemma Zone.delay_cd (hy : Zone y) : ContDiffAt ℝ 1 delay y := by
  refine weighted_prim (hy.eventually.mono fun _ hz => hz.slip_cont) ?_
  have hm := fun s => (hy.ready.ok s).m.ne'
  have hw := Traces.curve (x := y) (k := 1) weight_cont
  have hl : Traces 1 (fun z : Problem => fun _ => z.1.ell) y := params.fst.snd
  have hb := hl.bend state (hy.g_weight (.inl rfl)) hm
  refine (hw.mul (((hb.mul state.v).sub (hw.mul hl)).div state.m hm)).eq fun z s => ?_
  rw [bend_smul, smul_eq_mul, slip]
  rarith

/-! ### With satellites turned off -/

lemma g_off (h : y.1.κ = 0) (s : Arc) :
    g y s = y.1.reg.g (y.2 s) := by
  change _ = World.field (y.1.bank, 0, 0) _
  simp [World.field_blank, g, h]

lemma defect_off (h : y.1.κ = 0) : defect y = residual (y.1.reg,y.2) := by
  have e : vector y = fun s => y.1.reg.flow (y.2 s) := by
    funext s
    rw [vector, g_off h]
    rfl
  rw [defect, e]
  rfl

lemma delay_off (h : y.1.κ = 0) : delay y = lag y.1.reg y.2 := by
  have e : slip y = fun s => y.1.reg.slip (y.2 s) := by
    funext s
    rw [slip, g_off h]
    rfl
  rw [delay, e]
  rfl

lemma delay_base : delay (base,circle) = lag origin circle :=
  delay_off rfl

lemma pivot : Pivot defect base circle 0 where
  value := (defect_off rfl).trans circle_good.zero
  cd := zone_base.defect_cd (.inl rfl)
  bij := by
    have e : (fun x => defect (base,x)) = fun x => residual (origin,x) :=
      funext fun x => defect_off rfl
    rw [e]
    exact circle_good.pivot

/-! ### From moving to fixed

At a solution with nonzero gap, we have a regular solution in the
usual sense — with sources outside. We will also want the usual shear
nonvanishing.
-/

structure Settled (y : Problem) : Prop where
  zone : Zone y
  solves : defect y = 0
  gap : y.1.h ≠ 0
  shear : delay y finish / π ≠ 0

namespace Settled

lemma motion (hy : Settled y) :
    Along y.2 (vector y) ∧ (y.2 start).Axis ∧ (y.2 finish).Axis := by
  have h := (step_iff ..).mp (sub_eq_zero.mp hy.solves).symm
  rwa [pack_eq hy.zone.vector_cont] at h

lemma edge_pos (hy : Settled y) (j : Fin 2) :
    (y.2 (edge j)).z = (crossings y.2 j : ℂ) := by
  refine Complex.ext rfl ?_
  fin_cases j
  · exact hy.motion.2.1 0
  · exact hy.motion.2.2 0

lemma chord (hy : Settled y) (j : Fin 2) (s : Arc) :
    Kernel.chord j (data y).2 s = (y.2 s).z - (crossings y.2 j : ℂ) := by
  have ha : Along (fun s => (y.2 s).z) (data y).2 := by
    obtain ⟨X,hX⟩ := hy.motion.1
    exact ⟨_, fun s => (hX s).z.change (data_at s).symm⟩
  change anti (data y).2 s - anti (data y).2 (edge j) = _
  rw [ha.primitive, ha.primitive, sub_sub_sub_cancel_right, hy.edge_pos]

lemma denominator (hy : Settled y) (j : Fin 2) (s : Arc) :
    Kernel.den j (data y) s = (actual y).world.den j (y.2 s).z := by
  rw [Kernel.den, hy.chord, map_sub, Complex.conj_ofReal, sub_sub, ← Complex.ofReal_add]
  rfl

lemma field (hy : Settled y) (s : Arc) :
    g y s = (actual y).g (y.2 s) := by
  rw [g, Param.g, World.field]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [Kernel.kernel, hy.denominator, ← mul_assoc, ← Complex.ofReal_mul]
  rfl

lemma lag_eq (hy : Settled y) : lag (actual y) y.2 = delay y := by
  have e : slip y = fun s => (actual y).slip (y.2 s) := by
    funext s
    rw [slip, hy.field]
    rfl
  rw [delay, e]
  rfl

lemma safe (hy : Settled y) : Safe (actual y) y.2 := by
  intro s
  have h := hy.zone.ready.ok s
  refine ⟨⟨h.clear.1, fun j => ?_⟩, h.m, h.u, h.ell⟩
  rw [← hy.denominator]
  exact Kernel.den_ne hy.zone.data_mem hy.gap j s

lemma good (hy : Settled y) : Good (actual y) y.2 where
  ok := hy.safe
  sin1 := hy.zone.ready.sin1
  sin2 := hy.zone.ready.sin2
  shear_ne := by
    rw [Newton.shear, hy.lag_eq]
    exact hy.shear
  motion := hy.motion.1.change fun s => by
    rw [vector, hy.field]
    rfl
  start_axis := hy.motion.2.1
  finish_axis := hy.motion.2.2

end Settled

end Moving

/-! ## Solving near the circle -/

def roots (f : E × F → F) (x : F) (a : E) := solve f (a,0) x

namespace Pivot

variable [CompleteSpace E] [CompleteSpace F]
  {f : E × F → F} {a : E} {x : F}

lemma roots_cd (h : Pivot f a x 0) : ContDiffAt ℝ 1 (roots f x) a :=
  (h.solve_cd h.cd).ncomp ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const) rfl

lemma graph (h : Pivot f a x 0) :
    Tendsto (fun b => (b,roots f x b)) (𝓝 a) (𝓝 (a,x)) := by
  have h₀ := h.roots_cd.continuousAt.tendsto
  rw [show roots f x a = x from h.solve_self] at h₀
  exact tendsto_id.prodMk_nhds h₀

lemma roots_spec (h : Pivot f a x 0) :
    ∀ᶠ b in 𝓝 a, f (b,roots f x b) = 0 ∧
      (ContDiffAt ℝ ω f (b,roots f x b) → ContDiffAt ℝ ω (roots f x) b) := by
  have hc (b : E) : ContDiffAt ℝ ω (fun z => ((z,(0:F)),x)) b :=
    (contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const
  filter_upwards [(hc a).continuousAt.eventually (h.inverse (k := ω))] with b hb
  exact ⟨hb.1, fun hd => (hb.2 hd).ncomp (hc b) rfl⟩

lemma roots_unique (h : Pivot f a x 0) :
    ∀ᶠ y in 𝓝 (a,x), f y = 0 → roots f x y.1 = y.2 := by
  filter_upwards [
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.restore
  ] with y hy hz
  change solve f (y.1,f y) x = y.2 at hy
  rwa [hz] at hy

end Pivot

namespace Moving

lemma track_base : track base = circle :=
  pivot.solve_self

lemma track_cd : ContDiffAt ℝ 1 track base :=
  pivot.roots_cd

lemma track_launch :
    ∀ᶠ p in 𝓝 base, p.h ≠ 0 → ContDiffAt ℝ ω track p ∧ Settled (p,track p) := by
  have hn : delay (base,circle) finish / π ≠ 0 := by
    rw [delay_base]
    exact circle_good.shear_ne
  have hd := ((zone_base.delay_cd.nmap (evAt finish)).div_const π).continuousAt.eventually_ne hn
  filter_upwards [pivot.roots_spec, pivot.graph.eventually zone_base.eventually,
    pivot.graph.eventually hd] with p hp hz hd he
  exact ⟨hp.2 (hz.defect_cd (.inr he)), hz, hp.1, he, hd⟩

lemma track_off : ∀ᶠ p in 𝓝 base, p.κ = 0 → track p = orbit p.reg := by
  have ht : Tendsto reg (𝓝 base) (𝓝 origin) :=
    (reg_cd (k := ω)).continuousAt
  have ho := orbit_cd.continuousAt.tendsto
  rw [orbit_origin] at ho
  filter_upwards [ht.eventually orbit_good,
    (tendsto_id.prodMk_nhds (ho.comp ht)).eventually pivot.roots_unique]
    with p hp hr he
  exact hr ((defect_off he).trans hp.zero)

end Moving

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton
