module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathTCook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRecovery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Phases and path control

We consider the scalar path equation of ADS Xray §6. Here is
a proof using differences and our atomic path norms.

The key input on the scalar term is a half-order dual bound
for each label. This yields path control for multiplication
by the integrated phase, with log loss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Auction

open MeasureTheory Tcook
open scoped Real ComplexConjugate

/-! ## Phase factors on the labels -/

abbrev Rate (r : Rake) := ℝ → r.Label → ℂ

/-- A clipped real phase velocity with budget K. -/
structure Clip {r : Rake} (p : Rate r) (R K B : ℝ) : Prop where
  K0 : 0 ≤ K
  B0 : 0 ≤ B
  real (t j) : conj (p t j) = p t j
  cont (j) : Continuous (fun t => p t j)
  supp (j) : HasCompactSupport (fun t => p t j)
  bound (t j) : ‖p t j‖ ≤ B
  test (j) (f : ℝ → ℂ) (hf : Tpath f) :
    ‖∫ t, inner ℂ (f t) (p t j)‖ ≤ K * Tatom R f

section

variable {r : Rake} {p : Rate r} {R K B : ℝ}

def prim (p : Rate r) (j : r.Label) (t : ℝ) : ℂ := ∫ s in 0..t, p s j

def spin (p : Rate r) : Rate r := fun t j => Complex.exp (-r.iSign j * prim p j t)

namespace Clip

variable (hp : Clip p R K B)
include hp

theorem neg : Clip (-p) R K B where
  K0 := hp.K0
  B0 := hp.B0
  real t j := by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hp.real]
  cont j := (hp.cont j).neg
  supp j := (hp.supp j).neg
  bound t j := by rw [Pi.neg_apply, Pi.neg_apply, norm_neg]; exact hp.bound ..
  test j f hf := by
    simpa only [Pi.neg_apply, inner_neg_right, integral_neg, norm_neg] using hp.test j f hf

theorem prim_diff (j) : ContDiff ℝ 1 (prim p j) :=
  primitive_contDiff (hp.cont j) _

theorem prim_deriv (j) : deriv (prim p j) = fun t => p t j :=
  primitive_deriv (hp.cont j) _

theorem conj_exponent (t j) :
    conj (-r.iSign j * prim p j t) = -(-r.iSign j * prim p j t) := by
  have h : conj (prim p j t) = prim p j t := by
    simp only [prim, intervalIntegral, map_sub, ← integral_conj, hp.real]
  rw [map_mul, map_neg, h, r.conj_iSign, neg_mul]

theorem re_exponent (t j) : (-r.iSign j * prim p j t).re = 0 := by
  have h := congrArg Complex.re (hp.conj_exponent t j)
  rw [Complex.conj_re, Complex.neg_re] at h
  linarith only [h]

theorem spin_norm (t j) : ‖spin p t j‖ = 1 := by
  rw [spin, Complex.norm_exp, hp.re_exponent, Real.exp_zero]

theorem spin_neg (t j) : spin (-p) t j = conj (spin p t j) := by
  have h : prim (-p) j t = -prim p j t := intervalIntegral.integral_neg
  rw [spin, spin, h, ← Complex.exp_conj, hp.conj_exponent, mul_neg]

theorem spin_mul (t j) : spin p t j * spin (-p) t j = 1 := by
  rw [hp.spin_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq, hp.spin_norm, one_pow,
    Complex.ofReal_one]

theorem spin_diff (j) : ContDiff ℝ 1 fun t => spin p t j :=
  (contDiff_const.mul (hp.prim_diff j)).cexp

theorem spin_deriv (t j) : deriv (fun s => spin p s j) t = spin p t j * (-r.iSign j * p t j) :=
  ((primitive_hasDeriv (hp.cont j) 0 t).const_mul _).cexp.deriv

omit hp in
private theorem exp_lip {x y : ℂ} (hx : x.re ≤ 0) (hy : y.re ≤ 0) :
    ‖Complex.exp y - Complex.exp x‖ ≤ ‖y - x‖ := by
  rw [← one_mul ‖y - x‖]
  exact (convex_halfSpace_le Complex.reCLM.isLinear 0).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ => Complex.differentiableAt_exp) (fun z hz => by
      rw [Complex.deriv_exp, Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hz) hx hy

theorem spin_lip (s t j) : ‖spin p t j - spin p s j‖ ≤ ‖prim p j t - prim p j s‖ := by
  apply (exp_lip (hp.re_exponent s j).le (hp.re_exponent t j).le).trans
  rw [← mul_sub, norm_mul, norm_neg, r.norm_iSign, one_mul]

theorem prim_delta (j h) : Tpath (tdiff h (prim p j)) := by
  rw [← tbox_of_deriv h (hp.prim_diff j), hp.prim_deriv]
  exact tbox_path h (hp.cont j) (hp.supp j)

theorem lp_prim_delta (j) {h : ℝ} (hh : pathMass R * |h| ≤ 1) :
    lpNorm (tdiff h (prim p j)) 2 volume ≤ K * √(3 * |h|) := by
  rw [← add_zero (K * _), ← zero_mul |h|]
  exact lp_diff_of_test R ℂ hp.K0 le_rfl (hp.prim_diff j)
    (by rw [hp.prim_deriv]; exact hp.supp j)
    (fun f hf => by rw [hp.prim_deriv, zero_mul, add_zero]; exact hp.test j f hf) hh

end Clip

attribute [irreducible] prim spin

/-! ## Phase multiplication -/

theorem norm_labels {c : r.Label → ℂ} (hc : ∀ j, ‖c j‖ = 1) (x : r.Fiber) :
    ‖c • x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, label_smul_apply, norm_mul, hc, one_mul]

def turn (p : Rate r) (a : ℝ → r.Fiber) : ℝ → r.Fiber := spin p • a

theorem turn_apply (p : Rate r) (a : ℝ → r.Fiber) (t) : turn p a t = spin p t • a t := rfl

theorem turn_add (p : Rate r) (a b : ℝ → r.Fiber) :
    turn p (a + b) = turn p a + turn p b :=
  smul_add ..

theorem turn_sub (p : Rate r) (a b : ℝ → r.Fiber) :
    turn p (a - b) = turn p a - turn p b :=
  smul_sub ..

variable {a : ℝ → r.Fiber}

theorem turn_supp (p : Rate r) {tc rad : ℝ} (ha : PathSupp tc rad a) :
    PathSupp tc rad (turn p a) :=
  fun t h => ha t fun h' => h (by rw [turn_apply, h', smul_zero])

theorem turn_zero (p : Rate r) {j} (ha : ∀ t, a t j = 0) (t) :
    turn p a t j = 0 := by
  rw [turn_apply, label_smul_apply, ha, mul_zero]

namespace Clip

variable (hp : Clip p R K B)
include hp

theorem back (a : ℝ → r.Fiber) : turn (-p) (turn p a) = a := by
  ext t j
  rw [turn_apply, turn_apply, label_smul_apply, label_smul_apply, ← mul_assoc, mul_comm (spin _ _ _),
    hp.spin_mul, one_mul]

theorem forward (a : ℝ → r.Fiber) : turn p (turn (-p) a) = a := by
  simpa using hp.neg.back a

theorem norm_turn (a : ℝ → r.Fiber) (t) : ‖turn p a t‖ = ‖a t‖ :=
  norm_labels (hp.spin_norm t) _

theorem path (ha : Tpath a) : Tpath (turn p a) :=
  ha.weights hp.spin_diff

theorem lp_turn (ha : Tpath a) : lpNorm (turn p a) 2 volume = lpNorm a 2 volume := by
  simp only [lp_two (hp.path ha).memLp.aestronglyMeasurable, lp_two ha.memLp.aestronglyMeasurable, hp.norm_turn]

theorem lp_deriv (ha : Tpath a) :
    lpNorm (deriv (turn p a)) 2 volume ≤ (B + 1) * Tgraph R a := by
  rw [add_mul]
  refine (lp_mono_mul₂ hp.B0 zero_le_one ha.memLp ha.memLp_deriv ?_).trans
    (add_le_add (mul_le_mul_of_nonneg_left (lpNorm_le_Tgraph ..) hp.B0)
      (mul_le_mul_of_nonneg_left (deriv_le_Tgraph ..) zero_le_one))
  intro t
  rw [turn, ha.deriv_weights hp.spin_diff]
  apply (norm_add_le ..).trans
  refine add_le_add (label_smul_norm hp.B0 ?_ _) (label_smul_norm zero_le_one
    (fun j => (hp.spin_norm t j).le) _)
  intro j
  rw [hp.spin_deriv, norm_mul, norm_mul, hp.spin_norm, norm_neg, r.norm_iSign, one_mul, one_mul]
  exact hp.bound ..

private theorem delta_one {f : ℝ → ℂ} (hf : Tpath f) (j) {h : ℝ} (hh : pathMass R * |h| ≤ 1) :
    lpNorm (tdiff h (fun t => spin p t j * f t)) 2 volume ≤
      ((√2 + K * √3) * √|h|) * T R f := by
  refine (lp_mono_mul₂ zero_le_one (T_nonneg R f) (hf.diff_path h).memLp
    (hp.prim_delta j h).memLp ?_).trans ?_
  · intro t
    apply (norm_sub_le_norm_sub_add_norm_sub _ (spin p (t+h) j * f t) _).trans
    rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, hp.spin_norm, mul_comm _ ‖f t‖]
    exact add_le_add le_rfl (mul_le_mul (eval_le_T R hf t) (hp.spin_lip ..)
      (norm_nonneg _) (T_nonneg ..))
  · rw [one_mul, add_mul, add_mul]
    refine add_le_add ?_ ((mul_le_mul_of_nonneg_left (hp.lp_prim_delta j hh)
      (T_nonneg ..)).trans ?_)
    · rw [← Real.sqrt_mul (by norm_num)]
      exact lp_diff_le_T R hf h
    · rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3), ← mul_assoc K, mul_comm]

theorem delta (ha : Tpath a) {h : ℝ} (hh : pathMass R * |h| ≤ 1) :
    lpNorm (tdiff h (turn p a)) 2 volume ≤ ((√2 + K * √3) * √|h|) * T R a := by
  have hk := hp.K0
  apply le_trans _ (mul_le_mul_of_nonneg_left (T_components R ha) (by positivity))
  rw [← lp_components ((hp.path ha).diff_path h).memLp, ← rss_mul (by positivity)]
  exact rss_mono (fun _ => lpNorm_nonneg) fun j => hp.delta_one (ha.component j) j hh

end Clip

/-- Phase multiplier cost. -/
def fee (K : ℝ) (n : ℕ) : ℝ := √3 * (1 + n * (√2 + K * √3) + 1)

theorem fee_nonneg (hK : 0 ≤ K) (n : ℕ) : 0 ≤ fee K n := by unfold fee; positivity

namespace Clip

variable (hp : Clip p R K B)
include hp

private theorem turn_atom (ha : Tpath a) {n : ℕ} (hn : B + 1 ≤ √(2 ^ n)) :
    T R (turn p a) ≤ fee K n * Tatom R a := by
  have hK := hp.K0
  rcases (show 0 ≤ lpNorm a 2 volume from lpNorm_nonneg).eq_or_lt with hz | hz
  · apply (T_le_atom R (hp.path ha)).trans
    rw [Tatom, hp.lp_turn ha, ← hz, zero_mul, Real.sqrt_zero]
    exact mul_nonneg (fee_nonneg hK _) (Tatom_nonneg ..)
  let h := lpNorm a 2 volume / Tgraph R a
  have hg := hz.trans_le (lpNorm_le_Tgraph R a)
  have hh : 0 < h := div_pos hz hg
  have hR : pathMass R * h ≤ 1 := by
    rw [show h = _ / _ from rfl, ← mul_div_assoc, div_le_one hg]
    rw [Tgraph]; exact le_add_of_nonneg_right lpNorm_nonneg
  have eq : h * Tgraph R a = lpNorm a 2 volume := div_mul_cancel₀ _ hg.ne'
  have atom : Tatom R a = √h * Tgraph R a := by
    rw [Tatom, ← eq, mul_assoc, Real.sqrt_mul hh.le, Real.sqrt_mul_self hg.le]
  refine (T_of_diff R (hp.path ha) hh hR (A := (√2 + K * √3) * Tatom R a) ?_ n).trans ?_
  · intro s hs hs'
    apply (hp.delta ha (show pathMass R * |s| ≤ 1 from by
      rw [abs_of_pos hs]
      exact (mul_le_mul_of_nonneg_left hs' (pathMass_nonneg R)).trans hR)).trans
    rw [abs_of_pos hs, mul_right_comm _ (Tatom R a)]
    exact mul_le_mul_of_nonneg_left (T_le_atom R ha) (by positivity)
  · rw [fee, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [add_mul _ 1, add_mul 1, one_mul, mul_assoc (n : ℝ)]
    refine add_le_add (add_le_add ?_ le_rfl) ?_
    · rw [hp.lp_turn ha, atom, div_le_iff₀ (Real.sqrt_pos.mpr hh), mul_right_comm,
        Real.mul_self_sqrt hh.le, eq]
    · rw [atom, Real.sqrt_div hh.le, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
        mul_assoc, mul_comm (Tgraph R a)]
      exact mul_le_mul_of_nonneg_left ((hp.lp_deriv ha).trans
        (mul_le_mul_of_nonneg_right hn hg.le)) (Real.sqrt_nonneg _)

/-- Phase multiplication, with log loss. -/
theorem turn_bound (ha : Tpath a) {n : ℕ} (hn : B + 1 ≤ √(2 ^ n)) :
    T R (turn p a) ≤ fee K n * T R a := by
  refine T_elim R (fun x => T R (turn p x)) ?_ (fee_nonneg hp.K0 n)
    (fun _ ha => hp.turn_atom ha hn) ha
  intro x y hx hy
  rw [turn_add]
  exact T_add_le R (hp.path hx) (hp.path hy)

end Clip

/-! ## Demodulation -/

def Adapted (p : Rate r) (v : Veil) (R tc : ℝ) : Prop :=
  ∀ t, |t - tc| ≤ 0.0021 * R → p t = v.rate r t

/-- The derivative has a mixed estimate. -/
structure Mixed {r : Rake} (R : ℝ) (b : ℝ → r.Fiber) (E G : ℝ) : Prop where
  path : Tpath b
  E0 : 0 ≤ E
  G0 : 0 ≤ G
  test (f : ℝ → r.Fiber) (hf : Tpath f) :
    ‖∫ t, inner ℂ (f t) (deriv b t)‖ ≤ E * T R f + G / √R * lpNorm f 2 volume

namespace Clip

variable {v : Veil} {tc : ℝ} (hp : Clip p R K B) (had : Adapted p v R tc)
include hp had

theorem transport (ha : Tpath a) (hs : PathSupp tc (0.0021 * R) a) (t) :
    deriv (turn p a) t = (-r.iSign) • turn p (v.equation r a) t := by
  rw [turn_apply, Veil.equation]
  have e : v.rate r t • a t = p t • a t := by
    by_cases h : a t = 0
    · rw [h, smul_zero, smul_zero]
    · rw [had t (hs t h)]
  rw [turn, ha.deriv_weights hp.spin_diff, e]
  ext j
  simp only [PiLp.add_apply, label_smul_apply, hp.spin_deriv, Pi.neg_apply]
  linear_combination spin p t j * deriv a t j * r.iSign_mul j

theorem lp_eqn_le (ha : Tpath a) (hs : PathSupp tc (0.0021 * R) a) :
    lpNorm (v.equation r a) 2 volume ≤ lpNorm (deriv (turn p a)) 2 volume := by
  apply lp_mono (hp.path ha).memLp_deriv
  intro t
  rw [hp.transport had ha hs, norm_labels, hp.norm_turn]
  intro j
  rw [Pi.neg_apply, norm_neg, r.norm_iSign]

theorem mixed (ha : Tpath a) (hs : PathSupp tc (0.0021 * R) a)
    {E G : ℝ} (hE : 0 ≤ E) (hG : 0 ≤ G)
    (test : ∀ f, Tpath f →
      ‖∫ t, inner ℂ (f t) (v.equation r a t)‖ ≤ E * T R f + G / √R * lpNorm f 2 volume)
    {n : ℕ} (hn : B + 1 ≤ √(2 ^ n)) :
    Mixed R (turn p a) (fee K n * E) G where
  path := hp.path ha
  E0 := mul_nonneg (fee_nonneg hp.K0 n) hE
  G0 := hG
  test f hf := by
    let g := turn (-p) (fun t => r.iSign • f t)
    have hs' := hf.labels r.iSign
    have e (t) :
        inner ℂ (f t) (deriv (turn p a) t) = inner ℂ (g t) (v.equation r a t) := by
      rw [hp.transport had ha hs, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [g, RCLike.inner_apply, turn_apply, label_smul_apply, Pi.neg_apply,
        map_mul, r.conj_iSign, hp.spin_neg, starRingEnd_self_apply]
      ring
    simp_rw [e]
    apply (test g (hp.neg.path hs')).trans
    rw [mul_comm (fee K n), mul_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hE) (mul_le_mul_of_nonneg_left ?_
      (by positivity))
    · have h := T_labels R hf zero_le_one fun j => (r.norm_iSign j).le
      rw [one_mul] at h
      exact (hp.neg.turn_bound hs' hn).trans (mul_le_mul_of_nonneg_left h (fee_nonneg hp.K0 n))
    · rw [hp.neg.lp_turn hs']
      exact lp_mono hf.memLp fun t => (norm_labels r.norm_iSign (f t)).le

end Clip

end

attribute [irreducible] turn

/-! ## Path estimate and approximation after demodulation -/

private theorem interp {a y x z : ℝ} (hy : 0 ≤ y)
    (h : a ≤ y + z) (h' : a ≤ x) :
    a ≤ y + √(x * z) := by
  rw [← sub_le_iff_le_add']
  rcases le_total a y with hsmall | hbig
  · exact (sub_nonpos.mpr hsmall).trans (Real.sqrt_nonneg _)
  apply (Real.sqrt_mul_self (sub_nonneg.mpr hbig)).ge.trans
  exact Real.sqrt_le_sqrt (mul_le_mul ((sub_le_self _ hy).trans h') (sub_le_iff_le_add'.mpr h)
    (sub_nonneg.mpr hbig) ((hy.trans hbig).trans h'))

theorem mass_time {R s : ℝ} (hR : R ∈ Set.Ioc 0 1) (hs : s ≤ R) :
    pathMass R * s ≤ 1 := by
  rwa [pathMass_of_small hR.1 hR.2, inv_mul_le_iff₀ hR.1, mul_one]

namespace Mixed

variable {r : Rake} {R E G : ℝ} {b : ℝ → r.Fiber}
  (hm : Mixed R b E G) (hR : R ∈ Set.Ioc 0 1)
include hm hR

theorem delta {s : ℝ} (hs : 0 < s) (hs' : s ≤ R) :
    lpNorm (tdiff s b) 2 volume ≤ E * √3 * √s + G / √R * s := by
  have hg := hm.G0
  have h := lp_diff_of_test R ℂ hm.E0 (show 0 ≤ G / √R by positivity) hm.path.diff
    hm.path.supp.deriv (fun f hf => (hm.test f hf).trans (add_le_add
      (mul_le_mul_of_nonneg_left (T_le_atom R hf) hm.E0) le_rfl))
    (mass_time hR (show |s| ≤ R by rwa [abs_of_pos hs]))
  rwa [abs_of_pos hs, Real.sqrt_mul (by norm_num), ← mul_assoc] at h

theorem delta_bound {s : ℝ} (hs : 0 < s) (hs' : s ≤ R) :
    lpNorm (tdiff s b) 2 volume ≤
      (E * √3 + √(2 * ((lpNorm b 2 volume / √R) * G))) * √s := by
  have he := hm.E0
  apply (interp (by positivity)
    (hm.delta hR hs hs') (lp_diff s hm.path.memLp)).trans
  rw [add_mul, ← Real.sqrt_mul' _ hs.le]
  exact add_le_add le_rfl (Real.sqrt_le_sqrt (le_of_eq (by ring)))

end Mixed

theorem avg_lp {r : Rake} {b : ℝ → r.Fiber} (hb : Tpath b) {h : ℝ} (hh : 0 < h) :
    lpNorm (avg h b) 2 volume ≤ lpNorm b 2 volume := by
  rw [avg, lpNorm_const_smul, coe_nnnorm, norm_inv, Real.norm_of_nonneg hh.le, inv_mul_le_iff₀ hh]
  simpa [abs_of_pos hh] using lp_tbox h hb.continuous hb.supp

theorem avg_zero {r : Rake} {b : ℝ → r.Fiber} (hb : Tpath b) {j} (hj : ∀ t, b t j = 0) (h t) :
    avg h b t j = 0 := by
  let L : r.Fiber →L[ℝ] ℂ := PiLp.proj 2 (fun _ => ℂ) j
  change L (avg h b t) = 0
  rw [avg, Pi.smul_apply, map_smul, tbox_apply, ← L.intervalIntegral_comp_comm
    (hb.continuous.intervalIntegrable ..)]
  have hzero (s) : L (b s) = 0 := hj s
  simp [hzero]

theorem avg_supp {r : Rake} {b : ℝ → r.Fiber} {tc rad rad' h : ℝ}
    (hb : PathSupp tc rad b) (hh : 0 ≤ h) (hle : rad + h ≤ rad') :
    PathSupp tc rad' (avg h b) := by
  intro t
  contrapose!
  intro ht
  have he : ∫ s in t..t+h, b s = ∫ _ in t..t+h, (0 : r.Fiber) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    by_contra! h
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hh)] at hs
    obtain ⟨h1, h2⟩ := abs_le.mp (hb s h)
    exact ht.not_ge (abs_le.mpr (by constructor <;> linarith only [hs.1, hs.2, h1, h2, hle]))
  rw [avg, Pi.smul_apply, tbox_apply, he, intervalIntegral.integral_zero, smul_zero]

/-- The smoothing scale in time. -/
def beat (R u : ℝ) : ℝ := u ^ 2 * R

section

variable {R u : ℝ} (hR : R ∈ Set.Ioc 0 1) (hu : u ∈ Set.Ioc 0 0.01)
include hR hu

theorem beat_pos : 0 < beat R u := mul_pos (sq_pos_of_pos hu.1) hR.1

theorem beat_small : beat R u ≤ 0.0001 * R :=
  mul_le_mul_of_nonneg_right (by
    exact (pow_le_pow_left₀ hu.1.le hu.2 2).trans (by norm_num)) hR.1.le

theorem beat_le : beat R u ≤ R :=
  (beat_small hR hu).trans (mul_le_of_le_one_left hR.1.le (by norm_num))

omit hR in
theorem sqrt_beat : √(beat R u) = u * √R := by
  rw [beat, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu.1.le]

end

namespace Mixed

variable {r : Rake} {R E G : ℝ} {b : ℝ → r.Fiber}
  (hm : Mixed R b E G) (hR : R ∈ Set.Ioc 0 1) {u : ℝ} (hu : u ∈ Set.Ioc 0 0.01)
include hm hR hu

theorem delta_beat {s : ℝ} (hs : 0 < s) (hs' : s ≤ beat R u) :
    lpNorm (tdiff s b) 2 volume ≤ (E * √3 + u * G) * √s := by
  apply (hm.delta hR hs (hs'.trans (beat_le hR hu))).trans
  rw [add_mul]
  refine add_le_add le_rfl ?_
  have h : √s / √R ≤ u := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hR.1), ← sqrt_beat hu]
    exact Real.sqrt_le_sqrt hs'
  calc
    _ = (√s / √R) * G * √s := by
      conv_lhs => rhs; rw [← Real.mul_self_sqrt hs.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hm.G0)
      (Real.sqrt_nonneg _)

theorem error (n : ℕ) :
    T R (b - avg (beat R u) b) ≤ √3 * (n * (E * √3 + u * G) +
      √(beat R u / 2 ^ n) * lpNorm (deriv b) 2 volume) :=
  T_sub_avg_of_diff R hm.path (beat_pos hR hu) (mass_time hR (beat_le hR hu))
    (fun _ => hm.delta_beat hR hu) n

theorem derivative :
    √R * lpNorm (deriv (avg (beat R u) b)) 2 volume ≤ E * √3 / u + G := by
  have hh := beat_pos hR hu
  have hd (c : ℝ) (x : ℝ → r.Fiber) : deriv (c • x) = c • deriv x :=
    funext fun _ => deriv_const_smul_field ..
  rw [avg, hd, lpNorm_const_smul, coe_nnnorm, norm_inv,
    Real.norm_of_nonneg hh.le, tbox_deriv _ hm.path.continuous, mul_left_comm, inv_mul_le_iff₀ hh]
  apply (mul_le_mul_of_nonneg_left (hm.delta_beat hR hu hh le_rfl) (Real.sqrt_nonneg R)).trans
  rw [sqrt_beat hu, beat]
  conv_rhs => lhs; rhs; rw [← Real.mul_self_sqrt hR.1.le]
  apply le_of_eq
  have := hu.1
  field_simp

end Mixed

/-! ## Variant using L¹ -/

section

variable {tc R : ℝ}

/-- Length bound. -/
theorem lp_supp {V : Type} [NormedAddCommGroup V] {a : ℝ → V}
    (hs : PathSupp tc R a) (hR : 0 ≤ R) {A : ℝ} (ha : ∀ t, ‖a t‖ ≤ A) :
    lpNorm a 2 volume ≤ A * √(2 * R) := by
  let s := Set.Icc (tc - R) (tc + R)
  let b := s.indicator fun _ => A
  have hA := (norm_nonneg _).trans (ha 0)
  have hb : MemLp b 2 volume :=
    memLp_indicator_const _ measurableSet_Icc _ (.inr measure_Icc_lt_top.ne)
  have bd (t) : ‖a t‖ ≤ ‖b t‖ := by
    by_cases ht : a t = 0
    · rw [ht, norm_zero]; exact norm_nonneg _
    obtain ⟨h, h'⟩ := abs_le.mp (hs t ht)
    have ht : t ∈ s := by constructor <;> linarith only [h, h']
    simpa [b, ht, Real.norm_of_nonneg hA] using ha t
  apply (lp_mono hb bd).trans
  have e (t) : ‖b t‖ ^ 2 = s.indicator (fun _ => A ^ 2) t := by
    by_cases h : t ∈ s <;> simp [b, h]
  rw [lp_two hb.aestronglyMeasurable]
  simp_rw [e]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
    show tc + R - (tc - R) = 2 * R by ring, max_eq_left (by positivity), smul_eq_mul,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hA, mul_comm]

private theorem quad {x y z : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y * x + z) : x ≤ y + √z := by
  rcases le_total x y with h' | h'
  · exact h'.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  rw [← sub_le_iff_le_add']
  apply (Real.sqrt_mul_self (sub_nonneg.mpr h')).ge.trans
  exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left (sub_le_self _ hy) (sub_nonneg.mpr h')).trans
    (by rwa [sub_mul, ← sq, sub_le_iff_le_add']))

/-- Here the larger part of the error is only tested against the uniform norm. -/
structure SoftMix {r : Rake} (R : ℝ) (a : ℝ → r.Fiber) (A E G : ℝ) : Prop where
  path : Tpath a
  bound (t) : ‖a t‖ ≤ A
  E0 : 0 ≤ E
  test (f : ℝ → r.Fiber) (hf : Tpath f) (L : ℝ) (h : ∀ t, ‖f t‖ ≤ L) :
    ‖∫ t, inner ℂ (f t) (deriv a t)‖ ≤ E * T R f + G * L

variable {r : Rake} {a : ℝ → r.Fiber} {A E G : ℝ}

theorem SoftMix.delta (hm : SoftMix R a A E G)
    (hR : R ∈ Set.Ioc 0 1) {s : ℝ} (hs : 0 < s) (hs' : s ≤ R) :
    lpNorm (tdiff s a) 2 volume ≤ (E * √3 + √(2 * (A * G))) * √s := by
  let b := tdiff s a
  have hb := hm.path.diff_path s
  have he : ∫ t, inner ℂ (b t) (b t) = -∫ t, inner ℂ (tbox (-s) b t) (deriv a t) :=
    transfer_box hb.continuous hb.supp hm.path.diff
      (isBoundedBilinearMap_inner (𝕜 := ℂ)).toContinuousLinearMap s
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at he
  rw [integral_ofReal, ← lp_two_sq hb.memLp.aestronglyMeasurable] at he
  replace he := congrArg norm he
  rw [norm_neg, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)] at he
  have bound (t) : ‖tbox (-s) b t‖ ≤ 2 * A * s := by
    have h (u) : ‖b u‖ ≤ 2 * A :=
      (norm_sub_le ..).trans ((add_le_add (hm.bound _) (hm.bound _)).trans (two_mul A).symm.le)
    simpa [tbox_apply, abs_of_pos hs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := t) (b := t + -s) (fun u _ => h u)
  have hpath := tbox_path (-s) hb.continuous hb.supp
  have hE := hm.E0
  rw [add_mul, ← Real.sqrt_mul' _ hs.le]
  apply quad (by positivity)
  rw [he]
  apply (hm.test _ hpath _ bound).trans
  rw [mul_assoc E, mul_assoc E, ← Real.sqrt_mul' _ hs.le]
  refine add_le_add (mul_le_mul_of_nonneg_left ((T_le_atom R hpath).trans ?_) hE) (le_of_eq (by ring))
  simpa [abs_of_pos hs] using Tatom_box R hb.continuous hb.supp
    (mass_time hR (show |-s| ≤ R by rwa [abs_neg, abs_of_pos hs]))

end

/-! ## The nonstandard scale -/

open Ultra RM

variable [Request] [Design] [Scene]

theorem huge : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨y, hy⟩ := std_zero_iff.mp hx
  price [hy]

theorem floor_pos (k : ℝ) : Ev (0 < m ^ k) :=
  .of_forall (Real.rpow_pos_of_pos m_pos _)

/-- A number of dyadic steps still negligible for our losses, but
which takes us through all fixed powers. -/
def steps : Hy ℕ := ⌈(2 / Real.log 2) * Real.log (m⁻¹) ^ 2⌉₊

theorem steps_faint : ↑steps ≲[faint] 1 := by
  unfold steps
  aprice [huge.log_subpow]

theorem steps_top {x : Hy ℝ} (hx : x ≲[coarse] 1) :
    Ev (|x| ≤ √(2 ^ steps)) := by
  obtain ⟨a, ha, h⟩ := huge.poly_ok_iff.mp (coarse.bound_one.mp hx)
  filter_upwards [h, huge.log a ha, huge.one_lt] with i hi ha hH
  apply (hi.trans (Real.rpow_le_rpow_of_exponent_le hH.le ha.le)).trans
  have hpos := zero_lt_one.trans hH
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hpos,
    Real.log_sqrt (by positivity), Real.log_pow, le_div_iff₀ (by positivity),
    ← div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  unfold steps
  convert Nat.le_ceil ((2 / Real.log 2) * Real.log (m⁻¹) ^ 2) using 1
  ring

attribute [irreducible] steps

theorem steps_upper {x : Hy ℝ} (hx : x ≲[coarse] 1) : Ev (x ≤ √(2 ^ steps)) :=
  (steps_top hx).mono fun h => (le_abs_self _).trans h

theorem steps_tail {x h : Hy ℝ} (hx : x ≲[coarse] 1) (hh : Ev (h ∈ Set.Ioc 0 1))
    (k : ℝ) :
    √(h / 2 ^ steps) * x ≲[faint] m ^ k := by
  have h1 := steps_top (hx.mul_left (huge.same_poly_rpow (.const k)).1)
  refine .of_abs_le ?_
  filter_upwards [h1, hh, floor_pos k] with i h1 hh hk
  rw [Real.inv_rpow m_pos.le, abs_mul, abs_inv, abs_of_pos hk, mul_comm, inv_mul_le_iff₀ hk] at h1
  rw [Real.sqrt_div hh.1.le, div_mul_eq_mul_div, abs_div, abs_of_pos (show 0 < √(2 ^ steps) by
    positivity), div_le_iff₀ (by positivity), abs_of_pos hk,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr hh.2)).trans h1

/-! ## Absorbing the losses -/

abbrev Paths (r : Hy Rake) := [UIdx] → ℝ → r.Fiber

variable {r : Hy Rake} {R tc A E G : Hy ℝ} {a : Paths r}

theorem diff_budget (ha : Ev (Tpath a)) (hR : Ev (R ∈ Set.Ioc 0 1))
    (hn : Ev (0 ≤ E ∧ 0 ≤ G ∧ 0 ≤ A))
    (hlp : lpNorm a 2 volume / √R ≲[faint] A)
    (hd : lpNorm (deriv a) 2 volume ≲[coarse] 1)
    {e g : Hy ℝ} (he : e ≲[faint] E) (hg : g ≲[faint] G)
    (hf : Ev (∀ s : ℝ, 0 < s → s ≤ R →
      lpNorm (tdiff s a) 2 volume ≤ (e * √3 + √(2 * (A * g))) * √s))
    (k : ℝ) :
    T R a ≲[faint] E + √(A * G) + A + m ^ k := by
  have est : T R a ≲[faint] √3 * (lpNorm a 2 volume / √R +
      steps * (e * √3 + √(2 * (A * g))) +
      √(R / 2 ^ steps) * lpNorm (deriv a) 2 volume) := by
    refine .of_le (.of_forall (T_nonneg ..)) ?_
    filter_upwards [ha, hR, hf] with i hai hRi hfi
    exact T_of_diff R hai hRi.1 (mass_time hRi le_rfl) hfi steps
  apply est.trans
  aprice [hn, he, hg, hlp, floor_pos k, steps_faint, steps_tail hd hR k]

omit [Request] [Design] [Scene] in
theorem uniform_le (b : Budget) {α : Hy Type} [∀ [UIdx], Nonempty α]
    (p : [UIdx] → α → Prop) (f g : [UIdx] → α → ℝ)
    (nn : Ev (∀ x, p x → 0 ≤ g x))
    (h : ∀ x : ([UIdx] → α), Ev (p x) → f x ≲[b] g x) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 < C) ∧ Ev (∀ x, p x → f x ≤ C * g x) := by
  obtain ⟨C, hC, hp, hb⟩ := b.uniform p f g h
  refine ⟨C, b.bound_one.mpr hC, hp, ?_⟩
  filter_upwards [nn, hb] with i nn hb
  intro x hx
  exact (le_abs_self _).trans (by simpa [abs_of_nonneg (nn x hx)] using hb x hx)

/--
Free variant of the recovery estimate. Test the derivative with a
mixture of T and uniform norms.
-/
theorem soft_bound
    (hR : Ev (R ∈ Set.Ioc 0 1))
    (ha : Ev (Tpath a)) (hs : Ev (PathSupp tc R a))
    (hd : lpNorm (deriv a) 2 volume ≲[coarse] 1)
    (hA : Ev (∀ t, ‖a t‖ ≤ A)) (hn : Ev (0 ≤ E ∧ 0 ≤ G))
    (test : ∀ f : Paths r, Ev (Tpath f) → ∀ L : Hy ℝ, Ev (∀ t, ‖f t‖ ≤ L) →
      ‖∫ t, inner ℂ (f t) (deriv a t)‖ ≲[faint] E * T R f + G * L)
    (k : ℝ) :
    T R a ≲[faint] E + √(A * G) + A + m ^ k := by
  let P : [UIdx] → (ℝ → r.Fiber) × ℝ → Prop := fun f =>
    Tpath f.1 ∧ ∀ t, ‖f.1 t‖ ≤ f.2
  obtain ⟨C, hC, hp, h⟩ := uniform_le faint P (fun f => ‖∫ t, inner ℂ (f.1 t) (deriv a t)‖)
    (fun f => E * T R f.1 + G * f.2)
    (hn.mono fun h f hf => add_nonneg (mul_nonneg h.1 (T_nonneg ..))
      (mul_nonneg h.2 ((norm_nonneg _).trans (hf.2 0))))
    (fun f hf => test f.1 (hf.mono fun h => h.1) f.2 (hf.mono fun h => h.2))
  have hm : Ev (SoftMix R a A (C * E) (C * G)) := by
    filter_upwards [ha, hA, hn, hp, h] with i ha hA hn hp h
    refine ⟨ha, hA, mul_nonneg hp.le hn.1, fun f hf L hL => ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add]
    exact h (f, L) ⟨hf, hL⟩
  refine diff_budget ha hR ?_ ?_ hd (hC.mul_left .rfl) (hC.mul_left .rfl) ?_ k
  · filter_upwards [hn, hA] with i h b using ⟨h.1, h.2, (norm_nonneg _).trans (b 0)⟩
  · apply Budget.Bound.trans _ (show A * √2 ≲[faint] A from .mul_right .rfl (.const _))
    refine .of_le (.of_forall (div_nonneg lpNorm_nonneg (Real.sqrt_nonneg _))) ?_
    filter_upwards [hR, hs, hA] with i hR hs hA
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hR.1), mul_assoc, ← Real.sqrt_mul (by norm_num)]
    exact lp_supp hs hR.1.le hA
  · filter_upwards [hm, hR] with i hm hR using fun _ => hm.delta hR

/-- Hypothesis of an available clipped rate. -/
structure Tone (v : Hy Veil) (r : Hy Rake) (R tc L : Hy ℝ)
    (p : [UIdx] → Rate r) (K B : Hy ℝ) : Prop where
  radius : Ev (R ∈ Set.Ioc 0 1)
  large : Ev (1 ≤ L)
  clip : Ev (Clip p R K B)
  adapted : Ev (Adapted p v R tc)
  cost : K ≲[faint] L
  poly : B ≲[coarse] 1

def Toneable (v : Hy Veil) (r : Hy Rake) (R tc L : Hy ℝ) : Prop :=
  ∃ p : ([UIdx] → Rate r), ∃ K B : Hy ℝ, Tone v r R tc L p K B

variable {v : Hy Veil} {L : Hy ℝ}

namespace Tone

variable {p : [UIdx] → Rate r} {K B : Hy ℝ}
  (h : Tone v r R tc L p K B)
include h

theorem cost_fee : fee K steps ≲[faint] L := by
  unfold fee
  aprice [h.cost, h.large, steps_faint]

theorem top : Ev (B + 1 ≤ √(2 ^ steps)) :=
  steps_upper (h.poly.add .rfl)

/-- Recover T in the original variables. -/
theorem return_bound (ha : Ev (Tpath a)) :
    T R (turn (-p) a) ≲[faint] L * T R a := by
  apply Budget.Bound.trans _ (h.cost_fee.mul .rfl)
  refine .of_le (.of_forall (T_nonneg ..)) ?_
  filter_upwards [ha, h.clip, h.top] with i ha hp ht using hp.neg.turn_bound ha ht

variable (ha : PhaseInput v r R tc E G a)
include ha

theorem deriv_poly : lpNorm (deriv (turn p a)) 2 volume ≲[coarse] 1 := by
  apply Budget.Bound.trans _ ((h.poly.add .rfl).mul_left ha.graph)
  refine .of_le (.of_forall lpNorm_nonneg) ?_
  filter_upwards [ha.path, h.clip] with i ha hp using hp.lp_deriv ha

theorem mixed :
    ∃ e g : Hy ℝ, e ≲[faint] L * E ∧ g ≲[faint] G ∧
      Ev (Mixed R (turn p a) e g) := by
  obtain ⟨C, hC, hpos, hb⟩ := uniform_le faint Tpath
    (fun f => ‖∫ t, inner ℂ (f t) (v.equation r a t)‖)
    (fun f => E * T R f + G / √R * lpNorm f 2 volume)
    (ha.nonneg.mono fun hn f _ => add_nonneg (mul_nonneg hn.1 (T_nonneg ..))
      (mul_nonneg (div_nonneg hn.2 (Real.sqrt_nonneg _)) lpNorm_nonneg)) ha.test
  refine ⟨fee K steps * (C * E), C * G, h.cost_fee.mul (hC.mul_left .rfl),
    hC.mul_left .rfl, ?_⟩
  filter_upwards [ha.path, ha.supp, ha.nonneg, h.radius, h.clip, h.adapted, h.top, hpos, hb]
    with i ha hs hn hR hp had ht hpos hb
  refine hp.mixed had ha ?_ (mul_nonneg hpos.le hn.1) (mul_nonneg hpos.le hn.2) ?_ ht
  · exact fun t ht => (hs t ht).trans (mul_le_mul_of_nonneg_right (by norm_num) hR.1.le)
  · intro f hf
    rw [mul_div_assoc C, mul_assoc, mul_assoc, ← mul_add]
    exact hb f hf

end Tone

theorem phase_bound (hp : Toneable v r R tc L) (ha : PhaseInput v r R tc E G a) (k : ℝ) :
    let A : Hy ℝ := lpNorm a 2 volume / √R
    T R a ≲[faint] L * (L * E + √(A * G) + A + m ^ k) := by
  obtain ⟨p, _, _, h⟩ := hp
  obtain ⟨e, g, he, hg, hm⟩ := h.mixed ha
  have hb : Ev (Tpath (turn p a)) := hm.mono fun hi => hi.path
  have ht : T R a ≲[faint] L * T R (turn p a) := by
    apply Budget.Bound.trans _ (h.return_bound hb)
    apply Budget.Bound.of_ev_eq
    filter_upwards [h.clip] with i hi using by rw [hi.back]
  refine ht.trans (.mul .rfl (diff_budget hb h.radius ?_ ?_ (h.deriv_poly ha) he hg ?_ k))
  · filter_upwards [h.large, ha.nonneg] with i hL hn
    exact ⟨mul_nonneg (zero_le_one.trans hL) hn.1, hn.2,
      div_nonneg lpNorm_nonneg (Real.sqrt_nonneg _)⟩
  · apply Budget.Bound.of_ev_eq
    filter_upwards [h.clip, ha.path] with i hi ha using by rw [hi.lp_turn ha]
  · filter_upwards [h.clip, ha.path, hm, h.radius] with i hi ha hm hR
    intro s hs hs'
    rw [← hi.lp_turn ha]
    exact hm.delta_bound hR hs hs'

variable {u : Hy ℝ}

theorem error_budget (hR : Ev (R ∈ Set.Ioc 0 1)) (hu : Ev (u ∈ Set.Ioc 0 0.01))
    (hd : lpNorm (deriv a) 2 volume ≲[coarse] 1)
    (hn : Ev (0 ≤ E ∧ 0 ≤ G))
    {e g : Hy ℝ} (he : e ≲[faint] E) (hg : g ≲[faint] G)
    (hm : Ev (Mixed R a e g)) (k : ℝ) :
    T R (a - avg (beat R u) a) ≲[faint] E + u * G + m ^ k := by
  have est : T R (a - avg (beat R u) a) ≲[faint] √3 * (steps * (e * √3 + u * g) +
      √(beat R u / 2 ^ steps) * lpNorm (deriv a) 2 volume) := by
    refine .of_le (.of_forall (T_nonneg ..)) ?_
    filter_upwards [hR, hu, hm] with i hR hu hm using hm.error hR hu steps
  have hh : Ev (beat R u ∈ Set.Ioc 0 1) := by
    filter_upwards [hR, hu] with i hR hu using ⟨beat_pos hR hu, (beat_le hR hu).trans hR.2⟩
  have up : Ev (0 < u) := hu.mono fun h => h.1
  apply est.trans
  aprice [hn, up, floor_pos k, he, hg, steps_faint, steps_tail hd hh k]

theorem phase_approx (hp : Toneable v r R tc L) (ha : PhaseInput v r R tc E G a)
    (hu : Ev (u ∈ Set.Ioc 0 0.01)) :
    ∃ z : Paths r, PhaseApprox v r R tc L E G u a z := by
  obtain ⟨p, _, _, h⟩ := hp
  obtain ⟨e, g, he, hg, hm⟩ := h.mixed ha
  let b : Paths r := turn p a
  let d : Paths r := avg (beat R u) b
  let z : Paths r := turn (-p) d
  have hb : Ev (Tpath b) := hm.mono fun hi => hi.path
  have hd : Ev (Tpath d) := hb.mono fun hi => avgPath hi
  have hz : Ev (Tpath z) := by
    filter_upwards [hd, h.clip] with i hd hp using hp.neg.path hd
  have hs : Ev (PathSupp tc (0.0021 * R) z) := by
    filter_upwards [ha.supp, h.radius, hu] with i hs hR hu
    exact turn_supp _ (avg_supp (turn_supp _ hs) (beat_pos hR hu).le
      (by linarith only [beat_small hR hu]))
  have hn : Ev (0 ≤ L * E ∧ 0 ≤ G) := by
    filter_upwards [h.large, ha.nonneg] with i hL hn
    exact ⟨mul_nonneg (zero_le_one.trans hL) hn.1, hn.2⟩
  refine ⟨z, hz, hs, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hb] with i hb
    intro j hj
    exact turn_zero _ (avg_zero hb (turn_zero _ hj) _)
  · filter_upwards [hb, hd, ha.path, h.clip, h.radius, hu] with i hb hd ha hp hR hu
    exact (hp.neg.lp_turn hd).le.trans ((avg_lp hb (beat_pos hR hu)).trans (hp.lp_turn ha).le)
  · have est : √R * lpNorm (v.equation r z) 2 volume ≲[faint] e * √3 / u + g := by
      refine .of_le (.of_forall (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)) ?_
      filter_upwards [hz, hs, h.clip, h.adapted, hm, h.radius, hu] with i hz hs hp had hm hR hu
      apply (mul_le_mul_of_nonneg_left (hp.lp_eqn_le had hz hs) (Real.sqrt_nonneg _)).trans
      rw [show turn p z = d from hp.forward _]
      exact hm.derivative hR hu
    have up : Ev (0 < u) := hu.mono fun h => h.1
    apply est.trans
    aprice [up, hn, he, hg]
  · intro k
    have hbd : Ev (Tpath (b - d)) := by
      filter_upwards [hb, hd] with i hb hd using hb.sub hd
    have est : T R (a - z) ≲[faint] L * T R (b - d) := by
      apply Budget.Bound.trans _ (h.return_bound hbd)
      apply Budget.Bound.of_ev_eq
      filter_upwards [h.clip] with i hi
      rw [turn_sub, show turn (-p) b = a from hi.back _]
    exact est.trans (.mul .rfl (error_budget h.radius hu (h.deriv_poly ha) hn he hg hm k))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path
