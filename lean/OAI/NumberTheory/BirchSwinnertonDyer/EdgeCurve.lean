module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Attach
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Count
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Prime sums at the edge

To isolate the prime-square contribution, we subtract twice the logarithm
of zeta from the logarithm of the Rankin–Selberg L-function and control
the remaining Euler terms by normal convergence. The 3-4-1 positivity
argument gives nonvanishing along the edge after pole removal.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.P6.TwistMoment.Setup

open Filter Set
open scoped Topology Real Complex ComplexOrder Classical

section

variable (s : Setup)

/-- Uniform bound by a power, in a right half plane. -/
def Clip (f : Nat.Primes → ℂ → ℂ) (t : ℝ) : Prop :=
  ∃ C, ∀ p z, 0.6 < z.re → Tab (f p z) (C + t * ht (pp p))

variable {f g : Nat.Primes → ℂ → ℂ} {t u : ℝ}

lemma Clip.mono (h : Clip f t) (e : t ≤ u) : Clip f u :=
  let ⟨_,h⟩ := h
  ⟨_, fun p z hz => (h p z hz).mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right e (ht_nonneg _)))⟩

lemma Clip.mul (hf : Clip f t) (hg : Clip g u) : Clip (fun p z => f p z * g p z) (t+u) :=
  let ⟨C,h⟩ := hf
  let ⟨C',k⟩ := hg
  ⟨C+C', fun p z hz => ((h p z hz).mul (k p z hz)).mono (by linarith)⟩

lemma Clip.add (hf : Clip f t) (hg : Clip g t) : Clip (fun p z => f p z + g p z) t := by
  obtain ⟨C,h⟩ := hf
  obtain ⟨D,k⟩ := hg
  refine ⟨Real.log 2 + max C D, fun p z hz => ?_⟩
  rw [add_assoc]
  exact ((h p z hz).mono (by linarith [le_max_left C D])).add
    ((k p z hz).mono (by linarith [le_max_right C D]))

lemma Clip.sub (hf : Clip f t) (hg : Clip g t) : Clip (fun p z => f p z - g p z) t := by
  simp only [sub_eq_add_neg]
  obtain ⟨D,k⟩ := hg
  exact hf.add ⟨D, fun p z hz => (k p z hz).neg⟩

lemma clip_const (a : ℂ) : Clip (fun _ _ => a) 0 :=
  ⟨‖a‖, fun _ _ _ => by rw [zero_mul,add_zero]; exact tab_self _⟩

lemma step_clip : Clip (fun p z => step z (pp p)) (-0.6) :=
  ⟨0, fun p z hz => (step_tab ..).mono (by
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hz.le) (ht_nonneg _))⟩

lemma clear_clip : Clip (fun p _ => s.clear p) 0 :=
  ⟨0, fun p _ _ => by
    rw [zero_mul,add_zero]
    apply tab_unit
    unfold clear
    beta_reduce
    split <;> simp⟩

lemma clear_step_clip : Clip (fun p z => s.clear p * step z (pp p)) (-0.6) :=
  (s.clear_clip.mul step_clip).mono (by norm_num)

lemma Q_clip : Clip (fun p z => s.Qloc p z - 1) (-0.6) := by
  refine ⟨7,fun p z hz => ?_⟩
  apply (s.Q_bound p (by linarith)).trans
  rw [Real.exp_add,step_re]
  exact mul_le_mul (le_fee _) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hz.le) (ht_nonneg _))) (by positivity) (by positivity)

lemma Q_clip_zero : Clip s.Qloc 0 := by
  simpa using (s.Q_clip.mono (by norm_num : (-0.6:ℝ) ≤ 0)).add (clip_const 1)

lemma normalProd (ht' : t < -1) (hf : Clip (fun p z => f p z - 1) t)
    (hd : ∀ p z, 0.6 < z.re → DifferentiableAt ℂ (f p) z) (hpos : ∀ p, 0 < f p 1) :
    let F z := ∏' p, f p z
    0 < F 1 ∧ ∃ C, ∀ z, 0.6 < z.re →
      HasProd (fun p => f p z) (F z) ∧ DifferentiableAt ℂ F z ∧ Tab (F z) C := by
  intro F
  let U := {z : ℂ | 0.6 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨C,hC⟩ := hf
  have hu := ((pays_ht t ht').comp pp pp_inj).const_add C
  have h := hu.normal hU hC hd
  have h1 : (1:ℂ) ∈ U := by unfold U; norm_num
  exact ⟨hu.prod_pos (h 1 h1).1 (fun p => hC p 1 h1) hpos, _, h⟩

end

/-! ## Continuation by continuing the derivative -/

lemma extendEdge {f g : ℂ → ℂ} (hf : ∀ z : ℂ, 0 < z.re → HasDerivAt f (g z) z)
    (hg : AnalyticOnNhd ℂ g {z | 0 ≤ z.re}) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 ≤ z.re} ∧ EqOn F f {z | 0 < z.re} := by
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hcl : closure U = {z | 0 ≤ z.re} := _root_.Complex.closure_setOfPred_lt_re 0
  have agree {V : Set ℂ} {u v : ℂ → ℂ} (ho : IsOpen V) (hc : Convex ℝ V)
      (hu : ∀ z ∈ V, HasDerivAt u (g z) z) (hv : ∀ z ∈ V, HasDerivAt v (g z) z) {x : ℂ}
      (hx : x ∈ V) (he : u x = v x) : EqOn u v V :=
    ho.eqOn_of_deriv_eq hc.isPreconnected
      (fun z hz => (hu z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hu z hz).deriv.trans (hv z hz).deriv.symm) hx he
  let Z := {z : ℂ // 0 ≤ z.re}
  have patch (z : Z) : ∃ r, ∃ h : ℂ → ℂ, 0 < r ∧
      (∀ x ∈ Metric.ball z.val r, HasDerivAt h (g x) x) ∧ EqOn h f (Metric.ball z.val r ∩ U) := by
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hg z.val z.prop).eventually_analyticAt
    have hz : z.val ∈ closure U := hcl ▸ z.prop
    obtain ⟨x,hx⟩ := mem_closure_iff.mp hz _ Metric.isOpen_ball (Metric.mem_ball_self hr)
    have hd : DifferentiableOn ℂ g (Metric.ball z.val r) :=
      fun x hx' => (h hx').differentiableAt.differentiableWithinAt
    obtain ⟨u,he,hu⟩ := hd.isExactOn_ball.with_val_at x (f x)
    exact ⟨r,u,hr,hu, agree (Metric.isOpen_ball.inter hU)
      ((convex_ball ..).inter (convex_halfSpace_re_gt _))
      (fun y hy => hu y hy.1) (fun y hy => hf y hy.2) hx he⟩
  choose r h hr hd he using patch
  let B z := Metric.ball z.val (r z)
  let F x := if p : ∃ z, x ∈ B z then h p.choose x else 0
  have eq z : EqOn F (h z) (B z) := by
    intro x hx
    have p : ∃ z, x ∈ B z := ⟨z,hx⟩
    rw [show F x = h p.choose x from _root_.dite_eq_left p]
    let y : ℂ := ⟨max 0 x.re,x.im⟩
    have hy (w : Z) (hw : x ∈ B w) : y ∈ B w := by
      apply Metric.mem_ball.mpr
      refine lt_of_le_of_lt ?_ (Metric.mem_ball.mp hw)
      apply le_of_sq_le_sq _ dist_nonneg
      simp only [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, y,
        Complex.sub_re, Complex.sub_im]
      rcases le_total 0 x.re with hx'|hx'
      · rw [max_eq_right hx']
      · rw [max_eq_left hx']; nlinarith [w.prop]
    have ho : IsOpen (B p.choose ∩ B z) := Metric.isOpen_ball.inter Metric.isOpen_ball
    obtain ⟨a,ha,ha'⟩ := mem_closure_iff.mp (show y ∈ closure U by rw [hcl]; exact le_max_left 0 x.re)
      _ ho ⟨hy _ p.choose_spec, hy _ hx⟩
    exact agree ho ((convex_ball ..).inter (convex_ball ..))
      (fun t ht => hd _ _ ht.1) (fun t ht => hd _ _ ht.2) ha
      ((he _ ⟨ha.1,ha'⟩).trans (he _ ⟨ha.2,ha'⟩).symm) ⟨p.choose_spec,hx⟩
  refine ⟨F,fun x hx => ?_,fun x hx => ?_⟩
  · let z : Z := ⟨x,hx⟩
    have d : DifferentiableOn ℂ (h z) (B z) :=
      fun y hy => (hd z y hy).differentiableAt.differentiableWithinAt
    exact (d.congr (eq z)).analyticAt (Metric.ball_mem_nhds _ (hr z))
  · let z : Z := ⟨x,(show 0 < x.re from hx).le⟩
    have h0 : x ∈ B z := Metric.mem_ball_self (hr z)
    exact (eq z h0).trans (he z ⟨h0,hx⟩)


/-- A nonnegative prime sequence with an Euler product having prescribed linear
term, such that the product continues to the closed edge with a simple pole. -/
structure EdgeData where
  b : Nat.Primes → ℂ
  nonneg : ∀ p, 0 ≤ b p
  growth : ∀ e : ℝ, 0 < e → Clip (fun p _ => b p) e
  P : Nat.Primes → ℂ → ℂ
  P_pos : ∀ p, 0 < P p 1
  P_diff : ∀ p z, 0.6 < z.re → DifferentiableAt ℂ (P p) z
  P_clip : Clip (fun p z => P p z - (1 - b p * step z (pp p))) (-1.19)
  P_ne : ∀ p z, 1 < z.re → P p z ≠ 0
  F : ℂ → ℂ
  F_ne : F 1 ≠ 0
  F_diff : ∀ z, 0.6 < z.re → DifferentiableAt ℂ F z
  F_prod : ∀ z, 1 < z.re → HasProd (fun p => (P p z)⁻¹) (F z / (z-1))

namespace EdgeData

variable (e : EdgeData) {z : ℂ}

def x (p) (z : ℂ) := e.b p * step z (pp p)

def tail (p) (z : ℂ) := e.P p z * cexp (e.x p z)


lemma tail_clip : Clip (fun p z => e.tail p z - 1) (-1.19) := by
  have hx : Clip e.x (-0.595) :=
    ((e.growth 0.005 (by norm_num)).mul step_clip).mono (by norm_num)
  obtain ⟨C,hC⟩ := hx.mono (u := 0) (by norm_num)
  simp only [Tab,zero_mul,add_zero] at hC
  have h : Clip (fun p z => cexp (-e.x p z) - (1 - e.x p z)) (-1.19) := by
    obtain ⟨D,hD⟩ := hx.mul hx
    refine ⟨rexp C + D, fun p z hz => ?_⟩
    specialize hD p z hz
    simp only [Tab,norm_mul] at hD
    simp only [Tab,add_assoc,Real.exp_add]
    have ts := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (-e.x p z) 2
    norm_num [Finset.sum_range_succ] at ts
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b := ‖e.x p z‖ * ‖e.x p z‖) ?_ (Real.exp_pos (rexp C)).le)
    · rcases le_total ‖e.x p z‖ 1 with h1|h1
      · rw [sub_eq_add_neg 1,← sub_sub]
        refine (Complex.norm_exp_sub_one_sub_id_le (by rwa [norm_neg])).trans ?_
        rw [norm_neg,sq]
        exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
      · exact ts.trans ((sub_le_self _ (by positivity)).trans
          ((Real.exp_le_exp.mpr (hC _ _ hz)).trans
            (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h1 h1))))
    · norm_num at *
      rw [← Real.exp_add]
      exact hD
  have d : Clip (fun p z => e.P p z - cexp (-e.x p z)) (-1.19) := by
    simpa only [x, sub_sub_sub_cancel_right] using e.P_clip.sub h
  have f : Clip (fun p z => cexp (e.x p z)) 0 := by
    refine ⟨rexp C,fun p z hz => ?_⟩
    simp only [zero_mul,add_zero]
    exact (tab_exp _).mono ((Complex.re_le_norm _).trans (hC _ _ hz))
  simpa [sub_mul,← Complex.exp_add, tail] using d.mul f

def series (z : ℂ) := ∑' p, e.x p (1+z)

lemma series_right (hz : 0 < z.re) :
    HasSum (fun p => e.x p (1+z)) (e.series z) ∧ DifferentiableAt ℂ e.series z := by
  obtain ⟨C,hC⟩ := e.growth (z.re/4) (by positivity)
  have d := ((pays_ht (-1-z.re/4) (by linarith)).comp pp pp_inj).const_add C
  have h (w : ℂ) (hw : z.re/2 < w.re) (p) :
      Tab (e.x p (1+w)) (C+(-1-z.re/4)*ht (pp p)) :=
    ((hC p 1 (by norm_num)).mul (step_tab ..)).mono (by
      simp only [Complex.add_re, Complex.one_re]
      nlinarith [ht_nonneg (pp p)])
  have hz' : z.re/2 < z.re := by linarith
  refine ⟨(d.summable (h z hz')).hasSum, d.diff ?_⟩
  filter_upwards [eventually_re hz'] with w hw p
  exact ⟨by unfold x step; fun_prop, h w hw p⟩

lemma continue_exp :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | 0 ≤ z.re} ∧ G 0 ≠ 0 ∧
      ∀ z : ℂ, 0 < z.re → G z = z * cexp (e.series z) := by
  have dt p z (hz : 0.6 < z.re) : DifferentiableAt ℂ (e.tail p) z :=
    (e.P_diff p z hz).mul (by unfold x step; fun_prop)
  have pt p : 0 < e.tail p 1 := by
    refine mul_pos (e.P_pos p) ?_
    have hp : 0 ≤ e.x p 1 := mul_nonneg (e.nonneg p) (by simpa using (step_pos 1 (pp p)).le)
    simp [Complex.lt_def, Complex.exp_re, Complex.exp_im, (Complex.nonneg_iff.mp hp).2.symm,
      Real.exp_pos]
  let T z := ∏' p, e.tail p z
  obtain ⟨pos,C,hC⟩ := normalProd (by norm_num) e.tail_clip dt pt
  refine ⟨fun z => e.F (1+z) * T (1+z), ?_, ?_, fun z hz => ?_⟩
  · have d : DifferentiableOn ℂ (e.F * T) {z | 0.6 < z.re} :=
      fun z hz => ((e.F_diff _ hz).mul (hC _ hz).2.1).differentiableWithinAt
    intro z (hz : 0 ≤ z.re)
    exact (d.analyticAt (eventually_re (show 0.6 < (1+z).re by simp; linarith))).comp
      (analyticAt_const.add analyticAt_id)
  · simpa using mul_ne_zero e.F_ne pos.ne'
  · have hz' : 1 < (1+z).re := by simp; linarith
    have h : cexp (e.series z) = e.F (1+z) / (1+z-1) * T (1+z) :=
      (e.series_right hz).1.cexp.unique
        (((e.F_prod _ hz').mul (hC _ (by linarith)).1).congr_fun fun p =>
          (inv_mul_cancel_left₀ (e.P_ne p _ hz') _).symm)
    have nz : z ≠ 0 := by rintro rfl; norm_num at hz
    rw [h,add_sub_cancel_left]
    field_simp

lemma ratio (hz : z.re = 0) (t : ℝ) (ht' : 0 < t) :
    1 ≤ ‖cexp (e.series t)^3 * cexp (e.series (z+t))^4 * cexp (e.series (2*z+t))‖ := by
  have ht0 : 0 < (t:ℂ).re := ht'
  have ht1 : 0 < (z+t).re := by simp [hz,ht']
  have ht2 : 0 < (2*z+t).re := by simp [hz,ht']
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
    Complex.norm_exp, Real.one_le_exp_iff]
  refine hasSum_le (fun p => ?_) hasSum_zero (Complex.hasSum_re ((((e.series_right ht0).1.mul_left _).add
    ((e.series_right ht1).1.mul_left _)).add (e.series_right ht2).1))
  obtain ⟨hp,hp'⟩ := Complex.nonneg_iff.mp (e.nonneg p)
  let a := z.im * ht (pp p)
  let b := (e.b p).re * rexp (-(1+t)*ht (pp p))
  have hb : 0 ≤ b := mul_nonneg hp (Real.exp_pos _).le
  convert! mul_nonneg hb (show 0 ≤ 2*(1+Real.cos a)^2 by positivity) using 1
  unfold b a x step
  simp [Complex.mul_re, Complex.exp_re, hp'.symm,hz, mul_assoc, Real.cos_two_mul]
  ring

lemma axis_ne {G : ℂ → ℂ} (hg : AnalyticOnNhd ℂ G {z | 0 ≤ z.re}) (hg0 : G 0 ≠ 0)
    (hg' : ∀ z : ℂ, 0 < z.re → G z = z * cexp (e.series z)) (hz : 0 ≤ z.re) : G z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl|nz
  · exact hg0
  rcases hz.lt_or_eq with h|h
  · rw [hg' z h]; exact mul_ne_zero nz (Complex.exp_ne_zero _)
  intro he
  have i : Tendsto Complex.ofReal (𝓝[>] 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousAt (x := 0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have i' : Tendsto Complex.ofReal (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨i, eventually_mem_nhdsWithin.mono fun t ht =>
      Complex.ofReal_ne_zero.mpr (ne_of_gt ht)⟩
  have t1 : Tendsto (fun t : ℝ => z+t) (𝓝[>] 0) (𝓝 z) := by simpa using i.const_add z
  have t2 : Tendsto (fun t : ℝ => 2*z+t) (𝓝[>] 0) (𝓝 (2*z)) := by simpa using i.const_add (2*z)
  have g0 := (hg 0 (by simp)).continuousAt.tendsto.comp i
  have g1 := (hg z hz).differentiableAt.hasDerivAt.tendsto_slope_zero.comp i'
  have g2 := (hg (2*z) (by simp [h.symm])).continuousAt.tendsto.comp t2
  have pos : 0 < ‖z^4 * (2*z)‖ := norm_pos_iff.mpr (by simp [nz])
  apply pos.not_ge
  have high := (i.mul (((g0.pow 3).mul (g1.pow 4)).mul g2)).norm
  rw [zero_mul,norm_zero] at high
  refine le_of_tendsto_of_tendsto ((t1.pow 4).mul t2).norm high ?_
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply,smul_eq_mul,he,sub_zero]
  refine (le_mul_of_one_le_right (norm_nonneg _) (e.ratio h.symm t ht)).trans (le_of_eq ?_)
  rw [← norm_mul, hg' (z+t) (by simp [h.symm,ht]),hg' (2*z+t) (by simp [h.symm,ht]),hg' t ht]
  congr 1
  have nt : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  generalize z+↑t = u
  generalize 2*z+↑t = v
  field_simp

lemma prime_sum :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | 0 ≤ z.re} ∧
      ∀ z : ℂ, 0 < z.re → HasSum (fun p => e.b p * step (1+z) (pp p)) (H z - Complex.log z) := by
  obtain ⟨G,g,g0,g'⟩ := e.continue_exp
  let f z := Complex.log z + e.series z
  have df (z : ℂ) (hz : 0 < z.re) : HasDerivAt f (deriv G z / G z) z := by
    have d : DifferentiableAt ℂ f z :=
      (differentiableAt_id.clog (Or.inl hz)).add (e.series_right hz).2
    have he : G =ᶠ[𝓝 z] fun w => cexp (f w) := by
      filter_upwards [eventually_re hz] with w hw
      have nw : w ≠ 0 := by rintro rfl; norm_num at hw
      unfold f
      rw [g' w hw, Complex.exp_add,Complex.exp_log nw]
    rw [(d.hasDerivAt.cexp.congr_of_eventuallyEq he).deriv,he.self_of_nhds]
    simpa [Complex.exp_ne_zero] using d.hasDerivAt
  obtain ⟨H,h,h'⟩ := extendEdge df (g.deriv.div g (fun _ hz => e.axis_ne g g0 g' hz))
  refine ⟨H,h,fun z hz => ?_⟩
  rw [h' hz]
  unfold f
  rw [add_sub_cancel_left]
  exact (e.series_right hz).1

end EdgeData

/-! ## Two applications -/

def zetaEdge : EdgeData where
  b _ := 1
  nonneg _ := zero_le_one
  growth _ h := (clip_const 1).mono h.le
  P p z := 1 - step z (pp p)
  P_pos := step_one_sub
  P_diff _ _ _ := by unfold step; fun_prop
  P_clip := by
    refine ⟨0, fun p z hz => ?_⟩
    simp [Tab, (Real.exp_pos _).le]
  P_ne p _ h := step_sub_ne p (by linarith)
  F := P1.BRS.reg
  F_ne := by simp [reg_one]
  F_diff _ h := (P1.BRS.reg_an (by linarith)).differentiableAt
  F_prod z h := by
    have n : z ≠ 1 := ne_of_apply_ne Complex.re h.ne'
    rw [P1.BRS.reg_eq n, mul_div_cancel_left₀ _ (sub_ne_zero.mpr n)]
    exact zeta_prod h


variable (s : Setup)

def squareEdge : EdgeData where
  b p := s.L (pp p)^2
  nonneg p := s.L_sq_nn _
  growth e h := by
    obtain ⟨C,hC⟩ := s.growth (e/2) (by positivity)
    refine ⟨C+C, fun p z hz => ?_⟩
    simp only [sq]
    exact ((hC _).mul (hC _)).mono (by linarith)
  P := s.Rloc
  P_pos := s.Rloc_pos
  P_diff _ _ _ := by unfold Rloc Qloc step; fun_prop
  P_clip := by
    have e (p) (z) :
        let y := s.clear p * step z (pp p)
        s.Rloc p z - (1 - s.L (pp p)^2 * step z (pp p)) =
          y * y * (1 + s.Qloc p z) - 2 * y * (s.Qloc p z - 1) := by
      unfold Rloc Qloc; dsimp; ring
    simp only [e]
    have h := s.clear_step_clip
    exact (((h.mul h).mul ((clip_const 1).add s.Q_clip_zero)).mono (by norm_num)).sub
      ((((clip_const 2).mul h).mul s.Q_clip).mono (by norm_num))
  P_ne p _ h := s.Rloc_ne p (by linarith)
  F := s.sunrise.rank.F
  F_ne := s.sunrise.rank.lit.pos.ne'
  F_diff _ h := s.sunrise.rank.lit.diff _ (by linarith)
  F_prod z h := by
    rw [s.sunrise.rank.eq_RS h, mul_div_cancel_left₀ _
      (sub_ne_zero.mpr (ne_of_apply_ne Complex.re h.ne'))]
    exact s.RS_prod h

theorem tone_root :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | 0 ≤ z.re} ∧
      ∀ z : ℂ, 0 < z.re →
        HasSum (fun p => (s.L (pp p)^2 - 2) * step (1+z) (pp p)) (H z + Complex.log z) := by
  obtain ⟨G,hg,g⟩ := s.squareEdge.prime_sum
  obtain ⟨H,hh,h⟩ := zetaEdge.prime_sum
  refine ⟨G - (fun z => 2 * H z),hg.sub (analyticOnNhd_const.mul hh), fun z hz => ?_⟩
  rw [Pi.sub_apply,show G z - 2 * H z + Complex.log z =
    (G z - Complex.log z) - 2 * (H z - Complex.log z) by ring]
  refine ((g z hz).sub ((h z hz).mul_left 2)).congr_fun fun p => ?_
  rw [sub_mul]
  simp [squareEdge,zetaEdge]

end BSD.P6.TwistMoment.Setup

end


noncomputable section

namespace BSDSpec.Abelian.Points

open Sonar Filter Polynomial
open BSD.Common BSD.P6.TwistMoment
open scoped Complex Classical


lemma quad_jet (a p : ℂ) (hp : p ≠ 0) :
    jet (1 - C a * X + C p * X^2) 2 = a^2 - 2*p := by
  have hd : (1 - C a * X + C p * X^2).natDegree = 2 := by
    compute_degree!
  have eq : (1 - C a * X + C p * X^2).reverse = X^2 - C a * X + C p := by
    ext n
    rw [coeff_reverse,hd]
    match n with
    | 0 | 1 | 2 => norm_num [coeff_C_mul,revAt,coeff_C,coeff_one]
    | n+3 => simp [revAt,coeff_X_pow,coeff_one]
  obtain ⟨d,hd'⟩ : ∃ d : ℂ, d^2 = a^2 - 4*p := IsAlgClosed.exists_pow_nat_eq _ (by decide)
  let b := (a+d)/2
  let c := (a-d)/2
  have e : a = b+c := by unfold b c; ring
  have e' : p = b*c := by unfold b c; linear_combination hd'/4
  rw [jet,reciprocalRoots,eq,e,e',map_add,map_mul,
    show X^2 - (C b+C c)*X + C b*C c = (X-C b)*(X-C c) by ring,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]
  simp; ring

open BSD

open Setup

def detail (E : EC ℚ) (p : Nat.Primes) (z : ℂ) :=
  cexp (-z * Real.log p.val) * tones E.spec.euler (ratPlace p).toPrime 2 / (p.val:ℂ)^2

variable {E : EC ℚ}

lemma good_detail (P : Spec E) (p : Nat.Primes) (hp : E.degree p = 2) (z : ℂ) :
    detail E p z = (P.setup.L (pp p)^2 - 2) * step (1+z) (pp p) := by
  have nz : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have poly : E.spec.euler (ratPlace p).toPrime =
      1 - C (E.ap p : ℂ) * X + C (p.val:ℂ) * X^2 := by
    rw [E.spec_euler,ofCovariant_apply,show (ratPlace p).q = p.val from rfl,
      ← E.map_eulerPoly,EC.eulerPoly,EC.detCoeff,_root_.ite_eq_left hp]
    simp
  have sq : P.setup.L (pp p)^2 = (E.ap p:ℂ)^2 * (p.val:ℂ)⁻¹ := by
    change Spec.coeff E _ ^2 = _
    rw [Spec.coeff, mul_pow, show (pp p).val = p.val from rfl,E.an_prime,sq (cexp _),
      ← Complex.exp_add,add_halves,Complex.exp_neg,cexp_ht]; rfl
  rw [detail,sq,tones,poly,quad_jet _ _ nz,step,neg_add,add_mul,Complex.exp_add,neg_one_mul,
    Complex.exp_neg,cexp_ht,show (pp p).val = p.val from rfl,
    show ht (pp p) = Real.log p.val from rfl]
  field_simp

lemma curve_detail (E : EC ℚ) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 ≤ z.re} ∧
      ∀ z : ℂ, 0 < z.re →
        HasSum (fun v => cexp (-z * Real.log (q v)) * tones E.spec.euler v 2 / (q v : ℂ)^2)
          (F z + Complex.log z) := by
  let P := Spec.basic E 0 (.inl rfl)
  obtain ⟨H,h,h'⟩ := P.setup.tone_root
  have fin : {p | E.degree p ≠ 2}.Finite := E.degree_eventually
  let cut p z := detail E p z - (P.setup.L (pp p)^2 - 2) * step (1+z) (pp p)
  refine ⟨fun z => (∑ p ∈ fin.toFinset, cut p z) + H z, AnalyticOnNhd.add ?_ h,
    fun z hz => ?_⟩
  · have d : Differentiable ℂ (fun z => ∑ p ∈ fin.toFinset, cut p z) := by
      unfold cut detail step
      apply Differentiable.fun_sum
      intro p _
      apply Differentiable.sub
      · simp only [div_eq_mul_inv]; fun_prop
      · fun_prop
    exact fun z _ => d.analyticAt z
  rw [add_assoc]
  have hs : HasSum (fun p => cut p z) (∑ p ∈ fin.toFinset, cut p z) := by
    refine hasSum_sum_of_ne_finset_zero fun p hp => ?_
    simp at hp
    exact sub_eq_zero.mpr (good_detail P p hp z)
  let i : Nat.Primes ≃ FinitePrime ℚ := FPlace.equivPrime (K := ℚ)
  refine i.hasSum_iff.mp ((hs.add (h' z hz)).congr_fun fun p => ?_)
  rw [Function.comp_apply,show q (i p) = p.val from (ratPlace p).q_eq.symm]
  unfold cut detail; rw [sub_add_cancel]; rfl

public theorem edgeLog_impl {A : Points ℚ} (h : A.IsAV) (hd : A.dim = 1) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 ≤ z.re} ∧
      ∀ z : ℂ, 0 < z.re →
        HasSum (fun v => cexp (-z * Real.log (q v)) * tones A.euler v 2 / (q v : ℂ)^2)
          (F z + A.tau * Complex.log z) := by
  simp only [(Trace.Moment.elliptic A h hd).2, Int.cast_one, one_mul]
  exact curve_detail ⟨h.av, h.av.spec_dim.symm.trans hd⟩

end BSDSpec.Abelian.Points

end
end OAI.NumberTheory.BirchSwinnertonDyer
