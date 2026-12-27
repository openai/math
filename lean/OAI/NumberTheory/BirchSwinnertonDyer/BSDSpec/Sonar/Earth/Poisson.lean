module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Weighted.SonarWeighted
public import Mathlib.Analysis.Complex.LocallyUniformLimit

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Dirichlet series with positive frequencies -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Sonar.Earth

open Weighted Abelian Filter Set
open scoped Topology ComplexConjugate

/-- Positive frequencies; may repeat. -/
structure Series (ι : Type) where
  c : ι → ℂ
  u : ι → ℝ
  pos (i : ι) : 0 < u i

/-- Laplace test. -/
def L (z : ℂ) (x : ℝ) := Complex.exp (-z * x)

/-- Sharp test. -/
def S (y x : ℝ) : ℂ := if x ≤ y then 1 else 0

variable {ι : Type}

namespace Series

variable (d : Series ι)

def term (f : ℝ → ℂ) (i : ι) := d.c i * f (d.u i)
def sum (f : ℝ → ℂ) := ∑' i, d.term f i
def lap (z : ℂ) := d.sum (L z)
def sharp (y : ℝ) := d.sum (S y)
def wt (a : ℝ) (n : ℕ) := d.sum (fun x => W n a x)

def Regular (σ : ℝ) : Prop :=
  ∀ b : ℝ, σ < b → Summable fun i => ‖d.c i‖ * Real.exp (-b * d.u i)

variable {d} {σ : ℝ}

@[simp] lemma norm_lap_term (d : Series ι) (z) (i) :
    ‖d.term (L z) i‖ = ‖d.c i‖ * Real.exp (-z.re * d.u i) := by
  simp [term,L,Complex.norm_exp]

variable (h : d.Regular σ)
include h

lemma Regular.lap {z : ℂ} (hz : σ < z.re) : HasSum (d.term (L z)) (d.lap z) :=
  ((h _ hz).of_norm_bounded (by simp)).hasSum

lemma Regular.analytic : AnalyticOnNhd ℂ d.lap {z | σ < z.re} := by
  intro z hz
  obtain ⟨b,hb,hz⟩ := exists_between (show σ < z.re from hz)
  have o : IsOpen {w : ℂ | b < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun i w => d.term (L w) i) (h b hb) (fun i => ?_) o ?_).analyticAt (o.mem_nhds hz)
  · unfold term L; fun_prop
  · rintro i w (hw : b < w.re)
    rw [norm_lap_term]
    have := d.pos i
    gcongr

lemma Regular.sharp (y) : HasSum (d.term (S y)) (d.sharp y) := by
  obtain ⟨b,hb,hb'⟩ : ∃ b : ℝ, σ < b ∧ 0 < b := by
    exact ⟨max σ 0 + 1,by linarith [le_max_left σ 0],by positivity⟩
  apply Summable.hasSum
  refine ((h b hb).mul_right (Real.exp (b*y))).of_norm_bounded ?_
  intro i
  rw [term,norm_mul,mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [S]
  split_ifs
  · rw [norm_one, Real.one_le_exp_iff]; nlinarith
  · rw [norm_zero]; positivity

lemma Regular.approx {η : ℝ} (p : 0 < η) (hη : σ < -η) :
    ∃ C : ℝ, ∀ y, ‖d.sharp y - d.lap 0‖ ≤ C * Real.exp (-η*y) := by
  refine ⟨_, fun y =>
    ((h.sharp y).sub (h.lap (by simpa using (by linarith : σ < 0)))).norm_le_of_bounded
    ((h _ hη).hasSum.mul_right _) (fun i => ?_)⟩
  simp only [term,S,L, neg_zero,zero_mul, Complex.exp_zero,
    ← mul_sub, norm_mul, neg_neg, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split_ifs with hl
  · rw [sub_self,norm_zero]; positivity
  · rw [zero_sub,norm_neg,norm_one,Real.one_le_exp_iff]
    push Not at hl
    nlinarith

end Series

/-- Exponential decay. -/
def Fast (f : ℕ → ℂ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖f n‖ ≤ C * ρ^n

namespace Fast

variable {f g : ℕ → ℂ}

lemma of_bound {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1) (C : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * ρ^n) : Fast f := by
  refine ⟨ρ,hp,hr,max C (‖f 0‖+1), by positivity, ?_⟩
  rintro (_|n)
  · simp
  · exact (h _ (by omega)).trans (by gcongr; exact le_max_left ..)

lemma iff_exp : Fast f ↔
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖f n‖ ≤ C * Real.exp (-δ*n) := by
  constructor
  · rintro ⟨ρ,hp,hr,C,hC,b⟩
    exact ⟨-Real.log ρ, neg_pos.mpr (Real.log_neg hp hr), C,hC,fun n _ =>
      by rw [neg_neg,mul_comm _ (n:ℝ),Real.exp_nat_mul,Real.exp_log hp]; exact b n⟩
  · rintro ⟨δ,hδ,C,_,b⟩
    exact of_bound (Real.exp_pos (-δ)) (by simpa) C
      (fun n hn => by rw [← Real.exp_nat_mul,mul_comm (n:ℝ)]; exact b _ hn)

lemma sub (hf : Fast f) (hg : Fast g) : Fast (fun n => f n - g n) := by
  obtain ⟨r,hp,hr,C,hC,b⟩ := hf
  obtain ⟨s,hq,hs,D,hD,a⟩ := hg
  refine ⟨max r s,by positivity,max_lt hr hs,C+D,by positivity,fun n => ?_⟩
  rw [add_mul]
  refine (norm_sub_le ..).trans (add_le_add ((b n).trans ?_) ((a n).trans ?_))
  · gcongr; exact le_max_left ..
  · gcongr; exact le_max_right ..

lemma prev (hf : Fast f) : Fast (fun n => f (n-1)) := by
  obtain ⟨r,hp,hr,C,_,b⟩ := hf
  refine of_bound hp hr (C / r) ?_
  rintro (_|n) hn
  · omega
  · rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hp.ne']
    exact b _

lemma tendsto (hf : Fast f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨r,hp,hr,C,_,b⟩ := hf
  exact squeeze_zero_norm b
    (by simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 0 hp.le hr).const_mul C)

lemma tendsto_mul (hf : Fast f) : Tendsto (fun n : ℕ => (n:ℂ) * f n) atTop (𝓝 0) := by
  obtain ⟨r,hp,hr,C,_,b⟩ := hf
  have := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hp.le hr).const_mul C
  rw [mul_zero] at this
  refine squeeze_zero_norm (fun n => ?_) this
  rw [pow_one, mul_left_comm C, norm_mul, Complex.norm_natCast]
  gcongr
  exact b _

lemma swap (e : Fast (fun n => f n - g n)) : Fast f ↔ Fast g := by
  have e' : Fast (fun n => g n - f n) := by
    simpa only [Fast,norm_sub_rev (f _) (g _)] using e
  exact ⟨fun h => by simpa using h.sub e, fun h => by simpa using h.sub e'⟩

end Fast

private lemma cutoff_exp (n : ℕ) {t} (p : 0 ≤ t) :
    0 ≤ F n t ∧ F n t ≤ 4^n * Real.exp (-3/4 * t) := by
  unfold F
  refine ⟨by positivity,?_⟩
  rw [show -3/4 * t = -t + t/4 by ring, Real.exp_add, mul_left_comm _ (Real.exp (-t))]
  gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) (n+1))
    (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [show t^i = 4^i * (t/4)^i by rw [← mul_pow]; congr 1; ring, mul_div_assoc]
  gcongr; norm_num; exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

namespace Series

def fat (d : Series ι) (a : ℝ) (n : ℕ) := d.sum (fun x => F n (a*x))

variable {d : Series ι} (h : d.Regular (1/2)) {a : ℝ} (ha : 1 ≤ a) (n : ℕ)
include h ha

lemma Regular.fat :
    HasSum (d.term (fun x => F n (a*x))) (d.fat a n) := by
  refine ((h (3/4*a) (by linarith)).mul_left (4^n) |>.of_norm_bounded
    (fun i => ?_)).hasSum
  rw [term,norm_mul,mul_left_comm _ ‖d.c i‖,Complex.norm_real]
  obtain ⟨p,b⟩ := cutoff_exp n (mul_nonneg (by linarith : 0 ≤ a) (d.pos i).le)
  rw [Real.norm_of_nonneg p]
  gcongr
  ring_nf at b ⊢
  exact b

lemma Regular.wt : HasSum (d.term (fun x => W n a x)) (d.wt a n) := by
  refine ((h.fat ha n).summable.norm.of_norm_bounded (fun i => ?_)).hasSum
  simp only [term,W]
  split_ifs <;> simp
  positivity

lemma Regular.cut : Fast (fun n => d.fat a n - d.wt a n) := by
  have r : 4 * Real.exp (-1.6) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine Fast.of_bound (by positivity) r _ (fun n _ =>
    ((h.fat ha n).sub (h.wt ha n)).norm_le_of_bounded
    ((h (0.55) (by norm_num)).hasSum.mul_right _) (fun i => ?_))
  simp only [term,W]
  split_ifs with hl
  · rw [sub_self,norm_zero]; positivity
  rw [Complex.ofReal_zero,mul_zero,sub_zero,norm_mul,mul_assoc,Complex.norm_real]
  have := d.pos i
  obtain ⟨p,b⟩ := cutoff_exp n (mul_nonneg (by linarith : 0 ≤ a) (d.pos i).le)
  rw [Real.norm_of_nonneg p]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine b.trans ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_left_comm (Real.exp (-0.55*_)),← Real.exp_add]
  push Not at hl
  gcongr
  nlinarith

end Series
end BSDSpec.Sonar.Earth

/-! # Taylor criterion for continuation -/

namespace BSDSpec.Sonar.Earth

open Weighted Abelian Filter Set
open scoped Topology ComplexConjugate

open Metric FormalMultilinearSeries Complex
open scoped NNReal

def Across (f : ℂ → ℂ) (a : ℝ) (c : ℂ) : Prop :=
  ∃ r > a, ∃ g, AnalyticOnNhd ℂ g (ball (a : ℂ) r) ∧ f =ᶠ[𝓝 (a : ℂ)] g ∧ g 0 = c

def cap : Set ℂ := {z | 0 < z.re ∨ z = 0}
def half : Set ℂ := {z | 1/2 < z.re}

/-- Global continuation with value. -/
def Extends (f : ℂ → ℂ) (c : ℂ) : Prop :=
  ∃ g, AnalyticOnNhd ℂ g cap ∧ EqOn f g half ∧ g 0 = c

variable {f : ℂ → ℂ} {a : ℝ} {c : ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}

lemma disk_criterion (ha : 0 < a) (h : HasFPowerSeriesAt f p (a : ℂ)) :
    Across f a c ↔ Fast (fun n => p.partialSum (n+1) (-a) - c) := by
  constructor
  · rintro ⟨r,hr,g,ag,e,rfl⟩
    obtain ⟨t,ht,htr⟩ := exists_between hr
    obtain ⟨s,hs,hst⟩ := exists_between ht
    let t' : ℝ≥0 := ⟨t,by linarith⟩
    let s' : ℝ≥0 := ⟨s,by linarith⟩
    have m := (ag.differentiableOn.mono
      (closedBall_subset_ball htr)).hasFPowerSeriesOnBall (R := t') (by exact (ha.trans ht))
    have ep := (h.congr e).eq_formalMultilinearSeries m.hasFPowerSeriesAt
    rw [← ep] at m
    obtain ⟨ρ,⟨hp,h1⟩,C,hC,b⟩ := m.uniform_geometric_approx (r' := s')
      (ENNReal.coe_lt_coe.mpr hst)
    refine ⟨ρ,hp,h1,C*ρ,mul_pos hC hp,fun n => ?_⟩
    rw [norm_sub_rev,mul_assoc,← pow_succ']
    simpa only [add_neg_cancel] using b (-a)
      (by simpa [mem_ball_zero_iff,show (s':ℝ) = s from rfl,abs_of_pos ha] using hs) (n+1)
  · intro H
    have T : Fast (fun n => p n (fun _ => -a)) := by
      obtain ⟨r,hp,hr,C,_,b⟩ := H.sub H.prev
      refine Fast.of_bound hp hr C ?_
      rintro (_|n) hn
      · omega
      simpa [partialSum, Finset.sum_range_succ] using b (n+1)
    obtain ⟨ρ,hp,h1,C,_,b⟩ := T
    let t : ℝ≥0 := ⟨a/ρ, by positivity⟩
    have ht : a < t := by
      change a < a/ρ; rw [lt_div_iff₀ hp]; nlinarith
    have R : (t:ENNReal) ≤ p.radius := by
      refine p.le_radius_of_bound C fun n => ?_
      rw [show (t:ℝ) = a/ρ from rfl, div_pow,mul_div_assoc', div_le_iff₀ (pow_pos hp _)]
      simpa [abs_of_pos ha,mul_comm] using b n
    have mem (z : ℂ) (hz : z ∈ ball (a:ℂ) t) :
        z - a ∈ eball 0 p.radius := by
      refine lt_of_lt_of_le ?_ R
      rw [edist_lt_coe]
      change dist (z-a) 0 < (t:ℝ)
      rwa [dist_zero_right, ← dist_eq_norm]
    have ps := p.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.coe_pos.mpr (ha.trans ht)) R)
    refine ⟨t,ht,fun z => p.sum (z-a), fun z hz =>
      (ps.analyticOnNhd _ (mem z hz)).comp (f := fun z : ℂ => z-a)
        (analyticAt_id.sub analyticAt_const), ?_, ?_⟩
    · filter_upwards [hasFPowerSeriesAt_iff'.mp h] with z hz
      simpa [FormalMultilinearSeries.sum] using hz.tsum_eq.symm
    · have := ps.tendsto_partialSum (mem 0 (by simpa [abs_of_pos ha] using ht))
      rw [zero_add] at this
      apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr this)
      simpa using H.tendsto.add_const c

lemma half_open : IsOpen half := isOpen_lt continuous_const continuous_re
lemma half_cvx : Convex ℝ half := convex_halfSpace_gt reCLM.isLinear _
lemma half_cap : half ⊆ cap :=
  fun z h => .inl ((by norm_num : (0:ℝ)<1/2).trans h)

lemma closed_cap (ha : 1 ≤ a) : closedBall (a:ℂ) a ⊆ cap := by
  intro z hz
  have le := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hz) 2
  rw [dist_eq_norm, Complex.sq_norm, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im] at le
  change 0 < z.re ∨ z = 0
  refine or_iff_not_imp_left.mpr fun p => ?_
  push Not at p
  have : z.re = 0 := by nlinarith
  exact Complex.ext this (by rw [zero_im]; nlinarith)

lemma Extends.across (h : Extends f c) (ha : 1 ≤ a) : Across f a c := by
  obtain ⟨g,hg,e,rfl⟩ := h
  obtain ⟨δ,p,u⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ g) (fun z hz => hg _ (closed_cap ha hz))
  rw [cthickening_closedBall p.le (by linarith)] at u
  refine ⟨_,?_,g,fun z hz => u (ball_subset_closedBall hz),
    e.eventuallyEq_of_mem (half_open.mem_nhds (show (a:ℂ) ∈ half from by
      simpa [half] using show 1/2 < a by linarith)), rfl⟩
  linarith

lemma extends_of_unbounded (hf : AnalyticOnNhd ℂ f half)
    (h : ∀ b : ℝ, ∃ a : ℝ, 1 ≤ a ∧ b ≤ a ∧ Across f a c) : Extends f c := by
  classical
  choose a ha hb hac using h
  choose r hr g hg e v using hac
  let U (b) := ball (a b : ℂ) (r b)
  have o (b) : IsOpen (U b) := isOpen_ball
  have cv (b) : Convex ℝ (U b) := convex_ball _ _
  have agrees (b) : EqOn f (g b) (half ∩ U b) :=
    (hf.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((hg b).mono inter_subset_right) (half_cvx.inter (cv b)).isPreconnected
      ⟨(by simp [half]; linarith [ha b]), mem_ball_self (by linarith [ha b, hr b])⟩ (e b)
  have one (b) : (1:ℂ) ∈ U b := by
    rw [show (1:ℂ) = ((1:ℝ):ℂ) from by simp]
    rw [show U _ = _ from rfl, mem_ball, isometry_ofReal.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (ha b))]
    linarith [hr b]
  have atOne (b) : f =ᶠ[𝓝 1] g b :=
    (agrees b).eventuallyEq_of_mem <| (half_open.inter (o b)).mem_nhds ⟨by norm_num [half],one b⟩
  have match_eq (b d) : EqOn (g b) (g d) (U b ∩ U d) :=
    ((hg b).mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((hg d).mono inter_subset_right) ((cv b).inter (cv d)).isPreconnected
      ⟨one _,one _⟩ ((atOne b).symm.trans (atOne d))
  have zero : 0 ∈ U 0 := by simpa [U, abs_of_pos (by linarith [ha 0] : 0 < a 0)] using hr 0
  have cover : ∀ z ∈ cap, ∃ b, z ∈ U b := by
    rintro z (hz|rfl)
    · let b := (normSq z)/(2*z.re)
      refine ⟨b, closedBall_subset_ball (hr b) ?_⟩
      have := (div_le_iff₀ (by positivity : 0 < 2*z.re)).mp (hb b)
      rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg (by linarith [ha b]), dist_eq_norm,
        Complex.sq_norm,normSq_apply,sub_re,sub_im, ofReal_re, ofReal_im]
      change z.re*z.re+z.im*z.im ≤ _ at this
      linarith
    · exact ⟨0,zero⟩
  let F z := if hz : ∃ b, z ∈ U b then g hz.choose z else 0
  have eq (b) : EqOn (g b) F (U b) := by
    intro z hz
    have h : ∃ d, z ∈ U d := ⟨b,hz⟩
    dsimp [F]
    rw [_root_.dite_eq_left h]
    exact match_eq b h.choose ⟨hz,h.choose_spec⟩
  refine ⟨F,fun z hz => ?_, fun z hz => ?_, (eq 0 zero).symm.trans (v 0)⟩
  · obtain ⟨b,hb'⟩ := cover z hz
    exact (hg b z hb').congr ((eq b).eventuallyEq_of_mem ((o b).mem_nhds hb'))
  · obtain ⟨b,hb'⟩ := cover z (half_cap hz)
    exact (agrees b ⟨hz,hb'⟩).trans (eq b hb')

namespace Series

private def lc (a : ℝ) (n : ℕ) : ℂ :=
  (if n = 0 then log a else 0) - (- (a:ℂ))⁻¹ ^ n / n

private lemma lc_expansion (ha : 0 < a) {z : ℂ} (hz : ‖z‖ < a) :
    HasSum (fun n => z^n * lc a n) (log (a+z)) := by
  have p : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have lt : ‖z / -(a:ℂ)‖ < 1 := by
    rw [norm_div,norm_neg,norm_real,Real.norm_of_nonneg ha.le]
    exact (div_lt_one ha).mpr hz
  rw [show a + z = a*(1 - z / -(a:ℂ)) from by field_simp; ring,
    log_ofReal_mul ha (sub_ne_zero.mpr (by intro e; rw [← e,norm_one] at lt; exact lt_irrefl _ lt)),
    ofReal_log ha.le, ← sub_neg_eq_add]
  convert! (hasSum_ite_eq (0:ℕ) (log a)).sub (Complex.hasSum_taylorSeries_neg_log lt) using 1
  funext n
  unfold lc
  rw [div_eq_mul_inv z, mul_pow,mul_sub,mul_div_assoc']
  split_ifs with e
  · rw [e,pow_zero,one_mul]
  · rw [mul_zero]

private lemma lc_partial (ha : 0 < a) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (- (a:ℂ))^k * lc a k = log a - H n := by
  have p : -(a:ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast ha.ne')
  rw [Finset.sum_range_succ']
  have t (k : ℕ) : (-(a:ℂ))^(k+1) * lc a (k+1) = -(1 / ((k:ℂ)+1)) := by
    rw [lc,_root_.ite_eq_right (by omega),zero_sub,mul_neg,mul_div_assoc', ← mul_pow,mul_inv_cancel₀ p,one_pow]
    simp
  simp_rw [t]
  simp [lc,H,sub_eq_add_neg,add_comm]

variable {ι : Type} (d : Series ι)

/-- Contribution of i to k-th Taylor coefficient. -/
private def piece (a : ℝ) (i : ι) (k : ℕ) :=
  d.term (L a) i * (-(d.u i:ℂ))^k / k.factorial

private def pc (a : ℝ) (k : ℕ) := ∑' i, d.piece a i k

variable {d} (h : d.Regular (1/2)) (ha : 1 ≤ a)
include h ha

private lemma absolute {z : ℂ} (hz : ‖z‖ < 1/2) :
    Summable (fun ik : ι × ℕ => z^ik.2 * d.piece a ik.1 ik.2) := by
  have row (i) : HasSum (fun k => ‖z^k * d.piece a i k‖)
      (‖d.c i‖ * Real.exp (-(a-‖z‖)*d.u i)) := by
    rw [show -(a-‖z‖)*_ = -a*d.u i + ‖z‖*d.u i by ring, Real.exp_add, ← mul_assoc,
      Real.exp_eq_exp_ℝ]
    convert! (NormedSpace.expSeries_div_hasSum_exp (‖z‖*d.u i)).mul_left _ using 1
    funext k
    rw [piece,norm_mul,norm_div,norm_mul,norm_lap_term,norm_pow,norm_pow,norm_neg,norm_natCast,
      norm_real,Real.norm_of_nonneg (d.pos _).le,mul_pow,mul_div_assoc', mul_div_assoc',
      mul_left_comm (‖z‖^k), ofReal_re,Real.exp_eq_exp_ℝ]
  apply Summable.of_norm
  exact (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun i => (row i).summable,
    (h _ (by linarith : 1/2 < a-‖z‖)).congr (fun i => (row i).tsum_eq.symm)⟩

private lemma pc_expansion {z : ℂ} (hz : ‖z‖ < 1/2) :
    HasSum (fun k => z^k * d.pc a k) (d.lap (a+z)) := by
  have row (i) : HasSum (fun k => z^k * d.piece a i k) (d.term (L (a+z)) i) := by
    rw [term,L, show -(a+z)*_ = -(a:ℂ)*(d.u i) + z*(-(d.u i:ℂ)) by ring, Complex.exp_add,
      ← mul_assoc, Complex.exp_eq_exp_ℂ]
    convert! (NormedSpace.expSeries_div_hasSum_exp (z*(-(d.u i:ℂ)))).mul_left _ using 1
    funext k
    rw [piece,mul_pow,mul_div_assoc',mul_div_assoc',mul_left_comm (z^k),term,L,
      Complex.exp_eq_exp_ℂ]
  simp_rw [pc, ← tsum_mul_left]
  have t : Summable (Function.uncurry fun i k => z^k * d.piece a i k) := absolute h ha hz
  unfold lap Series.sum
  simp_rw [← fun i => (row i).tsum_eq]
  rw [← t.tsum_comm]
  exact t.prod_symm.prod.hasSum

private lemma pc_partial (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (- (a:ℂ))^k * d.pc a k = d.fat a n := by
  have col (k) : Summable (fun i => d.piece a i k) := by
    have hi := (absolute h ha (z := 1/4) (by norm_num)).prod_symm.prod_factor k
    have p : (1/4 : ℂ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (hi.mul_left (((1/4 : ℂ)^k)⁻¹)).congr (fun i => inv_mul_cancel_left₀ p _)
  simp_rw [pc, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun k _ => (col k).mul_left ((- (a:ℂ))^k))]
  refine tsum_congr fun i => ?_
  rw [term, F]
  push_cast
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [piece,mul_div_assoc',mul_div_assoc',mul_left_comm ((- (a:ℂ))^k),← mul_pow,
    neg_mul_neg,term,L,neg_mul]

omit h ha

/-- Regularization by r log z. -/
def reg (d : Series ι) (r : ℂ) (z : ℂ) := d.lap z + r * log z

def Estimate (d : Series ι) (r c : ℂ) (a : ℝ) : Prop :=
  Fast (fun n => d.wt a n - (r * (H n - Real.log a) + c))

include h ha

lemma criterion (r c : ℂ) :
    Across (d.reg r) a c ↔ d.Estimate r c a := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => d.pc a k + r * lc a k)
  have ha0 : 0 < a := by linarith
  have hp : HasFPowerSeriesAt (d.reg r) p (a:ℂ) := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [ball_mem_nhds (0:ℂ) (show 0 < (1/2:ℝ) by norm_num)] with z hz
    rw [mem_ball_zero_iff] at hz
    convert! (pc_expansion h ha hz).add ((lc_expansion ha0 (by linarith : ‖z‖ < a)).mul_left r)
      using 1
    funext k
    rw [coeff_ofScalars,smul_eq_mul,mul_add,mul_left_comm _ r]
  rw [disk_criterion ha0 hp]
  unfold Estimate
  apply Fast.swap
  convert! h.cut ha using 1
  funext n
  simp_rw [partialSum, apply_eq_pow_smul_coeff, p, coeff_ofScalars, smul_eq_mul,
    mul_add, mul_left_comm _ r, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [pc_partial h ha, lc_partial ha0, ofReal_log ha0.le]
  ring

omit ha

/-- Also global equivalence. -/
lemma criterion_global (r c : ℂ) :
    Extends (d.reg r) c ↔ ∀ b, ∃ a, 1 ≤ a ∧ b ≤ a ∧ d.Estimate r c a := by
  refine ⟨fun e b => ⟨max 1 b,le_max_left ..,le_max_right ..,
    (criterion h (le_max_left 1 b) r c).mp (e.across (le_max_left ..))⟩, fun u =>
    extends_of_unbounded (fun z hz => ?_) (fun b => ?_)⟩
  · have : 0 < z.re := lt_trans (by norm_num) hz
    exact (h.analytic z hz).add (analyticAt_const.mul (analyticAt_id.clog (.inl this)))
  · obtain ⟨a,ha,hb,e⟩ := u b
    exact ⟨a,ha,hb,(criterion h ha _ _).mpr e⟩

end Series
end BSDSpec.Sonar.Earth

end OAI.NumberTheory.BirchSwinnertonDyer
