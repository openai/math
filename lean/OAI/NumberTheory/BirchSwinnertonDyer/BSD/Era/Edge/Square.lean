module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge.Sharp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Integral
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Sharp transfer for a sequence with a logarithmic singularity -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge

open MeasureTheory Set Filter
open scoped Topology

variable {ι : Type*}

/-- Right-inclusive cumulative step function for an atomic measure locally
finite and bounded below in time. -/
def step (t : ι → ℝ) (c : ι → ℂ) (x : ℝ) : ℂ :=
  ∑' i, if t i ≤ x then c i else 0

def delta (p : ℝ → ℂ) (b : ℂ) (x : ℝ) : ℂ :=
  (p (x/2) - p x) / 2 - if 0 ≤ x then b else 0

def LogEdge (t : ι → ℝ) (c : ι → ℂ) (τ : ℂ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 ≤ z.re} ∧
    ∀ z : ℂ, 0 < z.re →
      HasSum (fun i => Complex.exp (-z * t i) * c i) (F z + τ * Complex.log z)

private def tail (z : ℂ) (t : ℝ) (c : ℂ) : ℝ → ℂ :=
  (Ici t).indicator fun x => Complex.exp (-z * x) * c

private lemma tail_int {z : ℂ} (hz : 0 < z.re) (t : ℝ) (c : ℂ) :
    Integrable (tail z t c) ∧
    (∫ x, tail z t c x) = Complex.exp (-z*t) * c / z ∧
    (∫ x, ‖tail z t c x‖) = ‖Complex.exp (-z*t) * c‖ / z.re := by
  have hn : (-z).re < 0 := by simpa
  unfold tail
  refine ⟨?_, ?_, ?_⟩
  · rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_complex_Ioi hn t).integrable.mul_const c
  · rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_mul_const, integral_exp_mul_complex_Ioi hn]
    ring
  · simp_rw [norm_indicator_eq_indicator_norm, norm_mul, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_mul_const, integral_exp_mul_Ioi hn, Complex.neg_re]
    ring

variable {t : ι → ℝ} {c : ι → ℂ} {τ : ℂ}

private theorem step_laplace [Countable ι] {z : ℂ} (hz : 0 < z.re) {w : ℂ}
    (h : HasSum (fun i => Complex.exp (-z * t i) * c i) w) :
    Integrable (fun x : ℝ => Complex.exp (-z*x) * step t c x) ∧
      (∫ x : ℝ, Complex.exp (-z*x) * step t c x) = w / z := by
  let g i := tail z (t i) (c i)
  have h1 i : Integrable (g i) := (tail_int hz _ _).1
  have h2 : Summable fun i => ∫ x, ‖g i x‖ := by
    apply (h.summable.norm.div_const z.re).congr
    intro i
    exact (tail_int hz _ _).2.2.symm
  have e : (fun x : ℝ => Complex.exp (-z*x) * step t c x) = fun x => ∑' i, g i x := by
    funext x
    rw [step, ← tsum_mul_left]
    exact tsum_congr fun i => by simp [g, tail, indicator, mul_ite]
  rw [e]
  refine ⟨BSD.P1.integrable_tsum h1 h2, ?_⟩
  rw [← integral_tsum_of_summable_integral_norm h1 h2, ← h.tsum_eq,
    ← tsum_div_const]
  exact tsum_congr fun i => (tail_int hz _ _).2.1

private theorem edge_laplace [Countable ι] (h : LogEdge t c τ) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {z | 0 ≤ z.re} ∧
      ∀ z : ℂ, 0 < z.re →
        let d := delta (step t c) (τ / 2 * Real.log 2)
        Integrable (fun x : ℝ => Complex.exp (-z*x) * d x) ∧
        (∫ x : ℝ, Complex.exp (-z*x) * d x) = G z := by
  obtain ⟨F,hf,h⟩ := h
  let H z := (F (2*z) - F z) / 2
  have m (z : ℂ) : (2*z).re = 2*z.re := by simp
  refine ⟨dslope H 0, ?_, ?_⟩
  · have ha z (hz : 0 ≤ Complex.re z) : AnalyticAt ℂ H z := by
      have hp : 0 ≤ (2*z).re := by rw [m]; positivity
      have q : AnalyticAt ℂ (fun z : ℂ => F (2*z)) z :=
        (hf _ hp).comp (by fun_prop)
      exact (q.sub (hf z hz)).div (by fun_prop) (by norm_num)
    let s := {z | AnalyticAt ℂ H z}
    have h0 : s ∈ 𝓝 0 := (ha 0 (by simp)).eventually_analyticAt
    have hh : DifferentiableOn ℂ H s := fun _ hx =>
      (show AnalyticAt ℂ H _ from hx).differentiableAt.differentiableWithinAt
    exact fun z hz => ((Complex.differentiableOn_dslope h0).mpr hh).analyticAt
      (show s ∈ 𝓝 z from (ha z hz).eventually_analyticAt)
  intro z hz
  let b := τ / 2 * Real.log 2
  let t' i := 2*t i
  have st (x : ℝ) : step t c (x/2) = step t' c x := by
    exact tsum_congr fun i => if_congr (by unfold t'; constructor <;> intro <;> linarith)
      rfl rfl
  dsimp only
  rw [show (fun x : ℝ => Complex.exp (-z*x) * delta (step t c) b x) =
    fun x : ℝ => (Complex.exp (-z*x) * step t' c x - Complex.exp (-z*x) * step t c x) / 2 -
      tail z 0 b x from by
        funext x
        simp [delta, tail, indicator, st, mul_sub, mul_ite, mul_div_assoc']]
  have hz2 : 0 < (2*z).re := by rw [m]; positivity
  have h' : HasSum (fun i => Complex.exp (-z * t' i) * c i)
      (F (2*z) + τ * Complex.log (2*z)) := by
    refine (h (2*z) hz2).congr_fun fun i => ?_
    unfold t'
    push_cast
    ring_nf
  obtain ⟨i,e⟩ := step_laplace hz (h z hz)
  obtain ⟨j,d⟩ := step_laplace hz h'
  obtain ⟨k,v,_⟩ := tail_int hz 0 b
  refine ⟨((j.sub i).div_const 2).sub k, ?_⟩
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have hl : Complex.log (2*z) = (Real.log 2 : ℂ) + Complex.log z := by
    simpa only [Complex.ofReal_ofNat] using
      Complex.log_ofReal_mul (show (0:ℝ) < 2 by norm_num) hn
  rw [integral_sub _ k, v, integral_div, integral_sub j i, e, d, hl, dslope_of_ne _ hn,
    slope_def_field]
  · unfold b H
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_zero]
    ring
  · exact (j.sub i).div_const 2

private lemma delta_slow {p : ℝ → ℂ} (hp : Slow p) (b : ℂ) : Slow (delta p b) := by
  obtain ⟨C,hC,H⟩ := hp
  refine ⟨C, hC, fun h hh => ?_⟩
  have hlo := hh.1
  have hhi := hh.2
  have t : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop 1, H h hh,
    t.eventually (H (h/2) ⟨by positivity, by linarith⟩)] with x hx h1 h2
  intro y hy
  replace h1 := h1 y hy
  replace h2 := h2 (y/2) (by grind)
  have hy0 : 0 ≤ y := by grind
  have hx0 : 0 ≤ x := by linarith
  rw [delta, delta, _root_.ite_eq_left hx0, _root_.ite_eq_left hy0, sub_sub_sub_cancel_right, ← sub_div,
    sub_sub_sub_comm, norm_div, Complex.norm_ofNat]
  calc
    _ ≤ x * ((‖p (y/2)-p (x/2)‖ + ‖p y - p x‖) / 2) := by
      gcongr; exact norm_sub_le ..
    _ ≤ _ := by linarith

lemma step_finite {x : ℝ} (fin : {i | t i ≤ x}.Finite) {y : ℝ} (hy : y ≤ x) :
    step t c y = ∑ i ∈ fin.toFinset, if t i ≤ y then c i else 0 := by
  apply tsum_eq_sum
  intro i hi
  rw [_root_.ite_eq_right (fun e => hi (fin.mem_toFinset.mpr (e.trans hy)))]

private lemma delta_bound (fin : ∀ x, {i | t i ≤ x}.Finite) (hp : Slow (step t c)) (b : ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖delta (step t c) b x‖ ≤ B := by
  obtain ⟨D,hD,d⟩ := hp.path
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((eventually_ge_atTop (2:ℝ)).and
    (d 1 ⟨one_pos, le_rfl⟩))
  let C := ∑ i ∈ (fin a).toFinset, ‖c i‖
  have hC : 0 ≤ C := by unfold C; positivity
  have s {x} (hx : x ≤ a) : ‖step t c x‖ ≤ C := by
    rw [step_finite (fin a) hx]
    exact norm_sum_le_of_le _ (fun _ _ => by split <;> simp)
  refine ⟨(D + (C+C))/2 + ‖b‖, by positivity, fun x => ?_⟩
  unfold delta
  apply (norm_sub_le ..).trans
  rw [norm_div, Complex.norm_ofNat]
  apply add_le_add _ (by split <;> simp)
  gcongr
  rcases le_total x a with hx|hx
  · apply le_add_of_nonneg_of_le hD
    exact (norm_sub_le ..).trans (add_le_add (s (by linarith [(ha a le_rfl).1])) (s hx))
  · apply le_add_of_le_of_nonneg _ (by positivity)
    obtain ⟨hx2,hx'⟩ := ha x hx
    apply le_of_mul_le_mul_left _ (by show 0 < x; linarith)
    apply (hx' _ le_rfl).trans
    rw [mul_comm x]
    gcongr
    grind

theorem LogEdge.sharp [Countable ι] (h : LogEdge t c τ)
    (pos : ∀ i, 0 ≤ t i) (fin : ∀ x, {i | t i ≤ x}.Finite) (hs : Slow (step t c)) :
    Tendsto (fun x : ℝ => (x:ℂ) * delta (step t c) (τ / 2 * Real.log 2) x)
      atTop (𝓝 0) := by
  obtain ⟨G,hg,H⟩ := edge_laplace h
  apply Boundary.sharp _ (delta_slow hs _)
  refine ⟨?_, delta_bound fin hs _, fun z hz => (H z hz).1,
    G, hg, fun z hz => (H z hz).2⟩
  · have s {x} (hx : x < 0) : step t c x = 0 := by
      have hz (i) : ¬ t i ≤ x := (hx.trans_le (pos i)).not_ge
      simp [step, hz]
    intro x hx
    rw [delta, s hx, s (by linarith), _root_.ite_eq_right hx.not_ge]
    simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge
