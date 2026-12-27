module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Keel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Radio
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting

/-!
# Sharp product vs. wake
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open Cut

open BSDSpec.Abelian
open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {A : Points K}
open Real

local notation "γ" => Real.eulerMascheroniConstant

lemma EarlyReady.finite (K : Type) [Field K] [NumberField K] (y : ℝ) :
    {v : FinitePrime K | (q v : ℝ) ≤ Real.exp y}.Finite :=
  (band K).finite_q _

lemma time_prime_le (v : FinitePrime K) (y : ℝ) :
    log (q v) ≤ y ↔ (q v : ℝ) ≤ exp y :=
  Real.log_le_iff_le_exp (by exact_mod_cast (band K).q_pos v)

lemma ladder_prime (K : Type) [Field K] [NumberField K] :
    Ladder (fun v : FinitePrime K => log (q v)) :=
  ⟨fun v => log_pos (by exact_mod_cast (band K).two_le v),
    fun y => (EarlyReady.finite K y).subset (fun v => (time_prime_le v y).mp)⟩

section

variable {d : FinitePrime K → ℝ} (hd : ∀ v, 0 < d v)
include hd

lemma prod_front (y : ℝ) :
    (∏ᶠ v, if (q v : ℝ) ≤ exp y then d v else 1) =
      exp (front (fun v => log (q v)) (fun v => log (d v)) y) := by
  have g := ladder_prime K
  simp_rw [← time_prime_le]
  rw [g.front_self, Real.exp_sum, finprod_eq_prod_of_mulSupport_subset _ (s := g.top y)]
  · exact Finset.prod_congr rfl fun v hv => by rw [ite_eq_left (g.mem_top.mp hv), exp_log (hd v)]
  · exact fun v hv => g.mem_top.mpr (by_contra fun e => hv (ite_eq_right e))

end

namespace EarlyReady

variable {m : ℂ → ℝ} {d : ℝ} {X : Points ℚ} (h : EarlyReady A m d X)
include h

lemma markings : ∃! m, Marks A.euler m := exists_marks h.good h.euler

lemma scale_pos : 0 < scale A := div_pos (by positivity) h.pos

lemma product_eq :
    product A = fun y => exp (front (fun v => log (q v)) (fun v => log (A.normalized v 1)) y) :=
  funext fun y => prod_front (fun v => h.good.normalized_pos v one_pos) y

lemma product_pos (y : ℝ) : 0 < product A y := by rw [h.product_eq]; positivity

lemma ratio_pos {y : ℝ} (hy : 0 < y) : 0 < ratio A y :=
  div_pos (h.product_pos _) (mul_pos h.scale_pos (pow_pos hy _))

lemma log_ratio' {y : ℝ} (hy : 0 < y) :
    log (ratio A y) =
      front (fun v => log (q v)) (fun v => log (A.normalized v 1)) y -
      (log (scale A) + A.rank * log y) := by
  have := h.scale_pos
  rw [ratio, log_div (h.product_pos y).ne' (by positivity),
    log_mul this.ne' (by positivity), log_pow,h.product_eq, log_exp]

lemma log_ratio {y : ℝ} (hy : 0 < y) :
    Real.log (ratio A y) =
      (∑ᶠ v : FinitePrime K, if (q v : ℝ) ≤ Real.exp y then Real.log (A.normalized v 1) else 0) -
      (Real.log (scale A) + A.rank * Real.log y) := by
  simp_rw [h.log_ratio' hy, front, time_prime_le]

private lemma log_scale :
    log (scale A) = A.rank * γ + A.tau / 2 * log 2 - log A.B := by
  rw [scale, log_div (by positivity) h.pos.ne', log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_exp]

lemma measurable : Measurable (error A) := by
  have p : Measurable (product A) := by
    rw [h.product_eq]
    exact ((ladder_prime K).measurable_front _).exp
  unfold error ratio
  fun_prop

lemma bounded {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, ∀ y ∈ Set.Icc a b, ‖error A y‖ ≤ C := by
  obtain ⟨C,k⟩ := (ladder_prime K).bounded_front (fun v => log (A.normalized v 1)) b
  have u : ContinuousOn (fun y => log (scale A) + A.rank * log y) (Set.Icc a b) := by
    fun_prop (disch := exact fun _ hy => (ha.trans_le hy.1).ne')
  obtain ⟨D,j⟩ := isCompact_Icc.exists_bound_of_continuousOn u
  refine ⟨b*(C+D), fun y hy => ?_⟩
  have yp := ha.trans_le hy.1
  rw [error,h.log_ratio' yp,norm_mul, Real.norm_of_nonneg yp.le]
  exact mul_le_mul hy.2 ((norm_sub_le ..).trans (add_le_add (k y hy.2) (j y hy)))
    (by positivity) (yp.le.trans hy.2)

lemma marksX : Marks X.euler m := Cut.marks_of_same h.sameL h.marks

private lemma beaconX : Beacon q (tones X.euler) m :=
  ⟨radio h.goodX h.eulerX h.marksX, h.left⟩

lemma carrierX : Carrier q (tones X.euler) := h.beaconX.toCarrier

private lemma chord : Chord (time q) (ear q (tones X.euler)) m d :=
  strike h.beaconX (marks_conj h.goodX h.eulerX h.marksX) h.taut

lemma shoal : Shoal m d := h.chord.shoal

private lemma leadingX : X.euler.HasLeading A.rank A.B := by
  obtain ⟨f,a,e,r⟩ := h.leading
  exact ⟨f,a,fun z hz => (e z hz).trans (h.sameL z hz).symm,r⟩

private lemma crossing : Crossing h.chord (-log A.B) :=
  keel h.goodX h.chord h.leadingX h.center

lemma displacement {y : ℝ} (hy : 0 < y) :
    error A y - centered (time q) (ear q (tones X.euler)) (m 0) (-log A.B) y =
      (compensation A y).re := by
  have eq : (A.tau : ℂ) / 2 * log 2 = ((A.tau / 2 * log 2 : ℝ) : ℂ) := by push_cast; rfl
  have e := Liner.track_eq h.goodX h.good h.sameL
  unfold Liner.track at e
  rw [error,h.log_ratio hy,h.log_scale, centered, drift, h.center, e, compensation,
    ← stream_re (band K)]
  simp only [eq, Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma lees : Lees m d (error A) := by
  refine h.crossing.lees.perturb h.measurable (h.bounded zero_lt_one) ?_
  have t : Tendsto (fun y => (compensation A y).re) atTop (𝓝 0) :=
    (Complex.continuous_re.tendsto 0).comp h.correction
  exact t.congr' ((eventually_gt_atTop 0).mono (fun _ hy => (h.displacement hy).symm))

private lemma radio_wake (C : ℝ) :
    wake (time q) (ear q (tones X.euler)) (m 0) C =
      fun y => step X y - A.rank * y + C := by
  funext y; simp [h.center,wake,step,front,atom_re]

lemma quiet (C : ℝ) : Quiet (fun y => step X y - A.rank * y + C) := by
  rw [← h.radio_wake C]; exact quiet_wake h.carrierX _ _

lemma precise :
    ∃ C : ℝ,
      let F := fun y => step X y - A.rank * y + C
      Banker h.shoal F ∧
      (fun y => error A y - F y - (compensation A y).re) =O[atTop] fun y => y⁻¹ := by
  obtain ⟨C,b,t⟩ := h.crossing.precise
  rw [h.radio_wake C] at b t
  refine ⟨C,b,Filter.EventuallyEq.trans_isBigO ?_ t⟩
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [← h.displacement hy]; ring

lemma banker :
    ∃ C : ℝ,
      let F := fun y => step X y - A.rank * y + C
      Banker h.shoal F ∧ Tendsto (error A - F) atTop (𝓝 0) := by
  obtain ⟨C,b,k⟩ := h.precise
  refine ⟨C,b,?_⟩
  have t : Tendsto (fun y => (compensation A y).re) atTop (𝓝 0) :=
    (Complex.continuous_re.tendsto 0).comp h.correction
  simpa [Pi.sub_def] using (k.trans_tendsto tendsto_inv_atTop_zero).add t

end EarlyReady

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
