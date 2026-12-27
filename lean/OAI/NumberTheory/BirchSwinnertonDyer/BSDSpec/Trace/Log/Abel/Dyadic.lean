module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Basic
import Mathlib.Analysis.PSeries

/-!
# Using mean square cancellation

From the second moment bound of Sharp, a majorant for partial
summation, and one exceptional set for the boundary term.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Abel

open Sums MeasureTheory Real Set Filter

def rms (d : ℕ → ℂ) (x : ℝ) :=
  √((∫ y in Ioc x (2*x), ‖S d 0 0 y‖^2) / x)

structure Input (d : ℕ → ℂ) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  moment : ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → rms d x ≤ C * x^(D+ε)

variable (d : ℕ → ℂ) {D ε x : ℝ}

def R (d : ℕ → ℂ) (x : ℝ) := 1 + rms d x

lemma rms_nonneg (x : ℝ) : 0 ≤ rms d x := sqrt_nonneg _
lemma R_pos (x : ℝ) : 0 < R d x := add_pos_of_pos_of_nonneg zero_lt_one (rms_nonneg d x)

lemma int_pow (hx : 0 < x) (k : ℕ) :
    IntegrableOn (fun y ↦ ‖S d 0 0 y‖^k) (Ioc x (2*x)) := by
  obtain ⟨C,hC⟩ := S_bound d 0 0 le_rfl (2*x)
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((S_measurable d 0 0).norm.pow_const _).aestronglyMeasurable (C^k) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC _ (hx.trans hy.1).le hy.2) k

lemma int_S (hx : 0 < x) :
    IntegrableOn (fun y ↦ ‖S d 0 0 y‖) (Ioc x (2*x)) := by simpa using int_pow d hx 1

lemma sq_le (hx : 0 < x) :
    (∫ y in Ioc x (2*x), ‖S d 0 0 y‖^2) ≤ x * R d x ^ 2 := by
  rw [← div_le_iff₀' hx]
  calc
    _ = rms d x ^ 2 := (sq_sqrt (by positivity)).symm
    _ ≤ _ := pow_le_pow_left₀ (rms_nonneg d _) (le_add_of_nonneg_left zero_le_one) _

lemma abs_le (hx : 0 < x) :
    (∫ y in Ioc x (2*x), ‖S d 0 0 y‖) ≤ x * R d x := by
  let r := R d x
  have hc : IntegrableOn (fun _ ↦ r^2) (Ioc x (2*x)) := integrableOn_const measure_Ioc_lt_top.ne
  apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ) < 2) (R_pos d x))
  rw [← integral_mul_const]
  calc
    _ ≤ ∫ y in Ioc x (2*x), ‖S d 0 0 y‖^2 + r^2 :=
      setIntegral_mono_on ((int_S d hx).mul_const _) ((int_pow d hx 2).add hc)
        measurableSet_Ioc (fun y _ ↦ by nlinarith [sq_nonneg (‖S d 0 0 y‖ - R d x)])
    _ ≤ x * r^2 + x * r^2 := by
      rw [integral_add (int_pow d hx 2) hc, setIntegral_const, volume_real_Ioc,
        show 2*x-x = x by ring, max_eq_left hx.le, smul_eq_mul]
      exact add_le_add_left (sq_le d hx) _
    _ = _ := by unfold r; ring

def dy (j : ℕ) : ℝ := 2^(j+1)
lemma dy_ge (j : ℕ) : 2 ≤ dy j := by
  simpa [dy] using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ j+1 by omega)

lemma dy_cover : Ioi (2 : ℝ) ⊆ ⋃ j, Ioc (dy j) (2*dy j) := by
  have ht : Tendsto dy atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
  intro y hy
  change 2 < y at hy
  have he := (ht.eventually (eventually_ge_atTop y)).exists
  have h := Nat.find_spec he
  cases hn : Nat.find he with
  | zero => rw [hn] at h; exact (hy.not_ge (by simpa [dy] using h)).elim
  | succ j =>
    refine mem_iUnion.mpr ⟨j, lt_of_not_ge (Nat.find_min he (by omega)), ?_⟩
    rw [hn, dy, pow_succ'] at h
    exact h

lemma summable_dy (hε : 0 < ε) : Summable fun j ↦ dy j ^ (-ε) := by
  have ht : (2:ℝ)^(-ε) < 1 := by
    simpa using rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) (neg_neg_of_pos hε)
  refine ((summable_geometric_of_lt_one (by positivity) ht).mul_right ((2:ℝ)^(-ε))).congr
    fun j ↦ ?_
  rw [dy, ← pow_succ, ← rpow_mul_natCast (by norm_num), mul_comm, rpow_natCast_mul (by norm_num)]

variable {d}

lemma Input.R_le (h : Input d D) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → R d x ≤ C * x^(D+ε) := by
  obtain ⟨C,hC,hb⟩ := h.moment ε hε
  refine ⟨1+C, by positivity, fun x hx ↦ ?_⟩
  rw [add_mul, one_mul, R]
  exact add_le_add (one_le_rpow (by linarith) (add_nonneg h.nonneg hε.le)) (hb x hx)

def major (d : ℕ → ℂ) (σ y : ℝ) := y^(-σ-1) * ‖S d 0 0 y‖

lemma Input.integrable_major (h : Input d D) {σ : ℝ} (hs : D < σ) :
    IntegrableOn (major d σ) (Ioi (2:ℝ)) := by
  let ε := (σ-D)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hs)
  obtain ⟨C,hC,hb⟩ := h.R_le hε
  have loc (x : ℝ) (hx : 2 ≤ x) :
      IntegrableOn (major d σ) (Ioc x (2*x)) ∧
      (∫ y in Ioc x (2*x), ‖major d σ y‖) ≤ C * x^(-ε) := by
    have hx0 : 0 < x := by positivity
    have ht := (int_S d hx0).const_mul (x ^ (-σ-1))
    have hm : Measurable (major d σ) :=
      (measurable_id.pow_const _).mul (S_measurable d 0 0).norm
    have hpt (y) (hy : y ∈ Ioc x (2*x)) :
        ‖major d σ y‖ ≤ x ^ (-σ-1) * ‖S d 0 0 y‖ := by
      have hy0 := hx0.trans hy.1
      rw [major, Real.norm_of_nonneg (by positivity)]
      gcongr ?_ * _
      exact rpow_le_rpow_of_nonpos hx0 hy.1.le (by linarith [h.nonneg])
    have hint : IntegrableOn (major d σ) (Ioc x (2*x)) :=
      ht.mono' hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono hpt)
    refine ⟨hint, (setIntegral_mono_on hint.norm ht measurableSet_Ioc hpt).trans ?_⟩
    rw [integral_const_mul]
    calc
      _ ≤ x ^ (-σ-1) * (x * (C * x^(D+ε))) :=
        mul_le_mul_of_nonneg_left
          ((abs_le d hx0).trans (mul_le_mul_of_nonneg_left (hb x hx) hx0.le)) (by positivity)
      _ = _ := by
        rw [show -ε = -σ-1+1+(D+ε) by dsimp [ε]; ring, rpow_add hx0 (-σ-1+1),
          rpow_add hx0 (-σ-1), rpow_one]
        ring
  exact (integrableOn_iUnion_of_summable_integral_norm
    (fun j ↦ (loc _ (dy_ge j)).1)
    (.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ (loc _ (dy_ge j)).2) ((summable_dy hε).mul_left C))).mono_set dy_cover

def exceptional (d : ℕ → ℂ) (x : ℝ) :=
  Ioc x (2*x) ∩ {y | log x * R d x < ‖S d 0 0 y‖}

lemma exceptional_meas (d : ℕ → ℂ) (x : ℝ) : MeasurableSet (exceptional d x) :=
  measurableSet_Ioc.inter (measurableSet_lt measurable_const (S_measurable _ _ _).norm)

/-- Chebyshev. -/
lemma exceptional_small (d : ℕ → ℂ) (hx : 2 ≤ x) :
    IntegrableOn (fun y ↦ y⁻¹) (exceptional d x) ∧
    (∫ y in exceptional d x, ‖y⁻¹‖) ≤ 1 / (log x)^2 := by
  have hx0 : 0 < x := by positivity
  have hl : 0 < log x := log_pos (by linarith)
  have hr := R_pos d x
  have hi : IntegrableOn (fun y ↦ y⁻¹) (exceptional d x) := by
    have hc : ContinuousOn (fun y ↦ y⁻¹) (Icc x (2*x)) :=
      continuousOn_id.inv₀ (fun y hy ↦ (hx0.trans_le hy.1).ne')
    exact hc.integrableOn_Icc.mono_set (inter_subset_left.trans Ioc_subset_Icc_self)
  refine ⟨hi, ?_⟩
  have hsub : exceptional d x ⊆ Ioc x (2*x) := inter_subset_left
  have hsq := int_pow d hx0 2
  apply le_of_mul_le_mul_left _ (show 0 < x * (log x * R d x)^2 by positivity)
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ y in exceptional d x, ‖S d 0 0 y‖^2 := by
      apply setIntegral_mono_on (hi.norm.const_mul _) (hsq.mono_set hsub) (exceptional_meas ..)
      intro y hy
      have hy0 := hx0.trans hy.1.1
      rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_iff₀ hy0,
        mul_comm _ y]
      have hxy : log x * R d x < ‖S d 0 0 y‖ := hy.2
      exact mul_le_mul hy.1.1.le (pow_le_pow_left₀ (by positivity) hxy.le _)
        (by positivity) hy0.le
    _ ≤ ∫ y in Ioc x (2*x), ‖S d 0 0 y‖^2 :=
      setIntegral_mono_set hsq (.of_forall fun _ ↦ sq_nonneg _) (.of_forall fun _ hy ↦ hsub hy)
    _ ≤ x * R d x ^ 2 := sq_le d hx0
    _ = _ := by field_simp

/-- Pointwise control needed for the boundary term. -/
def Boundary (d : ℕ → ℂ) (a : ℝ) (l : Filter ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C > (0:ℝ), ∀ᶠ y in l, ‖S d 0 0 y‖ ≤ log y * (C * y^(a+ε))

lemma Input.outside (h : Input d D) :
    ∃ E ⊆ Ici (2:ℝ), MeasurableSet E ∧ IntegrableOn (fun y ↦ y⁻¹) E ∧
      Boundary d D (atTop ⊓ principal (Eᶜ)) := by
  refine ⟨⋃ j, exceptional d (dy j), iUnion_subset fun j y hy ↦ (dy_ge j).trans hy.1.1.le,
    MeasurableSet.iUnion (fun _ ↦ exceptional_meas ..), ?_, ?_⟩
  · refine integrableOn_iUnion_of_summable_integral_norm
      (fun j ↦ (exceptional_small d (dy_ge j)).1)
      (.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun j ↦ (exceptional_small d (dy_ge j)).2) ?_)
    have ht : Summable (fun j : ℕ ↦ 1 / ((j+1 : ℕ):ℝ)^2) :=
      (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by norm_num))
    simpa only [dy, log_pow, mul_pow, div_div] using ht.div_const ((log 2)^2)
  · intro ε hε
    obtain ⟨C,hC,hb⟩ := h.R_le hε
    refine ⟨C,hC, ?_⟩
    rw [eventually_inf_principal]
    filter_upwards [eventually_gt_atTop 2] with y hy
    intro hn
    obtain ⟨j,hj⟩ := mem_iUnion.mp (dy_cover hy)
    have hdy := dy_ge j
    calc
      _ ≤ log (dy j) * R d (dy j) := not_lt.mp fun hl ↦ hn (mem_iUnion.mpr ⟨j,hj,hl⟩)
      _ ≤ _ := mul_le_mul (log_le_log (by positivity) hj.1.le)
        ((hb _ hdy).trans (mul_le_mul_of_nonneg_left
          (rpow_le_rpow (by positivity) hj.1.le (add_nonneg h.nonneg hε.le)) hC.le))
        (R_pos d _).le (log_nonneg (by linarith))

/-! ## Sharp input -/

structure Thresholds (d : ℕ → ℂ) (α D A : ℝ) : Prop extends Input d D where
  lo : α + 1/2 ≤ D
  mid : D ≤ A
  hi : A ≤ α + 1
  all : Boundary d A atTop

variable {α Z β : ℝ}

lemma gamma_two (hz : 0 ≤ Z) (hb : β ≤ 1) :
    gamma Z β 2 = min (1/2) (1 / (Z+1)) := by
  have hu : 0 < U Z β := by unfold U P; linarith
  rw [gamma, show P Z - 1 = Z+1 by unfold P; ring]
  refine le_antisymm (by exact min_le_min le_rfl (min_le_right ..))
    (le_min (min_le_left ..) (le_min ?_ (min_le_right ..)))
  rcases le_total Z 1 with h|h
  · apply (min_le_left ..).trans
    rw [le_div_iff₀ hu]; unfold U P; linarith
  · apply (min_le_right ..).trans
    rw [div_le_div_iff₀ (by positivity) hu]
    unfold U P
    nlinarith

lemma thresholds (ha : 0 ≤ α) (hz : 0 ≤ Z) (hb : β ≤ maxBeta Z)
    (h : Sharp d α 0 0 Z β) :
    Thresholds d α (α+1-min (1/2) (1 / (Z+1))) (α+1-1 / U Z β) := by
  obtain ⟨hb,hb'⟩ := le_min_iff.mp hb
  have hu : 2 ≤ U Z β := by unfold U P; linarith
  have hlo : α + 1/2 ≤ α+1-min (1/2) (1 / (Z+1)) := by
    linarith [min_le_left (1/2) (1 / (Z+1))]
  refine ⟨⟨(by positivity : 0 ≤ α + 1/2).trans hlo, ?_⟩, hlo, ?_,
    sub_le_self _ (by positivity), ?_⟩
  · intro ε hε
    obtain ⟨C,hC,h⟩ := h.moment 2 le_rfl ε hε
    refine ⟨C,hC, fun x hx ↦ ?_⟩
    simpa only [intervalIntegral.integral_of_le (by linarith : x ≤ 2*x),
      Real.rpow_two, rms, ← sqrt_eq_rpow, gamma_two hz hb'] using h x hx
  · gcongr ?_ - ?_
    exact le_min (one_div_le_one_div_of_le (by norm_num) hu)
      (one_div_le_one_div_of_le (by positivity) (by unfold U P; linarith))
  · intro ε hε
    obtain ⟨C,hC,h⟩ := h.point ε hε
    refine ⟨C,hC, ?_⟩
    filter_upwards [eventually_ge_atTop 2, tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
      with x hx hx' using (h x hx).trans (le_mul_of_one_le_left (by positivity) hx')

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Abel
