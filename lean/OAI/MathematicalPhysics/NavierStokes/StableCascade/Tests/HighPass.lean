module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.Insertion
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.View
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.BeaconRegistration.Soft
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Basic
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak readings on test windows

Interface to sensing.

* `Marker`: ordinary tests cheaply recovered (specification;
  proved via `test_window`).
* Causal high-pass filter turns weak readings into raw primitives.
* Session application: `trial`.

## Ordinary tests
-/

open OAI.Analysis AsymptoticField.Hyperfinite
open AsymptoticField.SeparatedParameters
open AsymptoticField.ValuationHistory NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Tests
open AsymptoticField Set

open FrameRegistration
open scoped FastCol

variable [Scale] [p : Params] [HarmonicTransfer.FarApart]

variable [Width] [Instrument] [Beacon] [Registry] [Cuts]

/-- Price of the weighted ordinary coordinate when both windows
report small and the beacon scalar is small. -/
class Marker : Prop where
  limit (k : H) (s : SensingAperture.Stops) (hs : ti.col - margin.col ≤ s.strong)
    (hw : ∀ i, BeaconRegistration.Soft (SensingAperture.win s i) (resizeH (Registry.y k))
      (Real.exp (-0.94 * SensingAperture.gain i)))
    (hb : ‖(Beacon.beat k).sigma‖ ≤ SensingAperture.V (-0.04)) :
    ‖embed (extract k)‖ ≤ Real.exp (-0.69 * p.B 900)

end StableCascade.Tests

end


noncomputable section

namespace StableCascade.Tests
open scoped FastNormed

namespace HP

/-!
## Finite lemma

Difference of order `2*m` with the **middle**
coefficient normalized to 1. Evaluate at quadratic shifts toward the
past so 1. it still cancels degree `< m`, 2. we can charge outputs by
the price effective at the time of output, without regularizing jumps
in the price or charging any future inputs. Also average smoothly
in dilation: all but the center tap then use only weak data.

`P` is both the high-pass of the iterated primitive and the iterated
primitive of the high-pass. In estimating it at `t`, the iterated
primitive may be taken with basepoint `t`. This locality bounds
high orders and keeps supports tightly.
-/

section
open _root_.MeasureTheory Filter Topology Set

/-! ### Difference coefficients

The middle tap has index `m`, coefficient `1` and speed `0`. -/

abbrev indices (m : ℕ) := Finset.range (2 * m + 1)

def binom (m j : ℕ) : ℝ := (-1) ^ (2 * m - j) * (2 * m).choose j

def coeff (m j : ℕ) := binom m j / binom m m
def speed (m j : ℕ) := (-(m : ℝ) + j) ^ 2

variable {m j : ℕ}

theorem binom_ne (m) : binom m m ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

theorem coeff_center (m) : coeff m m = 1 := div_self (binom_ne _)

theorem coeff_le (m j) : |coeff m j| ≤ 1 := by
  rw [coeff, abs_div, div_le_one (abs_pos.mpr (binom_ne m))]
  simp [binom]
  simpa using Nat.choose_le_middle j (2 * m)

theorem speed_nonneg (m j) : 0 ≤ speed m j := sq_nonneg _

theorem speed_le (hj : j ∈ indices m) : speed m j ≤ (m : ℝ) ^ 2 := by
  have h : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h' : (j : ℝ) ≤ 2 * m := by exact_mod_cast h
  exact sq_le_sq' (by linarith) (by linarith)

theorem speed_one (hj : j ≠ m) : 1 ≤ speed m j := by
  rw [speed, one_le_sq_iff_one_le_abs, le_abs]
  rcases Nat.lt_or_gt_of_ne hj with h | h
  · have : (j : ℝ) + 1 ≤ m := by exact_mod_cast h
    right; linarith
  · have : (m : ℝ) + 1 ≤ j := by exact_mod_cast h
    left; linarith

theorem cancels {l : ℕ} (hl : l < m) :
    ∑ j ∈ indices m, coeff m j * speed m j ^ l = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (show 2 * l < 2 * m by omega)) (-(m : ℝ))
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [coeff, div_mul_eq_mul_div, ← Finset.sum_div]
  refine div_eq_zero_iff.mpr (.inl ?_)
  simpa [zsmul_eq_mul, indices, speed, binom, pow_mul] using h

/-! ### Dilation bump -/

section
open Real (smoothTransition)
open Real.smoothTransition

def ρ (x : ℝ) := smoothTransition (2 - x) - smoothTransition (1 - x)

theorem ramp_cont (a : ℝ) : Continuous (fun x => smoothTransition (a - x)) :=
  Real.smoothTransition.continuous.comp (by fun_prop)

theorem ρ_cont : Continuous ρ := (ramp_cont _).sub (ramp_cont _)

theorem ρ_bound (x) : ‖ρ x‖ ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (nonneg _) (le_one _) (nonneg _) (le_one _)

theorem ρ_support : Function.support ρ ⊆ Ico (0 : ℝ) 2 := by
  intro x hx
  change ρ x ≠ 0 at hx
  constructor
  · by_contra! h
    exact hx (by rw [ρ, one_of_one_le (by linarith), one_of_one_le (by linarith), sub_self])
  · by_contra! h
    exact hx (by rw [ρ, zero_of_nonpos (by linarith), zero_of_nonpos (by linarith), sub_self])

open intervalIntegral in
theorem ρ_int : ∫ x in (0 : ℝ)..2, ρ x = 1 := by
  have h := Real.smoothTransition.continuous.intervalIntegrable (μ := volume)
  unfold ρ
  rw [intervalIntegral.integral_sub ((ramp_cont _).intervalIntegrable ..)
      ((ramp_cont _).intervalIntegrable ..),
    integral_comp_sub_left, integral_comp_sub_left, sub_zero, sub_zero, sub_self,
    integral_interval_sub_interval_comm' (h ..) (h ..) (h ..),
    integral_congr (g := fun _ => 1), integral_congr (g := fun _ => 0) (b := 0)]
  · norm_num
  · rw [uIcc_of_le (by norm_num)]
    exact fun _ hx => zero_of_nonpos hx.2
  · rw [uIcc_of_le (by norm_num)]
    exact fun _ hx => one_of_one_le hx.1

end

/-! ### Iterated primitives -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Cad E)

def Q (b : ℝ) : ℕ → ℝ → E
  | 0 => f
  | r + 1 => fun y => ∫ s in b..y, Q b r s

theorem Q_ii b r (a c : ℝ) : IntervalIntegrable (Q f b r) volume a c := by
  induction r generalizing a c with
  | zero => exact f.intervalIntegrable ..
  | succ _ ih => exact (intervalIntegral.continuous_primitive ih b).intervalIntegrable ..

theorem Q_cont b r : Continuous (Q f b (r + 1)) :=
  intervalIntegral.continuous_primitive (Q_ii f b r) b

theorem Q_translate b r u y :
    Q f b (r + 1) y = Q f b (r + 1) u + ∫ s in u..y, Q f b r s :=
  (intervalIntegral.integral_add_adjacent_intervals (Q_ii ..) (Q_ii ..)).symm

/-- The difference of primitives differing only in basepoint has polynomial
dependence on the input shift. So we still have cancellation even
after additional powers up to the allotted degree. We use a direct
induction instead of making an explicit polynomial. -/
theorem cancel_difference (a b t : ℝ) (r l : ℕ) (hr : r + l ≤ m) (x : ℝ) :
    ∑ j ∈ indices m, (coeff m j * speed m j ^ l) •
      (Q f a r (speed m j * x + t) - Q f b r (speed m j * x + t)) = 0 := by
  let d k s := Q f a k s - Q f b k s
  let C l j := coeff m j * speed m j ^ l
  change ∑ j ∈ _, C l j • d r _ = _
  have cont k : Continuous (d k) := by
    cases k
    · simp [d, Q]; exact continuous_const
    · exact (Q_cont ..).sub (Q_cont ..)
  induction r generalizing l x with
  | zero => simp [d, Q]
  | succ r ih =>
    have step y : d (r + 1) (y * x + t) = d (r + 1) t + y • ∫ s in 0..x, d r (y * s + t) := by
      rw [intervalIntegral.smul_integral_comp_mul_add, mul_zero, zero_add]
      unfold d
      rw [intervalIntegral.integral_sub (Q_ii ..) (Q_ii ..),
        Q_translate f a r t (y * x + t), Q_translate f b r t (y * x + t)]
      exact add_sub_add_comm ..
    have term j : C l j • d (r + 1) (speed m j * x + t) =
        C l j • d (r + 1) t +
        ∫ s in 0..x, C (l + 1) j • d r (speed m j * s + t) := by
      rw [step, smul_add, intervalIntegral.integral_smul, smul_smul]
      dsimp [C]
      rw [pow_succ, mul_assoc]
    simp_rw [term]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul,
      show ∑ j ∈ indices m, C l j = 0 from cancels (by omega),
      ← intervalIntegral.integral_finsetSum]
    · simp [ih (l + 1) (by omega)]
    · exact fun j _ => (continuous_const.smul ((cont r).comp (by fun_prop))).intervalIntegrable ..

/-! ### The filter: localization and estimates -/

def width (m : ℕ) (h : ℝ) := (m : ℝ) ^ 2 * (2 * h)

theorem width_nonneg (m : ℕ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ width m h := by
  unfold width; positivity

def K (m : ℕ) (h : ℝ) (g : ℝ → E) (t : ℝ) :=
  ∫ x in (0 : ℝ)..2, ρ x • ∑ j ∈ indices m, coeff m j • g (t - speed m j * h * x)

def P (m : ℕ) (h : ℝ) (r : ℕ) := K m h (Q f 0 r)

variable {h : ℝ}

theorem localize (t : ℝ) {r} (hr : r ≤ m) :
    P f m h r t = K m h (Q f t r) t := by
  unfold P K
  apply intervalIntegral.integral_congr
  intro x _
  have a := cancel_difference f 0 t t r 0 (by simpa) (-h * x) (m := m)
  simp only [pow_zero, mul_one, show ∀ y, y * (-h * x) + t = t - y * h * x by intro; ring,
    smul_sub, Finset.sum_sub_distrib, sub_eq_zero] at a
  dsimp only; rw [a]

theorem norm_sum_coeff {v : ℕ → E} {B : ℝ}
    (hb : ∀ j ∈ indices m, ‖v j‖ ≤ B) :
    ‖∑ j ∈ indices m, coeff m j • v j‖ ≤ (2 * m + 1) * B := by
  refine (norm_sum_le_of_le _ fun j hj =>
    AsymptoticField.um_smul_left (coeff_le ..) (hb j hj)).trans ?_
  simp [indices]

theorem K_norm (hh : 0 ≤ h) {g : ℝ → E} {t B : ℝ}
    (hb : ∀ u ∈ Icc (t - width m h) t, ‖g u‖ ≤ B) :
    ‖K m h g t‖ ≤ ((2 : ℝ) * m + 1) * B * 2 := by
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (2 * m + 1) * B) ?_)
  · norm_num
  rw [uIoc_of_le (by norm_num)]
  intro x hx
  refine AsymptoticField.um_smul_left (ρ_bound _) (norm_sum_coeff fun j hj => hb _ ?_)
  have h1 := speed_nonneg m j
  have hx0 := hx.1
  refine ⟨sub_le_sub_left ?_ _, sub_le_self _ (by positivity)⟩
  rw [width, mul_comm 2, ← mul_assoc]
  gcongr
  · exact speed_le hj
  · exact hx.2

theorem P_norm (hh : 0 ≤ h) {t B : ℝ}
    (hb : ∀ u ∈ Icc (t - width m h) t, ‖∫ s in t..u, f s‖ ≤ B)
    (j : ℕ) (hj : j < m) :
    ‖P f m h (j + 1) t‖ ≤ width m h ^ j * (2 * (2 * m + 1) * B) := by
  have hw := width_nonneg m hh
  have hb0 := (norm_nonneg _).trans (hb t ⟨sub_le_self _ hw, le_rfl⟩)
  rw [localize f t hj]
  refine (K_norm (B := B * width m h ^ j) hh ?_).trans_eq (by ring)
  clear hj
  induction j with
  | zero => simpa only [Q, pow_zero, mul_one]
  | succ j ih =>
    intro u hu
    rw [Q, pow_succ, ← mul_assoc]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * width m h ^ j) ?_).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · rw [uIoc_of_ge hu.2]
      exact fun _ hv => ih _ ⟨hu.1.trans hv.1.le, hv.2⟩
    · exact abs_le.mpr (by constructor <;> linarith [hu.1, hu.2])

theorem P_off (hh : 0 ≤ h) {t : ℝ}
    (hz : ∀ u ∈ Icc (t - width m h) t, f u = 0)
    {r : ℕ} (hr : r ≤ m) :
    P f m h r t = 0 := by
  cases r with
  | zero =>
    exact norm_le_zero_iff.mp ((K_norm hh (B := 0)
      (fun _ hu => norm_le_zero_iff.mpr (hz _ hu))).trans (by simp))
  | succ j =>
    refine norm_le_zero_iff.mp ((P_norm f hh (B := 0) ?_ j hr).trans (by simp))
    intro u hu
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · rw [uIcc_of_ge hu.2]
      exact fun _ hv => hz _ ⟨hu.1.trans hv.1, hv.2⟩

/-! ### The `P` really are primitives -/

theorem box {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [T2Space X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {S : Set X} (hS : IsCompact S) {x : X → ℝ} (hx : Continuous x) (j : ℕ)
    {c : ℝ} :
    IntegrableOn (fun z => c • Q f 0 j (x z)) S μ := by
  refine IntegrableOn.continuousOn_smul ?_ continuousOn_const hS
  cases j with
  | zero =>
    exact .of_bound hS.measure_lt_top
      (f.stronglyMeasurable.comp_measurable hx.measurable).aestronglyMeasurable ‖f‖
      (.of_forall fun _ => f.norm_apply_le _)
  | succ j =>
    exact ((Q_cont ..).comp hx).continuousOn.integrableOn_compact hS

theorem P_prim (hh : 0 ≤ h) (hz : ∀ u ≤ 0, f u = 0) (r : ℕ) (t : ℝ) :
    P f m h (r + 1) t = ∫ s in (0 : ℝ)..t, P f m h r s := by
  have vz j u (hu : u ≤ 0) : Q f 0 j u = 0 := by
    induction j generalizing u with
    | zero => exact hz u hu
    | succ j ih =>
      rw [Q]
      dsimp only
      rw [intervalIntegral.integral_congr (g := fun _ => 0)]
      · simp
      · rw [uIcc_of_ge hu]
        exact fun _ hs => ih _ hs.2
  unfold P K
  rw [intervalIntegral_intervalIntegral_swap]
  swap
  · apply IntegrableOn.mono_set _ (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    have compact : IsCompact (uIcc 0 t ×ˢ uIcc (0 : ℝ) 2) :=
      isCompact_uIcc.prod isCompact_uIcc
    refine IntegrableOn.continuousOn_smul ?_ ((ρ_cont.comp continuous_snd).continuousOn) compact
    refine integrable_finsetSum _ fun _ _ => ?_
    exact box f compact (by fun_prop) _
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num)]
  intro x hx
  dsimp only
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_sub_right,
      Q_translate f _ _ (0 - speed m j * h * x), vz _ _ (sub_nonpos.mpr
        (mul_nonneg (mul_nonneg (speed_nonneg ..) hh) hx.1)), zero_add]
  · intro j _
    rw [intervalIntegrable_iff']
    exact box f isCompact_uIcc (by fun_prop) _

/-! ### Action of the high-pass itself -/

def readout (t d : ℝ) := ∫ s in (0 : ℝ)..1, ρ ((t - s) / d) • f s

theorem tap (hf : Function.support f ⊆ Ioc (0 : ℝ) 1) (t : ℝ) {d : ℝ} (hd : 0 < d) :
    ∫ x in (0 : ℝ)..2, ρ x • f (t - d * x) = d⁻¹ • readout f t d := by
  let g s := ρ ((t - s) / d) • f s
  change _ = _ • ∫ s in (0 : ℝ)..1, g s
  have e x : ρ x • f (t - d * x) = g (t - d * x) := by
    unfold g
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ hd.ne']
  simp_rw [e]
  rw [intervalIntegral.integral_comp_sub_mul g hd.ne', mul_zero, sub_zero]
  congr 1
  rw [intervalIntegral.integral_eq_integral_of_support_subset,
    intervalIntegral.integral_eq_integral_of_support_subset]
  · intro s hs
    exact hf (right_ne_zero_of_smul (show g s ≠ 0 from hs))
  · intro s hs
    have h := ρ_support (left_ne_zero_of_smul (show g s ≠ 0 from hs))
    rw [mem_Ico, le_div_iff₀ hd, div_lt_iff₀ hd] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem readout_cont d : Continuous (fun t => readout f t d) := by
  unfold readout
  simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
  refine continuous_of_dominated ?_ ?_ (integrable_const ‖f‖) ?_
  · intro t
    exact (ρ_cont.comp (by fun_prop)).aestronglyMeasurable.smul
      f.stronglyMeasurable.aestronglyMeasurable
  · exact fun _ => .of_forall fun s => AsymptoticField.um_smul_left (ρ_bound _) (f.norm_apply_le s)
  · exact .of_forall fun _ => (ρ_cont.comp (by fun_prop)).smul continuous_const

variable [CompleteSpace E]

/-- The center tap is identity, the rest smoothed. Use `0⁻¹ = 0` to
keep the sum over all taps. -/
theorem P_zero_eq (hh : 0 < h) (hf : Function.support f ⊆ Ioc (0 : ℝ) 1) (t : ℝ) :
    P f m h 0 t = f t + ∑ j ∈ indices m,
      coeff m j • (speed m j * h)⁻¹ • readout f t (speed m j * h) := by
  rw [P, K]
  simp only [Q, Finset.smul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · have center : m ∈ indices m := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ center, ← Finset.add_sum_erase _ _ center,
      ← add_assoc]
    congr 1
    · simp [coeff_center, speed, intervalIntegral.integral_smul_const, ρ_int]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hp := zero_lt_one.trans_le (speed_one (Finset.mem_erase.mp hj).1)
    simp_rw [smul_comm (ρ _) (coeff m j)]
    rw [intervalIntegral.integral_smul, tap f hf _ (mul_pos hp hh)]
  · intro j _
    rw [intervalIntegrable_iff']
    refine IntegrableOn.continuousOn_smul ?_ ρ_cont.continuousOn isCompact_uIcc
    exact box f isCompact_uIcc (by fun_prop) 0

theorem P_zero_bound (hh : 0 < h) (hf : Function.support f ⊆ Ioc (0 : ℝ) 1) (t : ℝ)
    {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ d ∈ Icc h (width m h), ‖readout f t d‖ ≤ b) :
    ‖P f m h 0 t - f t‖ ≤ (2 * m + 1) * (h⁻¹ * b) := by
  rw [P_zero_eq f hh hf, add_sub_cancel_left]
  refine norm_sum_coeff fun j hj => ?_
  by_cases he : j = m
  · subst j
    simpa [speed] using mul_nonneg (inv_nonneg.mpr hh.le) hb
  have hp : h ≤ speed m j * h := le_mul_of_one_le_left hh.le (speed_one he)
  have hu : speed m j * h ≤ width m h :=
    mul_le_mul (speed_le hj) (by linarith) hh.le (sq_nonneg _)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (hh.le.trans hp)]
  exact mul_le_mul (inv_anti₀ hh hp) (hx _ ⟨hp, hu⟩) (norm_nonneg _) (by positivity)

/-! ### Finite lemma (ready to lift) -/

/-- Raw operator with full estimates, in a slot. `f` supported sufficiently
inside `[a,b]` to include the causal window at right. -/
structure Good (m : ℕ) (h a b : ℝ) (w : ℕ → Cad E) : Prop where
  prim : ∀ j < m, ∀ t, w (j + 1) t = ∫ s in 0..t, w j s
  support : ∀ j ≤ m, ∀ t, t ∉ Icc a b → w j t = 0
  price (t : ℝ) {B : ℝ}
    (hb : ∀ u ∈ Icc (t - width m h) t, ‖∫ s in t..u, f s‖ ≤ B)
    (j : ℕ) (hj : j < m) :
    ‖w (j + 1) t‖ ≤ width m h ^ j * (2 * (2 * m + 1) * B)
  weak (t : ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hx : ∀ d ∈ Icc h (width m h), ‖readout f t d‖ ≤ B) :
    ‖w 0 t - f t‖ ≤ (2 * m + 1) * (h⁻¹ * B)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem isCad_of {g : ℝ → E} {a b : ℝ} (hz : ∀ t ∉ Icc a b, g t = 0)
    (hc : Continuous (fun t => g t - f t)) :
    IsCad g where
  right t := by
    simpa using hc.continuousAt.continuousWithinAt.tendsto.add (f.right t)
  left t := by
    obtain ⟨l, hl⟩ := f.left t
    exact ⟨g t - f t + l, by simpa using hc.continuousAt.continuousWithinAt.tendsto.add hl⟩
  top := ⟨0, tendsto_const_nhds.congr' ((eventually_gt_atTop b).mono fun t ht =>
    (hz _ (fun h => ht.not_ge h.2)).symm)⟩
  bot := ⟨0, tendsto_const_nhds.congr' ((eventually_lt_atBot a).mono fun t ht =>
    (hz _ (fun h => ht.not_ge h.1)).symm)⟩

theorem high_pass (hh : 0 < h) {a b} (ha : 0 < a) (hb : b ≤ 1)
    (hf : ∀ t ∉ Icc a (b - width m h), f t = 0) :
    ∃ w, Good f m h a b w := by
  have hw := width_nonneg m hh.le
  have supp : Function.support f ⊆ Ioc (0 : ℝ) 1 := by
    intro t ht
    have h := not_not.mp (mt (hf t) ht)
    exact ⟨ha.trans_le h.1, h.2.trans ((sub_le_self _ hw).trans hb)⟩
  have hz t (ht : t ≤ 0) : f t = 0 := hf _ fun h => ha.not_ge (h.1.trans ht)
  have off {r} (hr : r ≤ m) t (ht : t ∉ Icc a b) : P f m h r t = 0 := by
    refine P_off f hh.le (fun u hu => hf _ fun h => ht ⟨h.1.trans hu.2, ?_⟩) hr
    linarith [h.2, hu.1]
  have cad (r) (hr : r ≤ m) : IsCad (P f m h r) := by
    induction r with
    | zero =>
      apply isCad_of f (off hr)
      simp only [P_zero_eq f hh supp, add_sub_cancel_left]
      exact continuous_finsetSum _ fun _ _ =>
        continuous_const.smul (continuous_const.smul (readout_cont ..))
    | succ r ih =>
      apply isCad_of 0 (off hr)
      simp only [Cad.zero_apply, sub_zero, P_prim f hh.le hz]
      exact intervalIntegral.continuous_primitive
        (Cad.intervalIntegrable (.mk _ (ih (Nat.le_of_succ_le hr)))) 0
  let w r : Cad E := if hr : r ≤ m then .mk _ (cad r hr) else 0
  have eq {r} (hr : r ≤ m) : ⇑(w r) = P f m h r := by simp [w, hr]; rfl
  refine ⟨w, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro j hj t; rw [eq hj, eq hj.le, P_prim f hh.le hz]
  · intro j hj t ht; rw [eq hj, off hj t ht]
  · intro t B hB j hj; rw [eq hj]; exact P_norm f hh.le hB _ hj
  · intro t B hB hx
    rw [eq (Nat.zero_le m)]
    exact P_zero_bound f hh supp t hB hx

end

/-!
## Upgrading weak smallness to through-memory cancellation

`oracle` prices the finite filter above. The weak tests all
use a slightly higher resolution than the kernel. The weak norm can be
zero, in which case the original history itself has the witness. The
entire argument takes only one calendar seam fraction (`pad`).

The through-primitive hypothesis allows a price varying with hypertime;
for each endpoint, we use only primitive bounds through the endpoint.
-/

open AsymptoticField Set

variable [Scale] [p : Params]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] public section

abbrev rate := p.S 204.01
abbrev pad : Hyper ℝ := margin / 100

/-- Weak test error `ε` through tapers, support and primitive budgets.
`rate` is the log frequency for weak tests. `g` prices primitives,
not necessarily internal — we need only pointwise pricing at each
hypertime. -/
structure Request (a b : Hyper ℝ) (g : Hyper ℝ → ℝ) (f : CCad E) (ε : ℝ) : Prop where
  pos : pad ≤ a
  end_le : b ≤ 1
  off : ∀ t ∉ Ico a (b - pad), f t = 0
  good : ∀ t, 0 < g t
  primitive : ∀ t ∈ Icc a b, ∀ u ∈ Icc 0 t,
    g t * ‖MCad.ii t.col u.col f‖ ≤ Real.exp (-p.B 511)
  test : ∀ u, Taper rate u → ‖MCad.ii 0 1 (u •ₜ f)‖ ≤ ε

end

/-! ### Width and fee slack -/

abbrev h := scalePower (-p.S 204.05)
abbrev W (i : ℕ) := width (jmax i) (h i)

theorem pad_pos : 0 < pad := div_pos margin_pos (by norm_num)

theorem jmax_le i : (jmax i : ℝ) ≤ scalePower (p.S 207) i :=
  Nat.floor_le (scalePower_pos ..).le

variable [Separated p]

theorem W_le : Ev i, W i ≤ scalePower (-p.S 204.1) i := by
  filter_upwards [holds_le_scalePower (p.S_pos 207) 2] with i hi
  unfold W width h
  have hx := scalePower_pos (p.S 207) i
  have hy := scalePower_pos (-p.S 204.05) i
  grw [jmax_le, hi]
  rw [sq, ← scalePower_add_apply, ← scalePower_add_apply, ← scalePower_add_apply]
  apply scalePower_mono; separate

theorem W_pad : Hyper.mk W ≤ pad := by
  rw [pad, le_div_iff₀ (by norm_num), margin]
  have he : Ev i, W i * 100 ≤ scalePower (-p.S 208) i := by
    filter_upwards [W_le, holds_le_scalePower (p.S_pos 207) 100] with i h h'
    refine (mul_le_mul h h' (by norm_num) (scalePower_pos ..).le).trans ?_
    rw [← scalePower_add_apply]
    apply scalePower_mono; separate
  transfer i [he]; exact he

theorem fee : Ev i, 2 * (2 * (jmax i : ℝ) + 1) ≤ scalePower (p.S 206) i := by
  filter_upwards [holds_le_scalePower (p.S_pos 207) 6] with i hi
  apply le_trans _ (scalePower_mono (a := p.S 207 + p.S 207) (by separate) _)
  rw [scalePower_add_apply]
  nlinarith [jmax_le i]

/-! ### Using weak tests -/

omit [Separated p] [Scale] [p : Params] in
theorem kernel_ramp (t d s : ℝ) (hp : 0 < d) :
    ρ ((t - s) / d) = Raw.ramp (t - d - d) d s - Raw.ramp (t - d) d s := by
  rw [ρ, Raw.ramp, Raw.ramp, Cad.mk_apply, Cad.mk_apply, abs_of_pos hp]
  unfold cramp.raw
  congr 2 <;> field_simp <;> ring

variable {f : CCad E} {F : RepresentativeSequence (Cad E)} {a b : Hyper ℝ} {g : Hyper ℝ → ℝ} {ε : ℝ}

/-- Cost of readouts: the dilation bump fits a taper, for *every*
shift scale in the high pass. Log cost of the weak test plus a
little slack to get an exact estimate before quotient. -/
theorem readout_bound (req : Request a b g f ε)
    (hf : Represents F f) {t : RepresentativeSequence ℝ} (ht : (Hyper.mk t).Moderate)
    {z : ℝ} (hz : ε ≤ Real.exp z) :
    Ev i, ∀ d ∈ Icc (h i) (W i), ‖readout (F i) (t i) d‖ ≤ scalePower (p.S 206 + z) i := by
  refine holds_all.mpr fun d => holds_imp.mpr fun hd => ?_
  have hl : Hyper.mk h ≤ Hyper.mk d := by transfer i [hd]; exact hd.1
  have hp : Ev i, 0 < d i := hd.mono fun i h => (scalePower_pos ..).trans_le h.1
  have hm : (Hyper.mk d).Moderate := by
    apply Hyper.slow_one.moderate.of_le (by transfer i [hp]; exact hp.le)
    have hW : Hyper.mk d ≤ Hyper.mk W := by transfer i [hd]; exact hd.2
    exact (hW.trans W_pad).trans (by unfold pad; linarith [margin_tiny])
  have big : Real.exp (-rate) ≤ ‖(Hyper.mk d).col‖ := by
    apply le_trans _ (norm_mono (cpowN_pos _).le
      ((Hyper.projectsTo_mk.mpr (represents_cpowN _)).le hm.represents hl))
    rw [norm_cpowN, Real.exp_le_exp]
    separate
  let u := ramp (Hyper.mk (t - d - d)) (Hyper.mk d) - ramp (Hyper.mk (t - d)) (Hyper.mk d)
  have hu : Taper rate u :=
    (taper_ramp ((ht.sub hm).sub hm) hm big).sub (taper_ramp (ht.sub hm) hm big)
  have readRep : Represents (fun i => readout (F i) (t i) (d i))
      (MCad.ii 0 1 (u •ₜ f)) := by
    refine (MCad.represents_ii Represents.zero Represents.one (represents_overlay
      ((represents_ramp (t - d - d) d).sub (represents_ramp (t - d) d)) hf)).congr ?_
    filter_upwards [hp] with i hi
    unfold readout
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [kernel_ramp _ _ _ hi]
    rfl
  exact growth_iff_le_scalePower.mp
    (readRep.norm_le_exp_iff.mp ((req.test _ hu).trans hz)) _ (lt_add_of_pos_left _ (p.S_pos _))

abbrev Ok (F : RepresentativeSequence (Cad E)) (a b : Hyper ℝ) (w : ℕ → ℕ → Cad E) :=
  Ev i, Good (F i) (jmax i) (h i) (a.seq i) (b.seq i) (w i)

variable {w : ℕ → ℕ → Cad E}

omit [Separated p] in
theorem off (ok : Ok F a b w) {t : RepresentativeSequence ℝ} (ht : Hyper.mk t ∉ Icc a b) :
    Ev i, ∀ j ≤ jmax i, w i j (t i) = 0 := by
  have hx : Ev i, t i ∉ Icc (a.seq i) (b.seq i) := by
    simp only [mem_Icc] at *
    transfer i [ht]; exact ht
  filter_upwards [ok, hx] with i hw hx j hj
  exact hw.support j hj _ hx

omit [Separated p] in
theorem Request.moderate (req : Request a b g f ε)
    {t : Hyper ℝ} (ht : t ∈ Icc a b) : t.Moderate :=
  Hyper.slow_one.moderate.of_le ((pad_pos.le.trans req.pos).trans ht.1) (ht.2.trans req.end_le)

theorem error (req : Request a b g f ε) (hf : Represents F f) (ok : Ok F a b w)
    {z : ℝ} (hz : ε ≤ Real.exp z) :
    (fun i => w i 0) - F ≼ scalePower (p.B 500 + z) := by
  refine MCad.growth_iff.mpr fun t => ?_
  by_cases ht : Hyper.mk t ∉ Icc a b
  · have hw : Represents (fun i => w i 0 (t i)) (f (Hyper.mk t)) := by
      rw [req.off _ (fun h => ht ⟨h.1, h.2.le.trans (sub_le_self _ pad_pos.le)⟩)]
      exact Represents.zero.congr ((off ok ht).mono fun i h => (h _ (Nat.zero_le _)).symm)
    exact (hw.sub (Rep.atMk hf t)).norm_le_exp_iff.mp (by simpa using (Real.exp_pos _).le)
  refine Growth.of_le_scalePower ?_
  filter_upwards [ok, readout_bound req hf (req.moderate (not_not.mp ht)) hz, fee]
    with i hw hx fee'
  change ‖w i 0 (t i) - F i (t i)‖ ≤ _
  apply (hw.weak _ (scalePower_pos ..).le hx).trans
  have inv : (h i)⁻¹ = scalePower (p.S 204.05) i := by
    rw [h, scalePower_neg, Pi.inv_apply, inv_inv]
  rw [inv, ← scalePower_add_apply]
  have ff : 2 * (jmax i : ℝ) + 1 ≤ scalePower (p.S 206) i :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans fee'
  apply (mul_le_mul_of_nonneg_right ff (scalePower_pos ..).le).trans
  rw [← scalePower_add_apply]
  apply scalePower_mono
  rw [← add_assoc, ← add_assoc, add_le_add_iff_right]
  separate

/-! ### Lift to witness

Every endpoint, uniformly through high orders, from finite `price`
and the two envelopes (`W_le` gives the rate; `fee` absorbs total loss). -/
theorem price (req : Request a b g f ε) (hf : Represents F f) (ok : Ok F a b w)
    (t : RepresentativeSequence ℝ) {z : ℝ} (hz : -Real.log (g (Hyper.mk t)) < z) :
    Ev i, ∀ j < jmax i, scalePower (p.S 204.1) i ^ j * ‖w i (j + 1) (t i)‖ ≤ scalePower z i := by
  by_cases ht : Hyper.mk t ∈ Icc a b
  swap
  · filter_upwards [off ok ht] with i hw j hj
    rw [hw _ hj, norm_zero, mul_zero]
    exact (scalePower_pos ..).le
  have through : Ev i, ∀ u ∈ Icc (t i - W i) (t i),
      ‖∫ s in t i..u, F i s‖ ≤ scalePower (-p.B 511 + z) i := by
    refine holds_all.mpr fun u => holds_imp.mpr fun hu => ?_
    have hu' : Hyper.mk u ∈ Icc 0 (Hyper.mk t) := by
      have hlo : Hyper.mk t - Hyper.mk W ≤ Hyper.mk u := by transfer i [hu]; exact hu.1
      exact ⟨(sub_nonneg.mpr ((W_pad.trans req.pos).trans ht.1)).trans hlo,
        by transfer i [hu]; exact hu.2⟩
    have price := req.primitive _ ht _ hu'
    have hm := req.moderate ht
    have hr := MCad.represents_ii
      (Hyper.projectsTo_mk.mp hm.represents)
      (Hyper.projectsTo_mk.mp (hm.of_le hu'.1 hu'.2).represents) hf
    refine (growth_iff_le_scalePower (a := -p.B 511 - Real.log (g (Hyper.mk t)))).mp
      (hr.norm_le_exp_iff.mp ?_) _ (add_lt_add_right hz _)
    rwa [Real.exp_sub, Real.exp_log (req.good _), le_div_iff₀' (req.good _)]
  filter_upwards [ok, through, fee, W_le] with i hw hb hc hd j hj
  apply (mul_le_mul_of_nonneg_left (hw.price _ hb j hj) (pow_nonneg (scalePower_pos ..).le _)).trans
  rw [← mul_assoc, ← mul_pow]
  have decay : scalePower (p.S 204.1) i * W i ≤ 1 :=
    (mul_le_mul_of_nonneg_left hd (scalePower_pos ..).le).trans_eq
      (by rw [← scalePower_add_apply, add_neg_cancel, scalePower_zero]; rfl)
  refine le_trans (mul_le_of_le_one_left
    (mul_nonneg (by positivity) (scalePower_pos ..).le)
    (pow_le_one₀ (mul_nonneg (scalePower_pos ..).le
      (width_nonneg _ (scalePower_pos ..).le)) decay)) ?_
  apply (mul_le_mul_of_nonneg_right hc (scalePower_pos ..).le).trans
  rw [← scalePower_add_apply]
  apply scalePower_mono
  rw [← add_assoc, add_le_iff_nonpos_left]
  separate

variable [CompleteSpace E]

-- Make the support condition exact on representatives, then apply the finite lemma.
theorem lift (req : Request a b g f ε) :
    ∃ F : RepresentativeSequence (Cad E), Represents F f ∧ ∃ w, Ok F a b w := by
  let F i := Cad.segment (a.seq i) ((b - pad).seq i) (reprSeq f i)
  refine ⟨F, ?_, holds_exists.mp ?_⟩
  · have e : MCad.segment a (b - pad) f = f := by
      ext t
      rw [MCad.segment_apply]
      split
      · rfl
      · exact (req.off _ ‹_›).symm
    exact e ▸ (Rep.segment (represents_reprSeq f)) a.mk_seq (b - pad).mk_seq
  · have lo := pad_pos.trans_le req.pos
    have hi := req.end_le
    have right : Hyper.mk (b - pad).seq ≤ b - Hyper.mk W := by
      rw [Hyper.mk_seq]
      exact sub_le_sub_left W_pad _
    transfer i [lo, hi, right]
    refine high_pass (F i) (scalePower_pos ..) lo hi fun t ht => ?_
    unfold F
    rw [Cad.segment_apply, ite_eq_right (fun h => ht ⟨h.1, h.2.le.trans right⟩)]

/-- A high pass with no raw obligations left for the caller. -/
public theorem oracle (req : Request a b g f ε) (he : 0 ≤ ε) :
    ∃ e, Witness a b g e ∧ ‖e - f‖ ≤ Real.exp (p.B 500) * ε := by
  obtain ⟨F, hf, w, ok⟩ := lift req
  obtain ⟨e, hr⟩ : ∃ e : CCad E, Represents (fun i => w i 0) e := by
    apply poly_iff_represents.mp
    rw [← sub_add_cancel (fun i => w i 0) F]
    have h := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp ε)
    exact (error req hf ok h).polyGrowth.add hf.poly
  refine ⟨e, ⟨w, hr, ok.mono (fun _ h => h.support), ok.mono (fun _ h => h.prim),
    price req hf ok⟩, ?_⟩
  rw [← div_le_iff₀' (Real.exp_pos _)]
  refine dc_le_by_exp he fun z hz => ?_
  rw [div_le_iff₀' (Real.exp_pos _), ← Real.exp_add]
  exact (hr.sub hf).norm_le_exp_iff.mpr (error req hf ok hz)

public theorem witness (req : Request a b g f 0) : Witness a b g f := by
  obtain ⟨e, h, he⟩ := oracle req le_rfl
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at he
  exact he ▸ h

end HP

/-!
## Weak-data test, and the session trial

A taper test against decoded data costs the decoded weak bound when
supported in the corresponding core. On the scalar session
this lets us pass a localized reading through the high-pass oracle.
-/

open AsymptoticField Set
open scoped FastCol

section
variable [Scale] [p : Params] [HarmonicTransfer.FarApart]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] public section

/-- Half of a calendar margin; plenty to enter a core. -/
abbrev inset := margin.col / 2

omit [HarmonicTransfer.FarApart] in
theorem inset_pos : 0 < inset := by
  unfold inset; rw [rep_margin.col]; exact half_pos (cpowN_pos _)

omit [HarmonicTransfer.FarApart] in
theorem inset_small : inset ≤ 0.00001 / 2 := by
  have m := moderate_margin.col_le (Hyper.moderate_ofScientific ..) margin_tiny.le
  rw [Hyper.col_ofScientific] at m
  exact div_le_div_of_nonneg_right m zero_le_two

theorem win_inside (s : SensingAperture.Stops) (i : Bool) :
    (SensingAperture.win s i).span ⊆ Icc 0 1 := by
  rw [RotatingShear.Window.span, uIcc_of_le (SensingAperture.win s i).lt.le]
  exact Icc_subset_Icc (show 0 ≤ SensingAperture.start by norm_num [SensingAperture.start])
    (((s.stop_le _).trans SensingAperture.full_le).trans (by norm_num))

/-- Transfer a decoded weak estimate to the whole interval,
for a taper supported within the observation-window core. -/
theorem test_window {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)] [∀ i, CompleteSpace (X₀ i)]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X X₀]
    {s : SensingAperture.Stops} {i : Bool} {y : MCad X} {ε : ℝ}
    (hw : BeaconRegistration.Soft (SensingAperture.win s i) y ε)
    {u : CCad ℝ} (hu : Taper (4 / 5 * p.S 195) u)
    (hoff : ∀ t : Hyper ℝ, t.Moderate → u t ≠ 0 →
      t.col ∈ Icc (SensingAperture.start + inset) (s.stop i - inset)) :
    ‖MCad.ii 0 1 (u •ₜ y)‖ ≤ ε := by
  obtain ⟨v, rv, tr, jv⟩ := hu
  have wn : Real.exp (-9 / 10 * (SensingAperture.win s i).ω) ≤ ‖inset‖ := by
    rw [inset, norm_div, norm_ofNat_col, div_one, rep_margin.col, norm_cpowN, Real.exp_le_exp]
    change -9 / 10 * p.S 195 ≤ _
    separate
  have bp := inset_pos
  have bump : RotatingShear.Bump (SensingAperture.win s i) v 1 := by
    rw [← neg_mul, ← neg_div] at jv
    refine ⟨⟨rv, fun t _ => jv t⟩, ?_⟩
    intro x hx
    contrapose! hx
    obtain ⟨t, ht⟩ := Hyper.exists_projectsTo x
    have hi := hoff t ht.moderate
    rw [tr _ ht.moderate, ht.col] at hi
    obtain ⟨h1, h2⟩ := hi hx
    refine ⟨?_, wn.trans (norm_mono bp.le ?_), wn.trans (norm_mono bp.le ?_)⟩
    · rw [RotatingShear.Window.span, uIcc_of_le (SensingAperture.win s i).lt.le]
      change SensingAperture.start ≤ x ∧ x ≤ s.stop i
      exact ⟨(le_add_of_nonneg_right bp.le).trans h1, h2.trans (sub_le_self _ bp.le)⟩
    · exact le_sub_iff_add_le'.mpr h1
    · exact le_sub_comm.mpr h2
  exact hw.probe (win_inside s i left_mem_uIcc).1 (win_inside s i right_mem_uIcc).2
    bump _ (fun _ ht => by rw [MCad.overlay_apply, tr _ ht.1])

end

namespace Session

def χ := ramp 0.133 0.0001 - ramp 0.1431 0.0001

theorem taper : Taper HP.rate χ := by
  have tp {a : Hyper ℝ} (ha : a.Moderate) : Taper HP.rate (ramp a 0.0001) := by
    apply taper_ramp ha (Hyper.moderate_ofScientific ..)
    rw [Hyper.col_ofScientific]
    exact (Real.exp_le_one_iff.mpr (by separate)).trans (SensingAperture.gap_lower (by norm_num))
  exact (tp (Hyper.moderate_ofScientific ..)).sub (tp (Hyper.moderate_ofScientific ..))

omit [HarmonicTransfer.FarApart] p in
theorem active {t} (ht : χ t ≠ 0) : t ∈ Icc (0.133 : Hyper ℝ) 0.1432 := by
  exact Icc_subset_Icc_right (by norm_num : (0.1431 : Hyper ℝ) + 0.0001 ≤ 0.1432)
    (Ioo_subset_Icc_self (active_ramps (by norm_num) (by norm_num) (by norm_num) ht))

omit [HarmonicTransfer.FarApart] in
public theorem slot {t : Hyper ℝ} (hm : t.Moderate) (ht : t ∈ Icc (0.133 : Hyper ℝ) 0.1432)
    {s : SensingAperture.Stops} (hs : 0.144 ≤ s.strong) :
    t.col ∈ Icc (SensingAperture.start + inset) (s.stop false - inset) := by
  obtain ⟨lo, hi⟩ := ht
  have l := (Hyper.moderate_ofScientific ..).col_le hm lo
  have h := hm.col_le (Hyper.moderate_ofScientific ..) hi
  rw [Hyper.col_ofScientific] at l h
  exact ⟨(add_le_add le_rfl inset_small).trans (le_trans (by norm_num [SensingAperture.start]) l),
    h.trans (le_trans (by norm_num) (sub_le_sub hs inset_small))⟩

end Session

open Session in
/-- High-pass trial for session sensing. -/
public theorem trial [CompleteSpace E] (y : CCad E)
    (s : SensingAperture.Stops) (hs : 0.144 ≤ s.strong)
    (hw : BeaconRegistration.Soft (SensingAperture.win s false) y
      (Real.exp (-0.94 * SensingAperture.gain false)))
    (hb : ‖y‖ ≤ Real.exp (p.B 899.9)) :
    ∃ e : CCad E, Witness 0.133 0.1433 1 e ∧ ‖e‖ ≤ 1 ∧
      ∀ t ∈ Icc (0.13399 : Hyper ℝ) 0.14301,
        ‖y t - cpowN (p.B 899.95) • e t‖ ≤ SensingAperture.V (-1.10) := by
  -- Taper and normalize the input.
  let q := cpowN (-p.B 899.95)
  let f := q • (χ •ₜ y)
  let ε := Real.exp (-0.94 * SensingAperture.gain false)
  have tiny : ‖f‖ ≤ Real.exp (-p.B 511) := by
    refine MCad.norm_le fun t => ?_
    dsimp only [f]
    rw [MCad.smul_apply, MCad.overlay_apply]
    have hχ : ‖χ‖ ≤ 1 := um_sub (ramp_norm ..) (ramp_norm ..)
    refine (norm_smul_le_of_le (norm_cpowN _).le
      (um_smul_left ((MCad.norm_apply_le ..).trans hχ) ((MCad.norm_apply_le ..).trans hb))).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    separate
  -- Tiny norm pays all primitives; weak estimates use the strong window.
  have req : HP.Request 0.133 0.1433 1 f ε := by
    refine ⟨?_, by norm_num, ?_, fun _ => zero_lt_one, ?_, ?_⟩
    · unfold HP.pad; linarith only [margin_tiny]
    · intro t ht
      have h : χ t = 0 := by
        by_contra h
        obtain ⟨l, r⟩ := active h
        exact ht ⟨l, by unfold HP.pad; linarith only [r, margin_tiny]⟩
      simp [f, h]
    · intro t ht u hu
      rw [Pi.one_apply, one_mul]
      have hlow : t.Slow :=
        Hyper.slow_one.of_le (hu.1.trans hu.2) (ht.2.trans (by norm_num))
      exact MCad.IILe.of_slow hlow (hlow.of_le hu.1 hu.2) tiny _ right_mem_uIcc
    · intro u hu
      have eq : u •ₜ f = q • ((u •ₜ χ) •ₜ y) := by
        ext t
        simp only [f, MCad.overlay_apply, MCad.smul_apply]
        rw [smul_comm _ q, smul_assoc]
      rw [eq, map_smul]
      refine um_smul_left (by rw [norm_cpowN, Real.exp_le_one_iff]; separate)
        (test_window hw ((hu.mul taper).mono (by separate)) fun t hm hn => ?_)
      exact slot hm (active fun h => hn (by rw [MCad.overlay_apply, h, smul_zero])) hs
  -- Return the witness, undoing the normalization in the error bound.
  obtain ⟨e, he, herr⟩ := HP.oracle req (Real.exp_pos _).le
  unfold ε at herr
  rw [← Real.exp_add] at herr
  refine ⟨e, he, ?_, ?_⟩
  · refine um_pass (herr.trans (Real.exp_le_one_iff.mpr ?_))
      (tiny.trans (Real.exp_le_one_iff.mpr (by separate)))
    change p.B 500 + -0.94 * (1.18 * SensingAperture.vp) ≤ 0
    separate
  · intro t ht
    have one : χ t = 1 :=
      inside_ramps (by norm_num) (le_trans (by norm_num) ht.1) (ht.2.trans (by norm_num))
    have val : cpowN (p.B 899.95) • f t = y t := by
      unfold f q
      rw [MCad.smul_apply, MCad.overlay_apply, one, one_smul, cpowN_neg,
        smul_inv_smul₀ (cpowN_pos _).ne']
    rw [norm_sub_rev, ← val, ← smul_sub, ← MCad.sub_apply]
    refine (norm_smul_le_of_le (norm_cpowN _).le
      ((MCad.norm_apply_le ..).trans herr)).trans ?_
    rw [← Real.exp_add, SensingAperture.V, Real.exp_le_exp]
    change p.B 899.95 + (p.B 500 + -0.94 * (1.18 * SensingAperture.vp)) ≤ _
    separate

end

end StableCascade.Tests

end

end OAI.MathematicalPhysics.NavierStokes
