module

public import OAI.NumberTheory.BSD.C06.Pair.Forecast
public import OAI.NumberTheory.BSD.C06.Pair.Normalize
public import OAI.NumberTheory.BSD.C07.Pair.Base
public import OAI.NumberTheory.BSD.C07.Pair.BoxLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Estimating lengths; cost selection

Length: uniform pointwise estimate and integration.
Cost: abstract selection for countably many costs each cheap on average.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Pair
open scoped ComplexOrder

open MeasureTheory

namespace Single
variable {δ s : ℚ} (x : Single δ s)

/-- Cone length fraction at a point of the box.
Arguments are normalized width coordinates. -/
def fraction (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  max (x.e - x.l * z.2) 0 /
    C07.harm (Real.exp z.1 * (s * a)) ((x.r : ℝ) * s * b)

/-- Slope-adjusted ratio to the target threshold. -/
private def ratio (z : ℝ × ℝ) : ℝ :=
  max (x.e - x.l * z.2) 0 / ((δ : ℝ) * x.r * s)

private theorem ratio_bounds {z} (hz : z ∈ x.B.Ioc) :
    1 - (δ : ℝ) ≤ x.ratio z ∧ x.ratio z ≤ 1 + (δ : ℝ) := by
  have hd := x.small.1
  have hp : 0 < (δ : ℝ) * x.r * s := mul_pos (mul_pos hd x.r_pos) x.s_pos
  constructor
  · rw [ratio, le_div_iff₀ hp]
    apply le_trans _ (le_max_left _ _)
    rw [sub_mul, one_mul]
    exact sub_le_sub x.e_min ((mul_le_mul_of_nonneg_left hz.2.2 x.l_pos.le).trans x.thin)
  · rw [ratio, div_le_iff₀ hp, max_le_iff]
    constructor
    · exact le_trans (sub_le_self _ (mul_nonneg x.l_pos.le hz.2.1.le)) x.e_max
    · positivity

private theorem exp_bounds {z} (hz : z ∈ x.B.Ioc) :
    1 - (δ : ℝ) ≤ x.r / Real.exp z.1 ∧
    (x.r : ℝ) / Real.exp z.1 ≤ 1 + (δ : ℝ) := by
  have hd := x.small.1
  have lo : x.B.band.lower ≤ Real.exp z.1 := Real.exp_le_exp.mpr hz.1.1.le
  have hi : Real.exp z.1 ≤ x.B.band.upper := Real.exp_le_exp.mpr hz.1.2
  constructor
  · rw [le_div_iff₀ (Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (hi.trans x.band_max)
      (by cash only [x.small.2])).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left x.r_pos.le (by cash)
  · rw [div_le_iff₀ (Real.exp_pos _)]
    exact x.band_min.trans (mul_le_mul_of_nonneg_left lo (by positivity))

private theorem fraction_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z) :
    a * b / δ * x.fraction a b z =
      x.ratio z * (a + (x.r / Real.exp z.1) * b) := by
  have hs := x.s_pos
  have hr := x.r_pos
  have hd := x.small.1
  rw [fraction, C07.div_harm _ (by positivity) (by positivity), ratio]
  field_simp
  ring

private theorem tiny_square (h : Tiny δ) :
    1 - 4 * (δ : ℝ) ≤ (1 - (δ : ℝ))^2 ∧
    (1 + (δ : ℝ))^2 ≤ 1 + 4 * (δ : ℝ) := by
  rcases h with ⟨h1, h2⟩
  constructor <;> nlinarith

private theorem point_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z}
    (hz : z ∈ x.B.Ioc) :
    (1 - 4 * (δ : ℝ)) * (a + b) ≤ a * b / δ * x.fraction a b z ∧
    a * b / δ * x.fraction a b z ≤ (1 + 4 * (δ : ℝ)) * (a + b) := by
  rw [x.fraction_eq ha hb]
  have hd := x.small.1
  have hdt : 0 < 1 - (δ : ℝ) := by cash only [x.small.2]
  have hr := x.r_pos
  obtain ⟨hl, hh⟩ := x.ratio_bounds hz
  obtain ⟨hl', hh'⟩ := x.exp_bounds hz
  have : 0 < x.ratio z := hdt.trans_le hl
  constructor
  · apply (mul_le_mul_of_nonneg_right (tiny_square x.small).1 (by positivity)).trans
    rw [sq, mul_assoc, mul_add (1 - (δ : ℝ))]
    gcongr
    exact mul_le_of_le_one_left ha.le (by cash only [hd])
  · apply le_trans _ (mul_le_mul_of_nonneg_right (tiny_square x.small).2 (by positivity))
    rw [sq, mul_assoc, mul_add (1 + (δ : ℝ))]
    gcongr
    exact le_mul_of_one_le_left ha.le (by cash only [hd])

private theorem measurable_fraction (a b) : Measurable (x.fraction a b) := by
  unfold fraction C07.harm
  fun_prop

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem factor_bounds (A : Finset ι) {a b : ι → ℚ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z} (hz : z ∈ x.B.Ioc) :
    idle δ Finset.univ a b * (∏ i ∈ A, x.fraction (a i) (b i) z) ∈
      Set.Icc ((1 - 4 * (δ : ℝ)) ^ A.card * signal δ A a b)
              ((1 + 4 * (δ : ℝ)) ^ A.card * signal δ A a b) := by
  have hi : idle δ Finset.univ a b = idle δ A a b * idle δ (Aᶜ) a b :=
    (Finset.prod_mul_prod_compl _ _).symm
  rw [hi, mul_right_comm, signal, ← mul_assoc, ← mul_assoc]
  have hc := (idle_pos x.small (Aᶜ) ha hb).le
  have hd' : 0 < 1 - 4 * (δ : ℝ) := by cash only [x.small.2]
  have hp (i) := x.point_bounds (a := a i) (b := b i)
    (by exact_mod_cast ha i) (by exact_mod_cast hb i) hz
  have hl (i) : 0 ≤ (1 - 4 * (δ : ℝ)) * (a i + (b i : ℝ)) :=
    mul_nonneg hd'.le (by exact_mod_cast (add_pos (ha i) (hb i)).le)
  constructor

  all_goals
    apply mul_le_mul_of_nonneg_right _ hc
    rw [busy, idle, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  · exact Finset.prod_le_prod₀ (fun i _ => hl i) (fun i _ => (hp i).1)
  · exact Finset.prod_le_prod₀ (fun i _ => (hl i).trans (hp i).1) (fun i _ => (hp i).2)

private theorem avg {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f)
    (c : ℝ) (hm : 0 < μ.real Set.univ)
    {L U} (h : ∀ᵐ z ∂μ, c * f z ∈ Set.Icc L U) :
    c * (∫ z, f z ∂μ) / μ.real Set.univ ∈ Set.Icc L U := by
  have hi : Integrable (fun z => c * f z) μ := by
    refine (integrable_const (max (-L) U)).mono'
      (measurable_const.mul hf).aestronglyMeasurable ?_
    filter_upwards [h] with z hz
    rw [Real.norm_eq_abs, abs_eq_max_neg]
    exact max_le (hz.2.trans (le_max_right _ _)) ((neg_le_neg hz.1).trans (le_max_left _ _))
  rw [← integral_const_mul]
  constructor
  · rw [le_div_iff₀ hm, mul_comm]
    simpa using integral_mono_ae (integrable_const L) hi (h.mono fun _ h => h.1)
  · rw [div_le_iff₀ hm, mul_comm]
    simpa using integral_mono_ae hi (integrable_const U) (h.mono fun _ h => h.2)

/-- Estimate for the cone length formula, using normalized ambient
length and taking the average of the product of fractions. -/
theorem estimate (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (hm : 0 < μ.real Set.univ) (hs : ∀ᵐ z ∂μ, z ∈ x.B.Ioc)
    (A : Finset ι) {a b : ι → ℚ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    idle δ Finset.univ a b * (∫ z, ∏ i ∈ A, x.fraction (a i) (b i) z ∂μ) / μ.real Set.univ ∈
      Set.Icc ((1 - 4 * (δ : ℝ)) ^ A.card * signal δ A a b)
              ((1 + 4 * (δ : ℝ)) ^ A.card * signal δ A a b) :=
  avg μ _ (Finset.measurable_fun_prod A fun _ _ => x.measurable_fraction _ _) _ hm
    (hs.mono fun _ => x.factor_bounds A ha hb)

end Single

/-! ## Cost selection -/

open scoped ENNReal Topology
open Filter

variable {δ : ℚ}

namespace Forecast

def window (f : Forecast δ) (σ : Scale) : Set ℝ :=
  Set.Ioo (f.start σ) (f.stop σ)

abbrev trial' (f : Forecast δ) (σ : Scale) (e : ℝ) (he : e ∈ f.window σ) :=
  f.trial σ e ⟨he.1.le, he.2.le⟩

theorem volume_window (f : Forecast δ) (σ : Scale) :
    volume (f.window σ) = ENNReal.ofReal (f.step σ) := by
  rw [window, Real.volume_Ioo, ← f.stop_sub, sub_sub_cancel]

end Forecast

abbrev Fee (δ : ℚ) := ∀ s, Single δ s → ℝ≥0∞

/-- Uniform linear cost domination at a fixed forecast,
on average over its threshold window. -/
def Cheap (f : Forecast δ) (L : Fee δ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : Scale, ∃ g : ℝ → ℝ≥0∞,
    (∀ e he, L _ (f.trial' σ e he) ≤ g e) ∧
    AEMeasurable g (volume.restrict (f.window σ)) ∧
    (∫⁻ e in f.window σ, g e) ≤ ENNReal.ofReal (C * σ.s * f.step σ)

namespace Cheap
variable {f : Forecast δ} {L K : Fee δ}

theorem mono_trials (h : Cheap f K)
    (hle : ∀ σ e he, L _ (f.trial' σ e he) ≤ K _ (f.trial' σ e he)) :
    Cheap f L := by
  obtain ⟨C, hC, hg⟩ := h
  refine ⟨C, hC, fun σ => ?_⟩
  obtain ⟨g, hl, hm, h⟩ := hg σ
  exact ⟨g, fun e he => (hle σ e he).trans (hl e he), hm, h⟩

theorem mono (h : Cheap f K) (hle : L ≤ K) : Cheap f L :=
  h.mono_trials fun _ _ _ => hle _ _

theorem zero : Cheap f 0 :=
  ⟨0, le_rfl, fun _ => ⟨fun _ => 0, fun _ _ => le_rfl, aemeasurable_const, by simp⟩⟩

theorem add (hl : Cheap f L) (hk : Cheap f K) :
    Cheap f (L + K) := by
  obtain ⟨C, hC, hg⟩ := hl
  obtain ⟨D, hD, gh⟩ := hk
  refine ⟨C+D, add_nonneg hC hD, fun σ => ?_⟩
  obtain ⟨g, gl, gm, gi⟩ := hg σ
  obtain ⟨h, hl, hm, hi⟩ := gh σ
  refine ⟨fun e => g e + h e, fun _ _ => add_le_add (gl ..) (hl ..), gm.add hm, ?_⟩
  have := σ.pos
  have := f.step_pos σ
  rw [lintegral_add_left' gm, add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add gi hi

theorem sum {ι : Type} (A : Finset ι) (cost : ι → Fee δ)
    (h : ∀ i ∈ A, Cheap f (cost i)) :
    Cheap f (fun s x => ∑ i ∈ A, cost i s x) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem select (h : Cheap f L) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ σ : Scale, (σ.s : ℝ) < t →
      ∃ e he, L _ (f.trial σ e he) ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, hg⟩ := h
  refine ⟨ε / (C+1), by positivity, ?_⟩
  intro σ hs
  obtain ⟨g, gl, _, gi⟩ := hg σ
  have hlt : C * σ.s < ε := by cash only [hC, σ.pos, hs]
  have hlt' : C * σ.s * f.step σ < ε * f.step σ :=
    mul_lt_mul_of_pos_right hlt (f.step_pos σ)
  have hi : (∫⁻ e in f.window σ, g e) < ENNReal.ofReal ε * volume (f.window σ) := by
    rw [f.volume_window, ← ENNReal.ofReal_mul he.le]
    have := f.step_pos σ
    exact gi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt')
  rw [← setLIntegral_const] at hi
  by_contra! h
  apply hi.not_ge
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (f.window σ) from measurableSet_Ioo)]
    with e he
  exact (h e ⟨he.1.le, he.2.le⟩).le.trans (gl e he)

end Cheap

structure Double (p : Nat.Primes) where
  δ : ℚ
  s : ℚ
  lo : Single δ s
  hi : Single δ s
  cross : Cross p lo hi

theorem Double.small {p : Nat.Primes} (d : Double p) : Tiny d.δ := d.lo.small

private theorem many_cross (p : Nat.Primes)
    {ι : Type} (cost : ∀ δ, ι → Fee δ)
    (h : ∀ δ (f : Forecast δ) (i : ι), Cheap f (cost δ i))
    (A : Finset ι) {ε : ℝ} (he : 0 < ε) :
    ∃ d : Double p, (d.δ : ℝ) < ε ∧ ∀ i ∈ A,
      cost d.δ i _ d.lo ≤ ENNReal.ofReal ε ∧
      cost d.δ i _ d.hi ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, dpos, dlt⟩ := exists_rat_btwn (lt_min he (show 0 < (1/100 : ℝ) by norm_num))
  let L : Fee δ := fun s x => ∑ i ∈ A, cost δ i s x
  have hl (f) : Cheap f L := Cheap.sum _ _ fun i _ => h δ f i
  obtain ⟨dle, dt⟩ := lt_min_iff.mp dlt
  obtain ⟨s, x, y, hc, hx, hy⟩ := exists_cross (δ := δ) ⟨dpos, dt⟩ p
    (fun x => L _ x ≤ ENNReal.ofReal ε) (fun f => (hl f).select he)
  refine ⟨⟨δ, s, x, y, hc⟩, dle, fun i hi => ?_⟩
  have single (z) : cost δ i s z ≤ L s z :=
    Finset.single_le_sum (f := fun j => cost δ j s z) (fun _ _ => zero_le) hi
  exact ⟨(single x).trans hx, (single y).trans hy⟩

/-- Simultaneous low- and high-band selection for countably many costs.
Selection with vanishing error parameter. -/
theorem double_select (p : Nat.Primes)
    {ι : Type} [Countable ι] (cost : ∀ δ, ι → Fee δ)
    (h : ∀ δ (f : Forecast δ) (i : ι), Cheap f (cost δ i)) :
    ∃ u : ℕ → Double p, Tendsto (fun n => ((u n).δ : ℝ)) atTop (𝓝 0) ∧
      ∀ i,
        Tendsto (fun n => cost _ i _ (u n).lo) atTop (𝓝 0) ∧
        Tendsto (fun n => cost _ i _ (u n).hi) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  obtain ⟨ε, _, hp, he⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose u hu hv using fun n => many_cross p cost h (A n) (hp n)
  refine ⟨u, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun n => (u n).small.1.le) (fun n => (hu n).le)
  intro i
  have hev : ∀ᶠ n in atTop, i ∈ A n :=
    (hA.eventually (eventually_ge_atTop {i})).mono fun _ he => he (Finset.mem_singleton_self _)
  have ht : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal he
  constructor <;> refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (Eventually.of_forall fun _ => zero_le) ?_
  · exact hev.mono fun n hi => (hv n i hi).1
  · exact hev.mono fun n hi => (hv n i hi).2

end OAI.NumberTheory.BSD.C06.Pair
