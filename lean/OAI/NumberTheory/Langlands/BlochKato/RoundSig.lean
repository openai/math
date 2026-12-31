module

public import OAI.NumberTheory.Langlands.BlochKato.Jitter
public import OAI.Analysis.Langlands.Age.Pitch
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Simultaneous rounding preserving a time modulus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Jitter _root_.MeasureTheory Set Filter
open scoped Topology


namespace Jitter

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
variable {f g : X → ℝ} {δ : ℝ}

lemma ae_roll [TopologicalSpace X] (m : Measurable f)
    (h : ∀ᵐ x ∂μ, ContinuousAt f x) :
    ∀ᵐ t ∂coin, ∀ᵐ x ∂μ, ContinuousAt (fun y => roll δ (f y) t) x := by
  let d := fun x : ℝ => (⌊x⌋₊ : ℝ)
  let s := {u | ¬ContinuousAt d u}
  have hs : s.Countable := floor_mono_real.countable_not_continuousAt
  have : ∀ᵐ t ∂coin, ∀ᵐ x ∂μ, f x / δ - t ∉ s := by
    rw [Measure.ae_ae_comm]
    · refine .of_forall fun x => ?_
      have k := hs.preimage (f:=fun t => f x / δ - t) fun t u e => by simpa using e
      exact compl_mem_ae_iff.mpr (k.measure_zero coin)
    · exact (hs.measurableSet.preimage (((m.div_const δ).comp measurable_snd).sub
        measurable_fst)).compl
  filter_upwards [this] with t ht
  filter_upwards [ht,h] with x hx hx'
  exact continuousAt_const.mul
    ((show ContinuousAt d _ from not_not.mp hx).comp (f:=fun y => f y / δ - t)
      ((hx'.div_const δ).sub continuousAt_const))

lemma integrable_roll (m : Measurable f) (a : ∀ x, 0 ≤ f x)
    (h : Integrable f μ) (p : 0 < δ) :
    Integrable (fun tx : ℝ × X => roll δ (f tx.2) tx.1) (coin.prod μ) := by
  refine (h.comp_snd coin).mono' (measurable_roll _ (m.comp measurable_snd)
    measurable_fst).aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=coin) (ν:=μ)).ae
    (ae_restrict_mem measurableSet_Ioc)] with tx ht
  rw [Real.norm_eq_abs, abs_of_nonneg (roll_nonneg p ..)]
  exact roll_le p (a _) ht.1.le

lemma integral_roll_step (m : Measurable f) (a : ∀ x, 0 ≤ f x)
    (h : Integrable f μ) (p : 0 < δ) {T : X → X} (ht : MeasurePreserving T μ μ) :
    let c t := ∫ x, |roll δ (f (T x)) t - roll δ (f x) t| ∂μ
    Integrable c coin ∧ (∫ t, c t ∂coin) ≤ ∫ x, |f (T x) - f x| ∂μ := by
  have g := ht.integrable_comp h.aestronglyMeasurable |>.mpr h
  have b := ((integrable_roll (m.comp ht.measurable) (fun x => a _) g p).sub
    (integrable_roll m a h p)).abs
  refine ⟨b.integral_prod_left, ?_⟩
  rw [integral_integral_swap b]
  exact integral_mono b.integral_prod_right ((g.sub h).abs) fun x => integral_roll p (a _) (a _)

end

lemma choose_roll (c : ℕ → ℝ → ℝ) (i : ∀ n, Integrable (c n) coin)
    (nn : ∀ n t, 0 ≤ c n t) {C : ℝ} (b : ∀ n, ∫ t, c n t ∂coin ≤ C)
    {P : ℝ → Prop} (h : ∀ᵐ t ∂coin, P t) :
    ∃ t, P t ∧ ∃ᶠ n in atTop, c n t ≤ C+1 := by
  by_contra! e
  have z := (integral_nonneg (nn 0)).trans (b 0)
  have k n := (i n).inf (integrable_const (C+1))
  have cv : ∀ᵐ t ∂coin, Tendsto (fun n => min (c n t) (C+1)) atTop (𝓝 (C+1)) := by
    filter_upwards [h] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [e t ht] with n hn
    exact (min_eq_right hn.le).symm
  have a := tendsto_integral_of_dominated_convergence (fun _ => C+1)
    (fun n => (k n).aestronglyMeasurable) (integrable_const _) ?_ cv
  · have d := le_of_tendsto' a fun n => (integral_mono (k n) (i n) inf_le_left).trans (b n)
    simp at d
    linarith
  · refine fun n => .of_forall fun t => ?_
    change ‖min ..‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (nn _ _) (by linarith))]
    exact min_le_right ..

end Jitter

open Analysis.Langlands.Age TimeGroup Multiplicative

namespace Tick

open Analysis.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (G) in
def flow : Age.Path G where
  toFun t := (t,1)
  map_one' := rfl
  map_mul' := by intros; ext <;> simp
  continuous_toFun := by fun_prop

def go (t : ℝ) : TimeGroup G → TimeGroup G :=
  Age.shift (flow G) t 1 false

lemma preserve (t : ℝ) : MeasurePreserving (go t) (kappa G) (kappa G) :=
  shift_preserving ..

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma add_go (s t) (z : TimeGroup G) : go (s+t) z = go s (go t z) := by
  simp [go, flow, Age.shift, mul_assoc]

def amt (F : TimeGroup G → ℝ) (t) :=
  ∫ z, |F (go t z) - F z| ∂kappa G

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma go_zero (z : TimeGroup G) : go 0 z = z := by
  simp [go, Age.shift]

lemma amt_zero (F : TimeGroup G → ℝ) : amt F 0 = 0 := by
  simp [amt, go_zero]

variable {F : TimeGroup G → ℝ}
variable (i : Integrable F (kappa G))
include i

lemma cost' (t) : Integrable (fun z => F (go t z)) (kappa G) :=
  ((preserve t).integrable_comp i.1).mpr i
lemma cost (t) : Integrable (fun z => |F (go t z) - F z|) (kappa G) :=
  ((cost' i t).sub i).abs


lemma amt_add (s t : ℝ) : amt F (s+t) ≤ amt F s + amt F t := by
  unfold amt
  rw [← int_mp (preserve t) (cost i s).1, ← integral_add
    (cost' (cost i s) t) (cost i t)]
  refine integral_mono (cost i _) ((cost' (cost i s) t).add (cost i t)) fun z => ?_
  dsimp
  rw [add_go]
  exact abs_sub_le ..

lemma amt_nat (s) (n : ℕ) : amt F (n*s) ≤ n * amt F s := by
  induction n with
  | zero => simp [amt_zero]
  | succ n ih =>
    push_cast
    simpa [add_mul] using (amt_add i (n*s) s).trans (add_le_add_left ih _)

lemma amt_neg (s : ℝ) : amt F (-s) = amt F s := by
  unfold amt
  rw [← int_mp (preserve s) (cost i (-s)).1]
  simp [← add_go, go_zero, abs_sub_comm]

lemma amt_limit {u : ℕ → ℝ} (h : Tendsto u atTop (𝓝 0))
    (nn : ∀ z, 0 ≤ F z) (ae : ∀ᵐ z ∂kappa G, ContinuousAt F z) :
    Tendsto (fun n => amt F (u n)) atTop (𝓝 0) := by
  let g t z := min (F z) (F (go t z))
  have ig t : Integrable (g t) (kappa G) := i.inf (cost' i t)
  have cv : Tendsto (fun n => ∫ z, g (u n) z ∂kappa G)
      atTop (𝓝 (∫ z, F z ∂kappa G)) := by
    refine tendsto_integral_of_dominated_convergence F (fun n => (ig _).1) i ?_ ?_
    · exact fun n => .of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (nn _) (nn _))]
        exact min_le_left ..
    · filter_upwards [ae] with z hz
      have k : Continuous (fun t => go t z) := by
        simp only [go, Age.shift, Bool.false_eq_true, ↓reduceIte]
        fun_prop
      have r := (k.tendsto 0).comp h
      rw [go_zero] at r
      simpa only [min_self] using! tendsto_const_nhds (x:=F z) |>.min (hz.tendsto.comp r)
  have e t : amt F t = (∫ z, F z ∂kappa G) + (∫ z, F z ∂kappa G) -
      2 * (∫ z, g t z ∂kappa G) := by
    nth_rw 1 [← int_mp (preserve t) i.1]
    rw [← integral_add (cost' i t) i, ← integral_const_mul, ← integral_sub (f:=fun a => F (go t a)+F a)
      ((cost' i t).add i) ((ig t).const_mul 2)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only [g]
    rcases le_total (F z) (F (go t z)) with j|j
    · rw [min_eq_left j, abs_of_nonneg (by linarith)]
      ring
    · rw [min_eq_right j, abs_of_nonpos (by linarith)]
      ring
  simp_rw [e]
  convert tendsto_const_nhds.sub (cv.const_mul 2) using 2
  ring

lemma amt_all (nn : ∀ z, 0 ≤ F z) (ae : ∀ᵐ z ∂kappa G, ContinuousAt F z)
    {u : ℕ → ℝ} (p : ∀ n, 0 < u n) (cv : Tendsto u atTop (𝓝 0))
    {B : ℝ} (b : 0 ≤ B) (fr : ∃ᶠ n in atTop, amt F (u n) ≤ B * u n) (t) :
    amt F t ≤ B * |t| := by
  wlog ht : 0 ≤ t generalizing t
  · simpa [amt_neg i] using this (-t) (by linarith)
  let k n := ⌊t / u n⌋₊
  have h n : (k n:ℝ)*u n ≤ t := (le_div_iff₀ (p n)).mp (Nat.floor_le (by
    exact div_nonneg ht (p n).le))
  have z : Tendsto (fun n => t - k n * u n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sub_nonneg.mpr (h n)) (fun n => ?_) cv
    have a : t < (k n + 1)*u n :=
      (div_lt_iff₀ (p n)).mp (Nat.lt_floor_add_one _)
    linarith
  rw [abs_of_nonneg ht, ← zero_add (B*t)]
  apply ge_of_tendsto_of_frequently ((amt_limit i z nn ae).add_const (B*t))
  refine fr.mono fun n hn => ?_
  have a := amt_add i (t-k n * u n) (k n * u n)
  rw [sub_add_cancel] at a
  refine a.trans (add_le_add_right ?_ _)
  refine (amt_nat i (u n) (k n)).trans ((mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h n) b

end Tick

end OAI.NumberTheory.Langlands.BlochKato
