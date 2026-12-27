module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Calls and puts

Analysis lemmas used for Harder–Narasimhan filtrations in complete length lattices.

* `incr_le_incr`: compare increments using two-point slope inequalities.
* `integral_call_eq`: identify the call transform of a measure from its tail function;
  simultaneous proof of integrability.
* `ext_of_integral_call`: uniqueness.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory Set Filter
open scoped Topology

set_option autoImplicit false


/-- One-sided increment comparison without any continuity assumption:
direct comparison with an error `(y-x) * (d y - d x)` suffices.
This often comes from two-point inequalities comparing each increment
with `(y-x)` times an endpoint value of `d`.

Proof: repeated bisection reduces the error geometrically. -/
lemma incr_le_incr (f g d : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b →
      f y - f x ≤ g y - g x + (y - x) * (d y - d x)) :
    f b - f a ≤ g b - g a := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  have finer (n : ℕ) (x y : ℝ) (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b) :
      f y - f x ≤ g y - g x + (y - x) * (d y - d x) * (1/2) ^ n := by
    induction n generalizing x y with
    | zero => simpa using h x y hx hxy hy
    | succ n ih =>
      rw [pow_succ]
      have h₁ := ih x ((x+y)/2) hx (by linarith) (by linarith)
      have h₂ := ih ((x+y)/2) y (by linarith) (by linarith) hy
      linarith only [h₁, h₂]
  have lim : Tendsto (fun n ↦ (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using ge_of_tendsto'
    ((lim.const_mul ((b-a) * (d b - d a))).const_add (g b - g a))
    (fun n ↦ finer n a b le_rfl hab' le_rfl)

lemma incr_eq_incr (f g d : ℝ → ℝ)
    (hf : ∀ x y, (y - x) * d x ≤ f y - f x)
    (hg : ∀ x y, (y - x) * d x ≤ g y - g x)
    {a b : ℝ} (hab : a ≤ b) :
    f b - f a = g b - g a := by
  refine le_antisymm (incr_le_incr f g d hab fun x y _ _ _ ↦ ?_)
    (incr_le_incr g f d hab fun x y _ _ _ ↦ ?_)
  · linarith only [hf y x, hg x y]
  · linarith only [hg y x, hf x y]

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- MCT, finite integral version with nonnegative approximants. -/
lemma integral_eq_of_monotone {f : ℕ → α → ℝ} {g : α → ℝ} {c : ℝ}
    (hf : ∀ n, Integrable (f n) μ)
    (h0 : ∀ n, 0 ≤ᵐ[μ] f n)
    (hm : ∀ᵐ x ∂μ, Monotone (fun n ↦ f n x))
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hc : Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 c)) :
    Integrable g μ ∧ ∫ x, g x ∂μ = c := by
  have hg0 : 0 ≤ᵐ[μ] g := by
    filter_upwards [ae_all_iff.mpr h0, hg] with x hL ht
    exact ge_of_tendsto' ht hL
  have hgc : ∫⁻ x, ENNReal.ofReal (g x) ∂μ = ENNReal.ofReal c := by
    have t : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (f n x) ∂μ)
        atTop (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂μ)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun n ↦ (hf n).aestronglyMeasurable.aemeasurable.ennreal_ofReal) ?_
        (hg.mono fun _ ↦ ENNReal.tendsto_ofReal)
      filter_upwards [hm] with x hx
      exact fun i j hij ↦ ENNReal.ofReal_le_ofReal (hx hij)
    exact tendsto_nhds_unique t <| (ENNReal.tendsto_ofReal hc).congr fun n ↦
      ofReal_integral_eq_lintegral_ofReal (hf n) (h0 n)
  have hm' := aestronglyMeasurable_of_tendsto_ae _ (fun n ↦ (hf n).aestronglyMeasurable) hg
  refine ⟨⟨hm', ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hg0, hgc]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hg0 hm', hgc, ENNReal.toReal_ofReal]
    exact ge_of_tendsto' hc fun n ↦ integral_nonneg_of_ae (h0 n)

variable [IsFiniteMeasure μ] {S : α → ℝ}

private lemma subgradient_centered_call (hS : Measurable S) (b : α → ℝ)
    (hi : ∀ x : ℝ, Integrable (fun t ↦ max (S t - x) 0 - b t) μ)
    (x y : ℝ) :
    (y - x) * -μ.real {t | x ≤ S t} ≤
      ∫ t, (max (S t - y) 0 - b t) ∂μ - ∫ t, (max (S t - x) 0 - b t) ∂μ := by
  have hm := measurableSet_le (measurable_const (a := x)) hS
  calc
    _ = ∫ t, {t | x ≤ S t}.indicator (fun _ ↦ x-y) t ∂μ := by
      rw [integral_indicator_const _ hm, smul_eq_mul]
      ring
    _ ≤ _ := by
      rw [← integral_sub (hi y) (hi x)]
      refine integral_mono ((integrable_const _).indicator hm) ((hi y).sub (hi x)) ?_
      intro t
      dsimp only
      by_cases h : x ≤ S t
      · rw [indicator_of_mem (show t ∈ {t | x ≤ S t} from h),
            max_eq_left (sub_nonneg.mpr h)]
        linarith only [le_max_left (S t - y) 0]
      · rw [indicator_of_notMem (show t ∉ {t | x ≤ S t} from h),
            max_eq_right (sub_nonpos.mpr (not_le.mp h).le)]
        linarith only [le_max_right (S t - y) 0]

lemma integrable_call (h : Integrable S μ) (x : ℝ) :
    Integrable (fun t ↦ max (S t - x) 0) μ :=
  (h.sub (integrable_const x)).sup (integrable_const 0)

lemma subgradient_call (hS : Measurable S) (hi : Integrable S μ)
    (x y : ℝ) :
    (y - x) * -μ.real {t | x ≤ S t} ≤
      ∫ t, max (S t - y) 0 ∂μ - ∫ t, max (S t - x) 0 ∂μ := by
  simpa using subgradient_centered_call hS (fun _ ↦ 0)
    (fun x ↦ (integrable_call hi x).sub (integrable_const 0)) x y

/-- Characterize the integrated call by subgradients and vanishing limit. -/
lemma integral_call_eq (hS : Measurable S) {f : ℝ → ℝ}
    (hf : ∀ x y, (y - x) * -μ.real {t | x ≤ S t} ≤ f y - f x)
    (ht : Tendsto f atTop (𝓝 0))
    (x : ℝ) :
    Integrable (fun t ↦ max (S t - x) 0) μ ∧
    ∫ t, max (S t - x) 0 ∂μ = f x := by
  -- use common cap at a threshold Y ≥ x. Increments are exact
  -- even before we know integrability without a cap.
  have hi (y z : ℝ) :
      Integrable (fun t ↦ max (S t - z) 0 - max (S t - y) 0) μ := by
    refine Integrable.of_bound ?_ |y - z| (Eventually.of_forall fun t ↦ ?_)
    · apply Measurable.aestronglyMeasurable; fun_prop
    · rw [Real.norm_eq_abs]
      exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by ring_nf)
  have H (y : ℝ) (h : x ≤ y) :
      ∫ t, (max (S t - x) 0 - max (S t - y) 0) ∂μ = f x - f y := by
    have := incr_eq_incr f
      (fun z ↦ ∫ t, (max (S t - z) 0 - max (S t - y) 0) ∂μ)
      (fun z ↦ -μ.real {t | z ≤ S t}) hf
      (subgradient_centered_call hS _ (hi y)) h
    simp only [sub_self, integral_zero] at this
    linarith only [this]

  let Y : ℕ → ℝ := fun n ↦ x + n
  have xub n : x ≤ Y n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have mo : Monotone Y := fun i j h ↦ by
    exact add_le_add le_rfl (Nat.cast_le.mpr h)
  have hY : Tendsto Y atTop atTop :=
    tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n ↦ f x - f (Y n)) atTop (𝓝 (f x)) := by
    simpa using ((ht.comp hY).const_sub (f x))
  refine integral_eq_of_monotone (fun n ↦ hi (Y n) x) ?_ ?_ ?_
    (ht'.congr (fun n ↦ (H _ (xub n)).symm))
  · exact fun n ↦ .of_forall fun _ ↦
      sub_nonneg.mpr (max_le_max (sub_le_sub le_rfl (xub n)) le_rfl)
  · exact Eventually.of_forall fun _ i j h ↦
      sub_le_sub le_rfl (max_le_max (sub_le_sub le_rfl (mo h)) le_rfl)
  · refine Eventually.of_forall fun t ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [hY.eventually (eventually_ge_atTop (S t))] with n hn
    simp only [max_eq_right (sub_nonpos.mpr hn), sub_zero]

end

section
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma tail_le
    (hi : Integrable (fun x ↦ x) μ)
    (hj : Integrable (fun x ↦ x) ν)
    (h : ∀ t, ∫ x, max (x-t) 0 ∂μ = ∫ x, max (x-t) 0 ∂ν)
    (t : ℝ) :
    μ (Ici t) ≤ ν (Ici t) := by
  obtain ⟨u, hum, hlt, htu⟩ := exists_seq_strictMono_tendsto t
  have hi' : Ici t = ⋂ n, Ici (u n) := by
    ext x
    simp only [mem_Ici, mem_iInter]
    exact ⟨fun hx n ↦ (hlt n).le.trans hx, fun hx ↦ le_of_tendsto' htu hx⟩
  have he : ν (Ici t) = ⨅ n, ν (Ici (u n)) := by
    rw [hi']
    exact Antitone.measure_iInter (fun _ _ h ↦ Ici_subset_Ici.mpr (hum.monotone h))
      (fun _ ↦ measurableSet_Ici.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
  rw [he]
  refine le_iInf fun n ↦ (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (le_of_mul_le_mul_left ?_ (sub_pos.mpr (hlt n)))
  change (t-u n) * μ.real {x | t ≤ x} ≤ (t-u n) * ν.real {x | u n ≤ x}
  linarith only [subgradient_call measurable_id' hi t (u n), h (u n), h t,
                 subgradient_call measurable_id' hj (u n) t]

/-- Two finite measures with finite absolute first moments are equal as
soon as their call transforms are equal. -/
lemma ext_of_integral_call
    (hi : Integrable (fun x ↦ x) μ)
    (hj : Integrable (fun x ↦ x) ν)
    (h : ∀ t, ∫ x, max (x-t) 0 ∂μ = ∫ x, max (x-t) 0 ∂ν) : μ = ν :=
  μ.ext_of_Ici ν fun _ ↦ le_antisymm (tail_le hi hj h _) (tail_le hj hi (fun t ↦ (h t).symm) _)

end

/-- Construct the law with prescribed inclusive and strict tail functions. -/
lemma exists_law_of_tail {ge gt : ℝ → ℝ} {mass : ℝ}
    (anti : Antitone gt) (limTop : Tendsto gt atTop (𝓝 0))
    (limBot : Tendsto gt atBot (𝓝 mass))
    (left : ∀ s, Tendsto gt (𝓝[<] s) (𝓝 (ge s)))
    (right : ∀ s, Tendsto gt (𝓝[>] s) (𝓝 (gt s))) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ.real univ = mass ∧
      (∀ s, μ.real (Ici s) = ge s) ∧ (∀ s, μ.real (Ioi s) = gt s) := by
  let F : StieltjesFunction ℝ := {
    toFun := fun x ↦ -gt x
    mono' := fun _ _ h ↦ neg_le_neg (anti h)
    right_continuous' := fun x ↦ continuousWithinAt_Ioi_iff_Ici.mp (right x).neg }
  have gt0 s : 0 ≤ gt s :=
    le_of_tendsto limTop ((eventually_ge_atTop s).mono fun _ h ↦ anti h)
  have hi : Tendsto F atTop (𝓝 0) := by simpa using limTop.neg
  have lo : Tendsto F atBot (𝓝 (-mass)) := limBot.neg
  have hu : F.measure univ = ENNReal.ofReal mass := by
    rw [F.measure_univ lo hi, sub_neg_eq_add, zero_add]
  refine ⟨F.measure, ⟨hu.trans_lt ENNReal.ofReal_lt_top⟩, ?_, ?_, ?_⟩
  · rw [Measure.real, hu, ENNReal.toReal_ofReal]
    exact ge_of_tendsto' limBot gt0
  · intro s
    have hl : Function.leftLim F s = -ge s := leftLim_eq_of_tendsto (left s).neg
    rw [Measure.real, F.measure_Ici hi, hl, sub_neg_eq_add, zero_add, ENNReal.toReal_ofReal]
    exact ge_of_tendsto' (left s) gt0
  · intro s
    rw [Measure.real, F.measure_Ioi hi, show F s = -gt s from rfl, sub_neg_eq_add, zero_add,
        ENNReal.toReal_ofReal (gt0 s)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
