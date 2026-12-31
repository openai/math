module

public import OAI.Analysis.Langlands.WithBotToEReal
public import OAI.NumberTheory.Langlands.ERealIntegral
import OAI.MeasureTheory.Langlands.ReverseFatou
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Real approximations converging to upper-bounded extended real values. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp

open Analysis.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory Filter Topology

structure Upper (f : ℕ → ℝ) (x : EReal) : Prop where
  lt_top : x < ⊤
  tends : Tendsto (fun n => (f n : EReal)) atTop (𝓝 x)

variable {f g : ℕ → ℝ} {x y : EReal}

namespace Upper

theorem const (a : ℝ) : Upper (fun _ => a) ↑a :=
  ⟨EReal.coe_lt_top _, tendsto_const_nhds⟩

theorem mul (hf : Upper f x) {a : ℝ} (ha : 0 ≤ a) :
    Upper (fun n => a * f n) (↑a * x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb, _⟩ := EReal.exists_between_coe_real hf.lt_top
    exact (mul_le_mul_of_nonneg_left hb.le (EReal.coe_nonneg.mpr ha)).trans_lt (by
      rw [← EReal.coe_mul]; exact EReal.coe_lt_top _)
  · simp only [EReal.coe_mul]
    exact EReal.Tendsto.const_mul hf.tends
      (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))

theorem add (hf : Upper f x) (hg : Upper g y) : Upper (fun n => f n + g n) (x+y) := by
  refine ⟨EReal.add_lt_top hf.lt_top.ne hg.lt_top.ne, ?_⟩
  simp only [EReal.coe_add]
  exact (EReal.continuousAt_add (p := (x, y)) (.inl hf.lt_top.ne)
    (.inr hg.lt_top.ne)).tendsto.comp (hf.tends.prodMk_nhds hg.tends)

theorem sum {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ} {x : ι → EReal}
    (h : ∀ i, Upper (f i) (x i)) : Upper (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem ge (hf : Upper f x) (h : ∀ n, y ≤ ↑(f n)) : y ≤ x :=
  ge_of_tendsto' hf.tends h

end Upper

def floorAt (x : WithBot ℝ) (n : ℕ) := (max (wExtend x) ↑(-(n : ℝ))).toReal

theorem coe_floorAt (x : WithBot ℝ) (n) :
    (floorAt x n : EReal) = max (wExtend x) ↑(-(n : ℝ)) :=
  EReal.coe_toReal (max_lt (wExtend_lt_top _) (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le (le_max_right ..)).ne'

theorem le_floorAt (x : WithBot ℝ) (n) : x ≤ ↑(floorAt x n) := by
  rw [← wExtend_le, wExtend_coe, coe_floorAt]
  exact le_max_left ..

theorem range_floorAt {x : WithBot ℝ} {c : ℝ} (h : x ≤ ↑c) (n : ℕ) :
    floorAt x n ∈ Set.Icc (-(n : ℝ)) (max c 0) := by
  constructor <;> rw [← EReal.coe_le_coe_iff, coe_floorAt]
  · exact le_max_right ..
  · exact max_le ((wExtend_le.mpr h).trans (EReal.coe_le_coe_iff.mpr (le_max_left ..))) <|
      EReal.coe_le_coe_iff.mpr ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (le_max_right ..))

theorem upper_floorAt (x : WithBot ℝ) : Upper (floorAt x) (wExtend x) := by
  refine ⟨wExtend_lt_top _, ?_⟩
  simp only [coe_floorAt]
  have h : Tendsto (fun n : ℕ => (↑(-(n : ℝ)) : EReal)) atTop (𝓝 ⊥) :=
    EReal.tendsto_coe_atBot.comp <|
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := wExtend x)).max h

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {p : Ω → WithBot ℝ}

theorem integral_upper
    (hp : Measurable fun w => wExtend (p w))
    (hb : ∃ c : ℝ, ∀ w, p w ≤ ↑c) :
    (∀ n, Integrable (fun w => floorAt (p w) n) μ) ∧
      Upper (fun n => ∫ w, floorAt (p w) n ∂μ) (eIntegral μ (fun w => wExtend (p w))) := by
  obtain ⟨c, hc⟩ := hb
  have hi (n : ℕ) : Integrable (fun w => floorAt (p w) n) μ := by
    apply (integrable_const (max (n : ℝ) (max c 0))).mono'
    · exact (hp.max measurable_const).ereal_toReal.aestronglyMeasurable
    · filter_upwards with w
      obtain ⟨hl, hu⟩ := range_floorAt (hc w) n
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(neg_le_neg (le_max_left ..)).trans hl, hu.trans (le_max_right ..)⟩
  have le (n) : eIntegral μ (fun w => wExtend (p w)) ≤ ↑(∫ w, floorAt (p w) n ∂μ) := by
    rw [← eIntegral_coe (hi n)]
    exact eIntegral_mono fun w => wExtend_mono (le_floorAt _ _)
  refine ⟨hi, (le 0).trans_lt (EReal.coe_lt_top _),
    tendsto_of_le_liminf_of_limsup_le (le_liminf_of_le (h := Eventually.of_forall le)) ?_⟩
  simp_rw [← eIntegral_coe (hi _)]
  apply limsup_eIntegral_le _ hp.aemeasurable
    (fun _ => integrable_const (max c 0)) (integrable_const (max c 0))
  · exact fun n => ae_of_all _ fun w => EReal.coe_le_coe_iff.mpr (range_floorAt (hc w) n).2
  · exact ae_of_all _ fun w => wExtend_mono ((hc w).trans
      (WithBot.coe_le_coe.mpr (le_max_left ..)))
  · exact ae_of_all _ fun _ => tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact ae_of_all _ fun _ => (upper_floorAt _).tends.limsup_eq.le
  · exact fun n => (hi n).aemeasurable.coe_real_ereal

def extendAdd : WithBot ℝ →+ EReal where
  toFun := wExtend
  map_zero' := rfl
  map_add' := wExtend_add

theorem extend_mul {a : ℝ} (ha : 0 ≤ a) (z : WithBot ℝ) :
    wExtend (↑a * z) = ↑a * wExtend z := by
  rcases eq_or_lt_of_le ha with h | h
  · rw [← h]; simp
  cases z with
  | bot => rw [WithBot.mul_bot (by exact_mod_cast h.ne'), wExtend_bot, EReal.coe_mul_bot_of_pos h]
  | coe z => rw [← WithBot.coe_mul, wExtend_coe, EReal.coe_mul, wExtend_coe]

theorem le_sum {ι : Type} [Fintype ι] {z : WithBot ℝ} {a : ι → ℝ} {p : ι → WithBot ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (h : ∀ f : ι → ℝ, (∀ i, p i ≤ ↑(f i)) → z ≤ ↑(∑ i, a i * f i)) :
    z ≤ ∑ i, ↑(a i) * p i := by
  rw [← wExtend_le, show wExtend = extendAdd from rfl, map_sum]
  change wExtend z ≤ ∑ i, wExtend _
  simp_rw [extend_mul (ha _)]
  apply (Upper.sum _ (fun i => (upper_floorAt (p i)).mul (ha i))).ge
  exact fun n => wExtend_mono (h _ (fun i => le_floorAt (p i) n))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp
