module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Max
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Calls
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Layer.Layer
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy
open P2 SharedCat MeasureTheory Set Filter
open scoped BigOperators Topology

section
variable {L : Type*} [CompleteLattice L]

structure Box (h : ℝ) (f : Score L) : Prop where
  lo : Score.const (-h) ≤ f
  hi : f ≤ Score.const h

variable [MetricSpace L] [LengthLattice L] [CompleteSpace L] {h : ℝ}
  {f g : Score L}

theorem Box.l2 (hf : Box h f) : f.L2 := Score.Bounded.l2 ⟨_, _, hf.lo, hf.hi⟩

end

/-- Finite uniform law of readings bounded by h. -/
structure Ensemble (L : Type*) [CompleteLattice L] (I : Type*) (h : ℝ) where
  f : I → Score L
  box (i) : Box h (f i)
  nonneg : 0 ≤ h

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {I : Type*} [Fintype I] [Nonempty I] {h : ℝ}

namespace Ensemble
variable (E : Ensemble L I h)

def d (x : L) : ℝ := 𝔼 i, (E.f i).deg x

omit [Nonempty I] in
@[simp] lemma d_bot : E.d ⊥ = 0 := by simp [d]

lemma delta {x y : L} (hxy : x ≤ y) :
    |E.d y - E.d x| ≤ h * (size y - size x) := by
  rw [d, d, ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le ..).trans (Finset.expect_le Finset.univ_nonempty fun i _ =>
    Score.deg_delta_abs (E.box i).l2.l1 (E.box i).lo (E.box i).hi hxy)

lemma continuous : Continuous E.d := by
  apply LipschitzWith.continuous (K := ⟨h, E.nonneg⟩)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, LengthLattice.dist_eq]
  apply (abs_sub_le _ (E.d (x ⊓ y)) _).trans
  rw [abs_sub_comm _ (E.d y)]
  apply (add_le_add (E.delta inf_le_left) (E.delta inf_le_right)).trans
  rw [← mul_add]
  apply le_of_eq
  congr 1
  linarith [size_inf_add_size_sup x y]

lemma upper (x : L) : E.d x ≤ h * size x := by
  simpa using (abs_le.mp (E.delta (bot_le (a := x)))).2

def problem : MaxProblem L where
  dom := univ
  deg := E.d
  nonempty := ⟨⊥, trivial⟩
  bounded := ⟨_, fun x _ =>
    (E.upper x).trans (mul_le_mul_of_nonneg_left (size_mono le_top) E.nonneg)⟩
  closed _ := by simpa using isClosed_le continuous_const E.continuous
  inf_mem _ _ _ _ := trivial
  sup_mem _ _ _ _ := trivial
  supermodular := by
    intro x y _ _
    unfold d
    rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun i _ => Score.deg_supermodular (E.box i).l2.l1 x y

lemma bottom (t) (ht : h < t) : E.problem.level t = ⊥ := by
  apply bot_unique
  apply E.problem.winner_le ht _ (E.problem.wins_level _)
  refine E.problem.wins_of_ge trivial ((E.problem.price h).value_le fun x _ => ?_)
  change E.d _ + _ ≤ E.d _ + _
  rw [E.d_bot, size_bot]
  linarith [E.upper x]

lemma top : E.problem.level (-h) = ⊤ := by
  refine top_unique (E.problem.wins_of_ge trivial
    ((E.problem.price (-h)).value_le fun x _ => ?_)).le_level
  change E.d _ + _ ≤ E.d _ + _
  linarith [(abs_le.mp (E.delta (le_top (a := x)))).1]

def mean : Score L where
  level := E.problem.level
  left := by intro t; simpa [iInf_subtype] using E.problem.level_eq_iInf E.problem.wins_level t
  exhaustive := top_unique (le_iSup_of_le (-h) E.top.ge)
  separates := bot_unique (iInf_le_of_le (h + 1) (E.bottom _ (by linarith)).le)

lemma mean_box : Box h E.mean where
  lo := (Score.const_le_iff ..).mpr E.top
  hi := by
    intro t
    rw [Score.level_const]
    split
    · exact le_top
    · exact (E.bottom _ (not_le.mp ‹_›)).le

lemma mean_l2 : E.mean.L2 := E.mean_box.l2

def bid (t : ℝ) (x : L) := E.d x - t * size x

lemma best (t) (x) : E.bid t x ≤ E.bid t (E.mean.level t) := by
  simp only [bid, sub_eq_add_neg, ← neg_mul]
  exact (E.problem.le_transform trivial t).trans_eq (E.problem.wins_level t).2.symm

/-! ## Layer formula -/

private lemma step_mul (a b : ℝ) :
    Integrable (fun t => Layer.step a b t t) ∧
    (∫ t, Layer.step a b t t) = (b ^ 2 - a ^ 2) / 2 := by
  wlog hab : a ≤ b generalizing a b
  · have := this b a (le_of_not_ge hab)
    have eq (t : ℝ) : Layer.step a b t t = -Layer.step b a t t := (neg_sub ..).symm
    simp_rw [eq, integral_neg]
    exact ⟨this.1.neg, by rw [this.2]; ring⟩
  have hi : IntegrableOn (fun t => t) (Ioc a b) :=
    (continuous_id'.intervalIntegrable _ _).1
  have eq : (fun t => Layer.step a b t t) = (Ioc a b).indicator (fun t => t) := by
    ext t
    rw [Layer.step_eq_of_le hab]
    simp [indicator_apply]
  rw [eq, integrable_indicator_iff measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hab, integral_id]
  exact ⟨hi, rfl⟩

private lemma norm_layer {T : Score L} (hT : T.L2) :
    Integrable (fun t => t * size (T.level t) - if t ≤ 0 then t * size (⊤ : L) else 0) ∧
    (∫ t, t * size (T.level t) - if t ≤ 0 then t * size (⊤ : L) else 0) =
      T.inner T / 2 := by
  have hi : Integrable (Function.uncurry (fun x t => Layer.step 0 x t t)) (T.law.prod volume) := by
    rw [integrable_prod_iff]
    · refine ⟨.of_forall fun x => (step_mul ..).1, ?_⟩
      have hp (x t) : ‖Layer.step 0 x t t‖ = Layer.step 0 x t t := by
        apply Real.norm_of_nonneg; unfold Layer.step; split_ifs <;> linarith
      simp_rw [Function.uncurry, hp, (step_mul ..).2]
      simpa using (MemLp.integrable_sq hT).div_const 2
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry Layer.step
      refine Measurable.sub (Measurable.ite (measurableSet_le ?_ ?_) ?_ ?_)
        (Measurable.ite (measurableSet_le ?_ ?_) ?_ ?_) <;> fun_prop
  have eq (t) :
      t * size (T.level t) - (if t ≤ 0 then t * size (⊤ : L) else 0) =
      ∫ x, Layer.step 0 x t t ∂T.law := by
    change _ = ∫ x, (Ici t).indicator (fun _ => t) x - _ ∂_
    rw [integral_sub ((integrable_const _).indicator measurableSet_Ici) (integrable_const _),
      integral_indicator measurableSet_Ici, setIntegral_const, integral_const, T.law_Ici,
      T.law_univ]
    split <;> simp [smul_eq_mul, mul_comm]
  simp_rw [eq]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi]
  simp_rw [(step_mul ..).2]
  simp [integral_div, Score.inner_self]

variable {T : Score L}

/-- Gain over testing bottom (t positive) or top (t nonpositive). -/
def gain (T : Score L) (t : ℝ) :=
  E.bid t (T.level t) - if t ≤ 0 then E.bid t ⊤ else 0

def cross (T : Score L) := 𝔼 i, (E.f i).inner T

omit [Nonempty I] in
lemma layer_cross (hT : T.L2) :
    Integrable (fun t => E.d (T.level t) - if t ≤ 0 then E.d ⊤ else 0) ∧
    (∫ t, E.d (T.level t) - if t ≤ 0 then E.d ⊤ else 0) = E.cross T := by
  let c (i : I) (t : ℝ) :=
    (E.f i).deg (T.level t) - if t ≤ 0 then (E.f i).trace else 0
  have eq : (fun t => E.d (T.level t) - if t ≤ 0 then E.d ⊤ else 0) =
      fun t => 𝔼 i, c i t := by
        ext t; by_cases ht : t ≤ 0 <;> simp [ht, c, d, Finset.expect_sub_distrib]
  rw [eq]
  have hc (i) : Integrable (c i) := (E.box i).l2.integrable_layer hT
  simp_rw [cross, Finset.expect_eq_sum_div_card]
  have hs := (integrable_finsetSum Finset.univ fun i _ => hc i).div_const
    (Finset.univ.card (α := I) : ℝ)
  refine ⟨hs, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun i _ => hc i)]
  simp_rw [Score.inner_layer (E.box _).l2 hT]
  rfl

omit [Nonempty I] in
lemma layer (hT : T.L2) :
    Integrable (E.gain T) ∧ (∫ t, E.gain T t) = E.cross T - T.inner T / 2 := by
  have eq : E.gain T = fun t =>
      (E.d (T.level t) - if t ≤ 0 then E.d ⊤ else 0) -
      (t * size (T.level t) - if t ≤ 0 then t * size (⊤ : L) else 0) := by
    ext t; simp only [gain, bid]; split <;> ring
  obtain ⟨ic, c⟩ := E.layer_cross hT
  obtain ⟨inorm, norm⟩ := norm_layer hT
  rw [eq, integral_sub ic inorm, c, norm]
  exact ⟨ic.sub inorm, rfl⟩

/-- The strike function. -/
def strike (t : ℝ) := E.bid t (E.mean.level t)

lemma call (t : ℝ) :
    E.strike t = ∫ x, max (x - t) 0 ∂E.mean.law := by
  refine (integral_call_eq measurable_id' (f := E.strike) ?_ ?_ t).2.symm
  · intro x y
    change (_ - _) * -E.mean.law.real (Ici x) ≤ E.bid y _ - E.bid x _
    rw [Score.law_Ici]
    calc
      _ = E.bid y (E.mean.level x) - E.bid x (E.mean.level x) := by unfold bid; ring
      _ ≤ _ := sub_le_sub (E.best ..) le_rfl
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop h] with u hu
    simp [strike, bid, Score.level_bot_of_lt E.mean_box.hi hu]

lemma d_mean (t) : E.d (E.mean.level t) = E.mean.deg (E.mean.level t) := by
  apply sub_left_inj (a := t * size (E.mean.level t)) |>.mp
  rw [Score.deg_own E.mean_l2.l1]
  exact E.call t

lemma d_top : E.d ⊤ = E.mean.trace := by
  simpa [Score.level_top_of_le E.mean_box.lo (le_refl _)] using E.d_mean (-h)

/-- Twice integrated strike gain (the integrand automatically vanishes outside
`[-h,h]`). -/
def energy := 2 * ∫ t, E.gain E.mean t

lemma cross_mean : E.cross E.mean = E.mean.inner E.mean := by
  rw [← (E.layer_cross E.mean_l2).2]
  simp_rw [E.d_mean, E.d_top]
  exact (Score.inner_layer E.mean_l2 E.mean_l2).symm

/-- Integrate call minus baseline. The level mass × t part alone
integrates to half the squared norm (scalar integration); the level
moment part alone the whole squared norm (layer pairing with self). -/
lemma energy_sq : E.energy = E.mean.inner E.mean := by
  rw [energy, (E.layer E.mean_l2).2, E.cross_mean]
  ring

/-! ## Pairing inequality -/

lemma maximal (hT : T.L2) :
    E.cross T - T.inner T / 2 ≤ E.cross E.mean - E.mean.inner E.mean / 2 := by
  rw [← (E.layer hT).2, ← (E.layer E.mean_l2).2]
  exact integral_mono (E.layer hT).1 (E.layer E.mean_l2).1
    fun t => sub_le_sub (E.best ..) le_rfl

def loss (T : Score L) := 𝔼 i, T.d₂ (E.f i) ^ 2

lemma loss_cross (hT : T.L2) :
    E.loss T = T.inner T + (𝔼 i, (E.f i).inner (E.f i)) - 2 * E.cross T := by
  simp_rw [loss, Score.d₂_sq_inner hT (E.box _).l2, Finset.expect_sub_distrib,
    Finset.expect_add_distrib, Fintype.expect_const, cross, Finset.mul_expect,
    Score.inner_comm T]

theorem minimal (hT : T.L2) : E.loss E.mean ≤ E.loss T := by
  rw [E.loss_cross E.mean_l2, E.loss_cross hT]
  linarith only [E.maximal hT]

lemma loss_segment {S : Score L} (hS : S.L2) (hT : T.L2) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    E.loss (S.scale (1 - r) + T.scale r) ≤
      (1 - r) * E.loss S + r * E.loss T - r * (1 - r) * S.d₂ T ^ 2 := by
  calc
    _ ≤ _ := Finset.expect_le_expect fun i _ => Score.cat hS hT (E.box i).l2 hr
    _ = _ := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const, Finset.expect_add_distrib,
        ← Finset.mul_expect, ← Finset.mul_expect]
      rfl

/-- Turn quadratic maximality into a first-order inequality. -/
private lemma first {a b c : ℝ} (h : ∀ r ∈ Ioc (0 : ℝ) 1, r * a ≤ r * b + r ^ 2 * c) : a ≤ b := by
  have ht : Tendsto (fun r => b + r * c) (𝓝[>] 0) (𝓝 b) := by
    have h₀ : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using (h₀.mul_const c).const_add b
  apply ge_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  exact le_of_mul_le_mul_left ((h r hr).trans_eq (by ring)) hr.1

theorem loss_mean (hT : T.L2) :
    E.loss E.mean + E.mean.d₂ T ^ 2 ≤ E.loss T := by
  refine first (c := E.mean.d₂ T ^ 2) fun r hr => ?_
  have h := (E.minimal ((E.mean_l2.scale _).add (hT.scale _))).trans
    (E.loss_segment E.mean_l2 hT ⟨hr.1.le, hr.2⟩)
  linarith only [h]

theorem unique (hT : T.L2) (h : E.loss T ≤ E.loss E.mean) : T = E.mean :=
  ((Score.d₂_eq_zero E.mean_l2 hT).mp (by nlinarith [E.loss_mean hT])).symm

theorem pairing (hT : T.L2) : E.cross T ≤ E.mean.inner T := by
  have hl := E.loss_mean hT
  rw [E.loss_cross hT, E.loss_cross E.mean_l2, E.cross_mean,
    Score.d₂_sq_inner E.mean_l2 hT] at hl
  linarith only [hl]

theorem pair_energy {K : Type*} [Fintype K] [Nonempty K] (F : Ensemble L K h) :
    (𝔼 k, E.cross (F.f k)) ≤ √E.energy * √F.energy := by
  calc
    _ ≤ F.cross E.mean := Finset.expect_le_expect fun k _ =>
      (E.pairing (F.box k).l2).trans_eq (Score.inner_comm ..)
    _ ≤ E.mean.inner F.mean := (F.pairing E.mean_l2).trans_eq (Score.inner_comm ..)
    _ ≤ _ := by
      rw [E.energy_sq, F.energy_sq, ← Score.d₂_zero_sq, ← Score.d₂_zero_sq,
        Real.sqrt_sq (Score.d₂_nonneg ..), Real.sqrt_sq (Score.d₂_nonneg ..)]
      exact (le_abs_self _).trans (Score.abs_inner E.mean_l2 F.mean_l2)

/-! ## Via cost -/

def price (t : ℝ) := cost h t (fun i => (E.f i).level)

lemma obj (t) (x : L) :
    objective h t (fun i => (E.f i).level) x =
      (h - t) * size (⊤ : L) - E.bid t x := by
  have eq (i : I) :
      (∫ s in -h..h, dirDist x ((E.f i).level s)) =
        h * size x - (E.f i).deg x := by
    have m : Antitone (fun s => size ((E.f i).level s ⊓ x)) :=
      fun _ _ h => size_mono (inf_le_inf ((E.f i).antitone h) le_rfl)
    simp only [dirDist, inf_comm x]
    rw [intervalIntegral.integral_sub intervalIntegrable_const m.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul, Score.deg_interval
      (neg_le_self E.nonneg) (E.box i).lo (E.box i).hi]
    ring
  simp_rw [objective, eq]
  rw [Finset.expect_sub_distrib, Fintype.expect_const, dirDist, bid, d]
  simp
  ring

lemma price_eq (t) : E.price t = (h - t) * size (⊤ : L) - E.bid t (E.mean.level t) := by
  simp_rw [price, cost, E.obj]
  exact ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (fun _ => sub_le_sub le_rfl (E.best ..)) (fun _ hw => ⟨_, hw⟩)

lemma gain_eq (t) :
    E.gain E.mean t =
      (if t ≤ 0 then E.price (-h) else (h - t) * size (⊤ : L)) - E.price t := by
  rw [gain, price_eq, price_eq, show E.mean.level (-h) = ⊤ from E.top]
  unfold bid
  split <;> ring

lemma support {t} (ht : t ∉ Ioc (-h) h) : E.gain E.mean t = 0 := by
  rcases le_or_gt t (-h) with ha | ha
  · rw [gain, Score.level_top_of_le E.mean_box.lo ha,
      _root_.ite_eq_left (ha.trans (by simpa using E.nonneg)), sub_self]
  · have hb : h < t := not_le.mp fun h => ht ⟨ha, h⟩
    rw [gain, Score.level_bot_of_lt E.mean_box.hi hb,
      _root_.ite_eq_right (E.nonneg.trans_lt hb).not_ge]
    simp [bid]

theorem compare (F : Ensemble L I h) {ε}
    (hp : ∀ t, |t| ≤ h → |E.price t - F.price t| ≤ ε) :
    E.energy - F.energy ≤ 8 * h * ε := by
  have hi := (E.layer E.mean_l2).1
  have hj := (F.layer F.mean_l2).1
  rw [energy, energy, ← mul_sub, ← integral_sub hi hj]
  let b := (Ioc (-h) h).indicator (fun _ => 2 * ε)
  have hb : Integrable b :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  calc
    _ ≤ 2 * ∫ t, b t := by
      gcongr 1
      refine integral_mono (hi.sub hj) hb ?_
      intro t
      change _ - _ ≤ (Ioc _ _).indicator _ t
      by_cases ht : t ∈ Ioc (-h) h
      · have ht' := abs_le.mp (hp t (abs_le.mpr ⟨ht.1.le, ht.2⟩))
        have hh := abs_le.mp (hp (-h) (by rw [abs_neg, abs_of_nonneg E.nonneg]))
        rw [E.gain_eq, F.gain_eq, indicator_of_mem ht]
        split <;> linarith
      · rw [E.support ht, F.support ht, indicator_of_notMem ht, sub_self]
    _ = _ := by
      simp only [b, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
        (neg_le_self E.nonneg), intervalIntegral.integral_const, smul_eq_mul]
      ring

end Ensemble

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy
