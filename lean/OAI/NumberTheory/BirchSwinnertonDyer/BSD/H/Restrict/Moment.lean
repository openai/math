module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Growth
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Simplex moments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Real Filter Finset MeasureTheory

namespace Moments

variable {ι : Type} [Fintype ι]

lemma refresh [DecidableEq ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ι) :
    MeasurePreserving (fun p ↦ Function.update p.1 i p.2)
      ((Measure.pi (fun _ : ι ↦ μ)).prod μ) (Measure.pi (fun _ : ι ↦ μ)) := by
  have hm : Measurable (fun p : (ι → ℝ) × ℝ ↦ Function.update p.1 i p.2) := by
    fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hs)]
  let t := Function.update s i Set.univ
  have e : (fun p : (ι → ℝ) × ℝ ↦ Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s)
      = Set.univ.pi t ×ˢ s i := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, by simpa using h i⟩
      by_cases hj : j = i
      · simp [hj,t]
      · simpa [t,Function.update_of_ne hj] using h j
    · rintro ⟨h,k⟩ j
      by_cases hj : j = i
      · simpa [hj]
      · simpa [t,Function.update_of_ne hj] using h j
  rw [e, Measure.prod_prod, Measure.pi_pi,
    ← prod_erase_mul _ _ (mem_univ i), show t i = Set.univ from Function.update_self ..,
    measure_univ, mul_one]
  conv_rhs => rw [← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  exact prod_congr rfl fun j hj ↦ by simp [t,Function.update_of_ne (mem_erase.mp hj).1]

lemma refresh_cube [DecidableEq ι] (i : ι) (f : (ι → ℝ) → ℝ) (hc : Continuous f) :
    (∫ x in Set.Icc 0 1, f x) =
      ∫ x in Set.Icc 0 1, ∫ t in Set.Icc (0:ℝ) 1, f (Function.update x i t) := by
  let μ := volume.restrict (Set.Icc (0:ℝ) 1)
  let ν := volume.restrict (Set.Icc (0:ι → ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have h : MeasurePreserving (fun p ↦ Function.update p.1 i p.2) (ν.prod μ) ν := by
    have e : ν = Measure.pi (fun _ ↦ μ) := by
      unfold ν
      rw [← Set.pi_univ_Icc]
      exact Measure.restrict_pi_pi _ _
    rw [e]
    exact refresh μ i
  calc
    (∫ x, f x ∂ν) = ∫ p, f (Function.update p.1 i p.2) ∂ν.prod μ := by
      conv_lhs => rw [← h.map_eq]
      exact integral_map h.measurable.aemeasurable hc.aestronglyMeasurable
    _ = _ := integral_prod _ ((h.integrable_comp hc.aestronglyMeasurable).mpr
      (hc.continuousOn.integrableOn_compact isCompact_Icc))

private lemma segment {a k : ℝ} (hk : 1 ≤ k) (ha : a ≤ 1) {n : ℕ} (hn : 0 < n) :
    (∫ t in Set.Icc (0:ℝ) 1, (max 0 (a-k*t))^n) =
    (max 0 a)^(n+1)/((n+1:ℝ)*k) := by
  have kpos : 0 < k := zero_lt_one.trans_le hk
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have vanish (u : ℝ) (hu : a/k ≤ u) (hu' : u ≤ 1) :
      (∫ t in u..1, (max 0 (a-k*t))^n) = 0 := by
    calc
      _ = ∫ _t in u..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hu'] at ht
        have := (div_le_iff₀ kpos).mp (hu.trans ht.1)
        dsimp
        rw [max_eq_left (by linarith), zero_pow hn.ne']
      _ = 0 := intervalIntegral.integral_zero
  rcases le_total a 0 with h|h
  · rw [vanish 0 ((div_nonpos_of_nonpos_of_nonneg h kpos.le)) zero_le_one, max_eq_left h]
    simp
  rw [max_eq_right h]
  have hk0 : 0 ≤ a/k := div_nonneg h kpos.le
  have hk1 : a/k ≤ 1 := (div_le_one kpos).mpr (ha.trans hk)
  have cont : Continuous (fun t ↦ (max 0 (a-k*t))^n) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable 0 (a/k)) (cont.intervalIntegrable _ _), vanish _ le_rfl hk1, add_zero]
  let F (t : ℝ) := -((a-k*t)^(n+1))/((n+1:ℝ)*k)
  calc
    _ = F (a/k) - F 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (cont.intervalIntegrable _ _)
      intro t ht
      rw [Set.uIcc_of_le hk0] at ht
      have tp := (le_div_iff₀ kpos).mp ht.2
      rw [max_eq_right (by linarith)]
      have d : HasDerivAt (fun t ↦ a-k*t) (-k) t := by
        simpa using ((hasDerivAt_id' t).const_mul k).const_sub a
      convert! ((d.pow (n+1)).neg.div_const ((n+1:ℝ)*k)) using 1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp
    _ = _ := by simp [F,mul_div_cancel₀ a kpos.ne',neg_div]

/-- Power moment of a linear simplex score, on the unit cube. -/
lemma simplex_power (k : ι → ℝ) (hk : ∀ i, 1 ≤ k i) (s : Finset ι) (n : ℕ) (hn : 0 < n) :
    (∫ x in Set.Icc (0:ι → ℝ) 1, (max 0 (1-∑ i ∈ s, k i * x i))^n) =
      (∏ i ∈ s, (k i)⁻¹) * (n.factorial : ℝ) / (s.card+n).factorial := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    have : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    simp [Measure.real, Real.volume_Icc_pi, this]
  | @insert i s hi ih =>
    rw [refresh_cube i _ (by fun_prop)]
    let a (x : ι → ℝ) := 1-∑ j ∈ s, k j * x j
    have a_le x (hx : x ∈ Set.Icc 0 1) : a x ≤ 1 :=
      sub_le_self _ (sum_nonneg fun j _ ↦ mul_nonneg (zero_le_one.trans (hk j)) (hx.1 j))
    have eq x t : 1 - ∑ j ∈ insert i s, k j * Function.update x i t j = a x - k i * t := by
      unfold a
      rw [sum_insert hi, Function.update_self, add_comm, ← sub_sub]
      congr 2
      apply sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    simp_rw [eq]
    calc
      _ = ∫ x in Set.Icc 0 1, (max 0 (a x))^(n+1) / ((n+1:ℝ)*k i) :=
        setIntegral_congr_fun measurableSet_Icc fun x hx ↦ segment (hk i) (a_le x hx) hn
      _ = _ := by
        unfold a
        rw [integral_div, ih _ (Nat.succ_pos n), Nat.factorial_succ,
          card_insert_of_notMem hi, prod_insert hi,
          show s.card + 1 + n = s.card + (n+1) by omega]
        push_cast
        have : 0 < k i := zero_lt_one.trans_le (hk i)
        field_simp

end Moments

open P2 SharedCat Primary

variable {ι : Type} [Fintype ι]

lemma positiveMoment_congr (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t, 0 ≤ t → μ.real (Set.Ioi t) = ν.real (Set.Ioi t))
    (n : ℕ) (hn : 0 < n) :
    ∫ x, (max 0 x)^n ∂μ = ∫ x, (max 0 x)^n ∂ν := by
  have h' t ht := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
    (h t ht)
  have e : μ.restrict (Set.Ioi 0) = ν.restrict (Set.Ioi 0) := by
    apply Measure.ext_of_Iic
    intro t
    rw [← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _),
      Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      Measure.restrict_apply measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi,
      Set.Ioi_inter_Ioi, h' _ le_rfl, h' _ (le_max_right _ _)]
  have half (ρ : Measure ℝ) :
      ∫ x in Set.Ioi 0, (max 0 x)^n ∂ρ = ∫ x, (max 0 x)^n ∂ρ := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    rcases lt_or_ge 0 x with hx|hx
    · simp [hx]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from not_lt.mpr hx),
        max_eq_left hx, zero_pow hn.ne']
  rw [← half μ, e, half]

lemma simplexValue_moment (k : ι → ℝ) (hk : ∀ i, 1 ≤ k i) (n : ℕ) (hn : 0 < n) :
    (∫ x in Set.Icc (0:Axis ι → ℝ) 1, (max 0 (simplexValue k x))^n) =
      (∏ i, (k i)⁻¹) * n.factorial / (Nat.card ι + 1 + n).factorial := by
  let w : Axis ι → ℝ := WithBot.recBotCoe 1 k
  have e x : simplexValue k x = 1 - ∑ i, w i * x i := by
    rw [sum_axis]; simp [w,simplexValue,sub_sub]
  simp_rw [e]
  rw [Moments.simplex_power w _ _ n hn, card_univ, prod_axis]
  · have card : Fintype.card (Axis ι) = Nat.card ι + 1 := by
      change Fintype.card (Option ι) = _
      simp [Nat.card_eq_fintype_card]
    simp [card,w]
  · intro i
    induction i using WithBot.recBotCoe
    · exact le_rfl
    · exact hk _

variable {I : Ink ι}
  {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
  {W : ℝ} {g : Layout I X}

lemma simplex_moment (hg : g.Good W) {a : Blob I} (hb : a.B.μ ≤ W)
    (hk : ∀ i, 1 ≤ a.k i) (n : ℕ) (hn : 0 < n) :
    (∫ x, x^n ∂(g.simplex a).law) =
      size (g.pad a.tint a.B) *
        ((∏ i, (a.k i)⁻¹) * n.factorial / (Nat.card ι + 1 + n).factorial) := by
  have ha : a.OK W := ⟨hb, fun i ↦ zero_le_one.trans (hk i)⟩
  let c : NNReal := ⟨size (g.pad a.tint a.B), size_nonneg _⟩
  let μ := volume.restrict (Set.Icc (0:Axis ι → ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Icc_pi]⟩
  have tail t (ht : 0 ≤ t) : (g.simplex a).law.real (Set.Ioi t) =
      (c • μ.map (simplexValue a.k)).real (Set.Ioi t) := by
    rw [Score.law_Ioi, hg.simplex_strict_size ha ht, Measure.real, Measure.smul_apply,
      Measure.map_apply (continuous_simplexValue _).measurable measurableSet_Ioi]
    unfold μ
    rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_comm,
      ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rfl
  calc
    _ = ∫ x, (max 0 x)^n ∂(g.simplex a).law := by
      apply integral_congr_ae
      filter_upwards [((g.simplex a).const_le_iff_ae 0).mp (g.simplex_nonneg a)] with x hx
      rw [max_eq_right hx]
    _ = ∫ x, (max 0 x)^n ∂(c • μ.map (simplexValue a.k)) :=
      positiveMoment_congr _ _ tail n hn
    _ = _ := by
      unfold μ
      rw [integral_smul_nnreal_measure, integral_map (by fun_prop) (by fun_prop),
        simplexValue_moment _ hk n hn]
      rfl

lemma simplex_inner_self (hg : g.Good W) {a : Blob I} (hb : a.B.μ ≤ W)
    (hk : ∀ i, 1 ≤ a.k i) :
    (g.simplex a).inner (g.simplex a) =
      size (g.pad a.tint a.B) *
        ((∏ i, (a.k i)⁻¹) * 2 / (Nat.card ι + 1 + 2).factorial) := by
  rw [Score.inner_self, simplex_moment hg hb hk 2 (by decide)]
  norm_num

variable {r : Round ι}

/-- A witness blob at the small scales of a stage. -/
structure Stage.Shape (s : Stage r) (a : Blob I) : Prop where
  height : a.B.h = s.h
  len : a.B.len = s.ℓ
  tint : I.frac a.tint = r.tint
  slope : a.k = fun i : ι ↦ (s.v i)⁻¹

namespace Stage.Shape

variable {s : Stage r} {a : Blob I} (ha : s.Shape a)
include ha

lemma usable (hr : r.Ok) : a.B.μ ≤ r.W := by
  rw [FreqBox.μ, ha.height, ha.len]
  linarith only [hr.h_mul s, hr.W_pos]

lemma one_le (hr : r.Ok) (i) : 1 ≤ a.k i := by
  rw [ha.slope]
  apply (one_le_inv₀ (hr.v_pos s i)).mpr
  exact (hr.v_le s i).trans (pow_le_one₀ r.ε_pos.le r.ε_lt.le)

lemma ok (hr : r.Ok) : a.OK r.W :=
  ⟨ha.usable hr, fun i ↦ zero_le_one.trans (ha.one_le hr i)⟩

variable (hr : r.Ok) (hg : g.Good r.W)
include hr hg

omit [CompleteSpace X] in
lemma volume :
    size (g.pad a.tint a.B) * (∏ i, (a.k i)⁻¹) =
      size (⊤:X) * s.V := by
  rw [hg.pad_size _ (ha.usable hr), ha.tint, ha.slope, FreqBox.μ,
    ha.height, ha.len, Round.Ok.V_eq, s.v_bot]
  simp only [inv_inv]
  ring

lemma trace : (g.simplex a).trace = size (⊤:X) * s.m := by
  have h := simplex_moment hg (ha.usable hr) (ha.one_le hr) 1 (by decide)
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,mul_one] at h
  rw [Score.trace, h, ← mul_div_assoc, ha.volume hr hg, Stage.m, Round.D, mul_div_assoc]

lemma inner_self :
    (g.simplex a).inner (g.simplex a) = size (⊤:X) * s.σ^2 := by
  rw [simplex_inner_self hg (ha.usable hr) (ha.one_le hr), ← mul_div_assoc,
    ← mul_assoc, ha.volume hr hg, hr.σ_sq, Stage.m]
  change _ / ((r.D+1+1).factorial:ℝ) = _
  rw [Nat.factorial_succ]
  push_cast
  rw [show (r.D:ℝ)+1+1 = r.D+2 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Stage.Shape

lemma simplex_L2 (g : Layout I X) (a) : (g.simplex a).L2 :=
  Score.Bounded.l2 ⟨0,1,g.simplex_nonneg a,g.simplex_le_one a⟩

lemma simplex_inner_integral (g : Layout I X) (a b) :
    (g.simplex a).inner (g.simplex b) =
      ∫ v in Set.Ioc (0:ℝ) 1, ∫ u in Set.Ioc (0:ℝ) 1,
        size ((g.simplex a).level u ⊓ (g.simplex b).level v) := by
  rw [Score.inner_interval (simplex_L2 g a) zero_le_one (g.simplex_nonneg b) (g.simplex_le_one b),
    intervalIntegral.integral_of_le zero_le_one, zero_mul, zero_add]
  simp_rw [Score.deg_interval zero_le_one (g.simplex_nonneg a) (g.simplex_le_one a),
    intervalIntegral.integral_of_le zero_le_one, zero_mul, zero_add]

/-- Pairing for two bands equals the second moment on the overlap,
provided both fit in one usable rectangle. -/
lemma band_inter (hg : g.Good W) (B : FreqBox) (hu : B.μ ≤ W)
    (a : Blob I) (k : 0 ≤ a.k) (b c : FreqBox)
    (ha : a.B ≤ B) (hb : b ≤ B) (hc : c ≤ B)
    (bh : b.h = a.B.h) (ch : c.h = a.B.h)
    (meet : a.B.band ∩ b.band = c.band) :
    (g.simplex a).inner (g.simplex {a with B:=b}) =
      (g.simplex {a with B:=c}).inner (g.simplex {a with B:=c}) := by
  rw [simplex_inner_integral,simplex_inner_integral]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu'
  let C := Chart.plain hg hu a.tint a.paint
  let d : ι → Bool := fun _ ↦ false
  have ra := C.R_level (a:=a) k ha rfl d rfl hu'.1
  have rb := C.R_level (a:={a with B:=b}) k hb rfl d rfl hv.1
  have rc (t : ℝ) (ht : 0 < t) := C.R_level (a:={a with B:=c}) k hc rfl d rfl ht
  dsimp only
  congr 1
  apply (ra.inf rb).eq ((rc u hu'.1).inf (rc v hv.1))
  apply Eventually.of_forall
  intro p
  apply propext
  change (u ≤ Chart.score B a.B d a.k p ∧ v ≤ Chart.score B b d a.k p) ↔
    (u ≤ Chart.score B c d a.k p ∧ v ≤ Chart.score B c d a.k p)
  have test (J : FreqBox) (hJ : J.h = a.B.h) {t : ℝ} (ht : 0 < t) :
      t ≤ Chart.score B J d a.k p ↔
        Chart.band B p ∈ J.band ∧ t ≤ simplexValue a.k (Chart.ages B a.B d p) := by
    have age : Chart.ages B J d p = Chart.ages B a.B d p := by
      unfold Chart.ages; rw [hJ]
    by_cases hp : Chart.band B p ∈ J.band <;> simp [Chart.score,hp,age,not_le.mpr ht]
  rw [test a.B rfl hu'.1, test b bh hv.1, test c ch hu'.1, test c ch hv.1, ← meet, Set.mem_inter_iff]
  tauto

namespace Stage.Shape

variable {s : Stage r} {a b : Blob I} (ha : s.Shape a)
include ha

private lemma overlap_sorted (hb : s.Shape b) (hr : r.Ok) (hg : g.Good r.W)
    (ht : a.tint = b.tint) (hp : a.paint = b.paint)
    (hab : a.B.x ≤ b.B.x) (hd : b.B.x - a.B.x < s.ℓ) :
    (g.simplex a).inner (g.simplex b) =
      size (⊤:X) * s.σ^2 * (1 - (b.B.x - a.B.x) / s.ℓ) := by
  have ax : a.B.y - a.B.x = s.ℓ := ha.len
  have bx : b.B.y - b.B.x = s.ℓ := hb.len
  have hh := hb.height.trans ha.height.symm
  have hy : a.B.y ≤ b.B.y := by linarith only [hab,ax,bx]
  have len : b.B.y - a.B.x ≤ 2*s.ℓ := by linarith only [bx,hd]
  have span : b.B.y - a.B.x ≤ 0.54 := by linarith only [len,hr.ℓ_small s]
  let B : FreqBox := ⟨a.B.x,b.B.y,a.B.h,a.B.xy.trans_le hy,span,a.B.pos⟩
  let c : FreqBox := ⟨b.B.x,a.B.y,a.B.h,by linarith only [hd,ax],
    (sub_le_sub hy hab).trans span,a.B.pos⟩
  have hu : B.μ ≤ r.W := by
    change a.B.h * _ ≤ _
    rw [ha.height]
    exact (mul_le_mul_of_nonneg_left len s.h_pos.le).trans (hr.h_mul s)
  have aB : a.B ≤ B := ⟨FreqBox.band_subset.mpr ⟨le_rfl,hy⟩,le_rfl⟩
  have bB : b.B ≤ B := ⟨FreqBox.band_subset.mpr ⟨hab,le_rfl⟩,hh.le⟩
  have cB : c ≤ B := ⟨FreqBox.band_subset.mpr ⟨hab,hy⟩,le_rfl⟩
  have meet : a.B.band ∩ b.B.band = c.band := by
    rw [FreqBox.band,FreqBox.band,Set.Ico_inter_Ico,max_eq_right hab,min_eq_left hy]; rfl
  have uc := (FreqBox.μ_mono cB).trans hu
  have eb : b = {a with B:=b.B} :=
    Blob.ext rfl ht.symm hp.symm (hb.slope.trans ha.slope.symm)
  have len_c : c.len = a.B.len * (1 - (b.B.x - a.B.x) / s.ℓ) := by
    rw [ha.len,mul_sub,mul_div_cancel₀ _ s.ℓ_pos.ne']
    unfold FreqBox.len
    dsimp [c]; linear_combination ax
  conv_lhs => rw [eb]
  rw [band_inter hg B hu a (ha.ok hr).nn b.B c aB bB cB hh rfl meet,
    ← ha.inner_self hr hg,
    simplex_inner_self hg (a := {a with B:=c}) uc (ha.one_le hr),
    simplex_inner_self hg (ha.usable hr) (ha.one_le hr)]
  dsimp only
  rw [hg.pad_size _ uc, hg.pad_size _ (ha.usable hr),
    FreqBox.μ, FreqBox.μ, len_c, show c.h = a.B.h from rfl]
  ring

/-- Pairing (hence covariance) of band translates in a group. -/
lemma overlap (hb : s.Shape b) (hr : r.Ok) (hg : g.Good r.W)
    (ht : a.tint = b.tint) (hp : a.paint = b.paint)
    (hd : |a.B.x - b.B.x| < s.ℓ) :
    (g.simplex a).inner (g.simplex b) =
      size (⊤:X) * s.σ^2 * (1 - |a.B.x - b.B.x| / s.ℓ) := by
  rcases le_total a.B.x b.B.x with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hd ⊢
    exact ha.overlap_sorted hb hr hg ht hp h hd
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd ⊢
    rw [Score.inner_comm]
    exact hb.overlap_sorted ha hr hg ht.symm hp.symm h hd

end Stage.Shape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
