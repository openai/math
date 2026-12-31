module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Information

open MeasureTheory Real Set
open scoped ENNReal

variable {I : Type*} [Fintype I]

/-- The two entropy estimates will have this common form. To see the arithmetic:
only half the indices can have `T * b i` bigger than two. -/
lemma diagonalEstimate {T v : ℝ} (hT : 0 ≤ T) (hv : 0 ≤ v)
    (hcard : (Fintype.card I : ℝ) = T ^ 2)
    (a b c : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (hs : ∑ i, b i ≤ T) (hs' : ∑ i, c i ≤ 1)
    (h : ∀ i, v ≤ 2 * a i + 2 * (T * b i) * c i) :
    T ^ 2 * v / 4 - 2 ≤ ∑ i, a i := by
  have hh (i) : v ≤ 2 * a i + 4 * c i + (v * T / 2) * b i := by
    rcases le_total (T * b i) 2 with hi | hi
    · est [hi, h i, hc i, hb i, hv, hT]
    · est [hi, hv, ha i, hc i]
  have hx := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hh i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
    Finset.sum_add_distrib, ← Finset.mul_sum] at hx
  est [hx, hs, hs', hv, hT]

open InformationTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

lemma sum_setIntegral_le {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) (h0 : ∀ x, 0 ≤ f x)
    {s : I → Set X} (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j))) :
    ∑ i, ∫ x in s i, f x ∂μ ≤ ∫ x, f x ∂μ := by
  rw [← integral_iUnion_fintype hs hd (fun _ ↦ hf.integrableOn)]
  exact setIntegral_le_integral hf (ae_of_all _ h0)

private lemma kl_lower {x T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) :
    log T * x + 1 ≤ klFun x + T := by
  rw [klFun]
  rcases hx.eq_or_lt with h | h
  · est [h, hT]
  have hx' := Real.log_le_sub_one_of_pos (div_pos hT h)
  rw [Real.log_div hT.ne' h.ne'] at hx'
  est [hx', h]

private lemma kl_set_lower {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hac : μ ≪ ν) (hi : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν)
    {T : ℝ} (hT : 0 < T) (s : Set X) :
    log T * μ.real s ≤ (∫ x in s, klFun (μ.rnDeriv ν x).toReal ∂ν) + T * ν.real s := by
  rw [← Measure.setIntegral_toReal_rnDeriv hac, ← integral_const_mul]
  calc
    _ ≤ ∫ x in s, klFun (μ.rnDeriv ν x).toReal + T ∂ν :=
      integral_mono
        (Measure.integrable_toReal_rnDeriv.restrict.const_mul _)
        (hi.restrict.add (integrable_const _)) (fun _ ↦
          (le_add_of_nonneg_right zero_le_one).trans (kl_lower ENNReal.toReal_nonneg hT))
    _ = _ := by
      rw [integral_add hi.restrict (integrable_const _), setIntegral_const, smul_eq_mul,
        mul_comm _ T]

lemma diagonal_klDiv {μ : Measure (X × Y)} [IsFiniteMeasure μ]
    {A : I → Set X} {B : I → Set Y}
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (dA : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (dB : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hcard : (Fintype.card I : ℝ) = T ^ 2)
    (h : ∀ i, r ≤ μ.real (A i ×ˢ B i))
    (μ₁ : Measure X) (μ₂ : Measure Y) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    ENNReal.ofReal (T ^ 2 * (log T * r) / 4 - 2) ≤ klDiv μ (μ₁.prod μ₂) := by
  let ν := μ₁.prod μ₂
  rcases eq_or_ne (klDiv μ ν) ∞ with htop | htop
  · exact htop.ge.trans' le_top
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp htop
  have hi := (integrable_klFun_rnDeriv_iff hac).mpr hint
  have hp := zero_lt_one.trans_le hT
  have kn x : 0 ≤ klFun (μ.rnDeriv ν x).toReal := klFun_nonneg ENNReal.toReal_nonneg
  apply (ENNReal.ofReal_le_iff_le_toReal htop).mpr
  rw [toReal_klDiv_eq_integral_klFun hac]
  refine le_trans ?_ (sum_setIntegral_le hi kn (fun i ↦ (hA i).prod (hB i)) ?_)
  · have hv := mul_nonneg (log_nonneg hT) hr
    refine diagonalEstimate hp.le hv hcard _
      (fun i ↦ μ₁.real (A i)) (fun i ↦ μ₂.real (B i)) (fun _ ↦ integral_nonneg kn)
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg) ?_ ?_ ?_
    · rw [← measureReal_iUnion_fintype dA hA]
      exact measureReal_le_one.trans hT
    · rw [← measureReal_iUnion_fintype dB hB]
      exact measureReal_le_one
    · intro i
      have hi' := (mul_le_mul_of_nonneg_left (h i) (log_nonneg hT)).trans (kl_set_lower hac hi hp _)
      have he : ν.real (A i ×ˢ B i) = μ₁.real (A i) * μ₂.real (B i) := by
        simp only [ν, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
      rw [he] at hi'
      rw [mul_assoc (2 : ℝ), ← mul_add, mul_assoc T]
      exact hi'.trans (le_mul_of_one_le_left (hv.trans hi') one_le_two)
  · intro i j nij
    exact disjoint_left.mpr fun _ hx hy ↦ disjoint_left.mp (dA nij) hx.1 hy.1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : Ω → X} {y : Ω → Y}

/-- Mutual information of two observations, in nats. -/
def mutualInfo (μ : Measure Ω) (x : Ω → X) (y : Ω → Y) : ℝ≥0∞ :=
  klDiv (μ.map (fun ω ↦ (x ω, y ω))) ((μ.map x).prod (μ.map y))

lemma diagonal_mutual (hx : AEMeasurable x μ) (hy : AEMeasurable y μ)
    {A : I → Set X} {B : I → Set Y}
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (dA : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (dB : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hcard : (Fintype.card I : ℝ) = T ^ 2)
    (h : ∀ i, r ≤ μ.real {ω | x ω ∈ A i ∧ y ω ∈ B i}) :
    ENNReal.ofReal (T ^ 2 * (log T * r) / 4 - 2) ≤ mutualInfo μ x y := by
  refine diagonal_klDiv hA hB dA dB hT hr hcard (fun i ↦ ?_) _ _
  rw [measureReal_def, Measure.map_apply_of_aemeasurable (hx.prodMk hy) ((hA i).prod (hB i))]
  exact h i

/-- Shannon entropy in nats (for a countable distribution). -/
def shannon (p : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (-log (p.real {x})) ∂p

private lemma kl_upper {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (h : p * r ≤ 1) :
    klFun r + r ≤ 1 + r * (-log p) := by
  rw [klFun]
  rcases hr.eq_or_lt with he | hr
  · rw [← he]; ring_nf; exact le_rfl
  have := log_nonpos (mul_nonneg hp.le hr.le) h
  rw [log_mul hp.ne' hr.ne'] at this
  est [this, hr]

lemma mutual_le_shannon [Countable X] [Countable Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (hx : AEMeasurable x μ) (hy : AEMeasurable y μ) :
    mutualInfo μ x y ≤ shannon (μ.map x) := by
  let p := μ.map x
  let q := μ.map y
  let P := μ.map (fun ω ↦ (x ω, y ω))
  let Q := p.prod q
  have hxy := hx.prodMk hy
  have : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (p.prod q))
  have : Measure.HaveLebesgueDecomposition P Q := inferInstance
  have hP' (i j) : P {(i, j)} ≤ p {i} ∧ P {(i, j)} ≤ q {j} := by
    unfold P p q
    rw [Measure.map_apply_of_aemeasurable hxy .of_discrete,
      Measure.map_apply_of_aemeasurable hx .of_discrete,
      Measure.map_apply_of_aemeasurable hy .of_discrete]
    exact ⟨measure_mono fun _ he ↦ congrArg Prod.fst he, measure_mono fun _ he ↦ congrArg Prod.snd he⟩
  have hQ (i j) : Q {(i, j)} = p {i} * q {j} := by
    rw [← singleton_prod_singleton]; exact Measure.prod_prod _ _
  have ac : P ≪ Q := by
    intro s
    rw [measure_null_iff_singleton (to_countable s), measure_null_iff_singleton (to_countable s)]
    rintro h ⟨i, j⟩ hij
    rcases mul_eq_zero.mp ((hQ i j).symm.trans (h _ hij)) with hi | hj
    · exact nonpos_iff_eq_zero.mp ((hP' i j).1.trans hi.le)
    · exact nonpos_iff_eq_zero.mp ((hP' i j).2.trans hj.le)
  let L i := ENNReal.ofReal (-log (p.real {i}))
  apply (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
  calc
    1 + klDiv P Q = ∫⁻ z, P.rnDeriv Q z +
        ENNReal.ofReal (klFun (P.rnDeriv Q z).toReal) ∂Q := by
      rw [klDiv_eq_lintegral_klFun_of_ac ac,
        lintegral_add_left (measurable_of_countable _), Measure.lintegral_rnDeriv ac, measure_univ]
    _ ≤ ∫⁻ z, 1 + P.rnDeriv Q z * L z.1 ∂Q := by
      apply lintegral_mono_ae
      refine ae_iff_of_countable.mpr ?_
      rintro ⟨i, j⟩ hij
      have hf := ae_iff_of_countable.mp (P.rnDeriv_lt_top Q) _ hij
      rw [hQ, mul_ne_zero_iff] at hij
      have hi : 0 < p.real {i} := ENNReal.toReal_pos hij.1 (measure_ne_top _ _)
      have hj := ENNReal.toReal_pos hij.2 (measure_ne_top _ _)
      have h := (Measure.setLIntegral_rnDeriv ac _).le.trans (hP' i j).2
      rw [lintegral_singleton, hQ] at h
      have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h'
      have hh := kl_upper (r := (P.rnDeriv Q (i, j)).toReal)
        ENNReal.toReal_nonneg hi (by rw [measureReal_def]; est [h', hj])
      have he := ENNReal.ofReal_le_ofReal hh
      have h0 : 0 ≤ -log (p.real {i}) := neg_nonneg.mpr (log_nonpos hi.le measureReal_le_one)
      rw [ENNReal.ofReal_add (klFun_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg,
        ENNReal.ofReal_add zero_le_one (mul_nonneg ENNReal.toReal_nonneg h0),
        ENNReal.ofReal_one, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hf.ne, add_comm _ (P.rnDeriv Q (i, j))] at he
      exact he
    _ = 1 + ∫⁻ z, L z.1 ∂P := by
      have he := lintegral_withDensity_eq_lintegral_mul Q (P.measurable_rnDeriv Q)
        (measurable_of_countable (fun z ↦ L z.1))
      rw [Measure.withDensity_rnDeriv_eq _ _ ac] at he
      rw [he, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      rfl
    _ = 1 + ∫⁻ i, L i ∂p := by
      unfold P p
      rw [lintegral_map' (measurable_of_countable _).aemeasurable hxy,
        lintegral_map' (measurable_of_countable _).aemeasurable hx]

variable [MeasurableSingletonClass X] (p : Measure X) [IsProbabilityMeasure p]

private lemma shannon_finset (s : Finset X) {D : ℝ} (hD : 0 < D) (hc : (s.card : ℝ) ≤ D) :
    ∑ i ∈ s, -log (p.real {i}) * p.real {i} ≤ log D * p.real s + 1 := by
  calc
    _ ≤ ∑ i ∈ s, (log D * p.real {i} + D⁻¹) := by
      refine Finset.sum_le_sum (fun i _ ↦ ?_)
      have hx : 0 ≤ p.real {i} := measureReal_nonneg
      have hh := kl_lower hx (inv_pos.mpr hD)
      rw [log_inv, klFun] at hh
      est [hx, hh]
    _ ≤ _ := by
      have hd : (s : Set X).PairwiseDisjoint (fun i ↦ ({i} : Set X)) :=
        fun _ _ _ _ hij ↦ disjoint_singleton.2 hij
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← measureReal_biUnion_finset hd
        (fun _ _ ↦ measurableSet_singleton _), Finset.sum_const, nsmul_eq_mul,
        show (⋃ i ∈ s, ({i} : Set X)) = s from biUnion_of_singleton _]
      est [hD, hc]

lemma shannon_head_tail [Fintype X] (s : Finset X)
    {K D : ℝ} (hK : 1 ≤ K) (hD : 0 < D)
    (hs : (s.card : ℝ) ≤ K) (hX : (Fintype.card X : ℝ) ≤ D) :
    shannon p ≤ ENNReal.ofReal (2 + log K + log D * p.real (s : Set X)ᶜ) := by
  classical
  have hx i : 0 ≤ -log (p.real {i}) := neg_nonneg_of_nonpos
    (log_nonpos measureReal_nonneg measureReal_le_one)
  calc
    _ = ENNReal.ofReal (∑ i, -log (p.real {i}) * p.real {i}) := by
      rw [shannon, lintegral_fintype, ENNReal.ofReal_sum_of_nonneg
        (fun i _ ↦ mul_nonneg (hx i) measureReal_nonneg)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.ofReal_mul (hx i), ofReal_measureReal]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← s.sum_add_sum_compl]
      have hX' : ((sᶜ).card : ℝ) ≤ D :=
        (Nat.cast_le.mpr (Finset.card_le_univ _)).trans hX
      rw [← Finset.coe_compl]
      est [shannon_finset p s (zero_lt_one.trans_le hK) hs, shannon_finset p sᶜ hD hX',
        log_nonneg hK, (measureReal_le_one : p.real s ≤ 1)]

/-! ## The shared-information criterion -/

open Filter

abbrev Bits (n : ℕ) := Fin (2 ^ n)

/-- Optimal retained mutual information with `n` bits per observer, with no
computability constraint on either map. -/
def retained (μ : Measure Ω) (x y : Ω → ℕ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (g : ℕ → Bits n) (h : ℕ → Bits n), mutualInfo μ (g ∘ x) (h ∘ y)

structure Conclusion (μ : Measure Ω) (x y : Ω → ℕ) (S : ℕ → ℝ) : Prop where
  asymp : ∃ a > 0, ∃ b > 0, ∀ᶠ n in atTop,
    ENNReal.ofReal (a * (n * S n)) ≤ retained μ x y n ∧
    retained μ x y n ≤ ENNReal.ofReal (b * (n * S n))
  full : mutualInfo μ x y = ∞
  first : shannon (μ.map x) = ∞
  second : shannon (μ.map y) = ∞

private lemma retained_upper {x y : Ω → ℕ}
    (hx : AEMeasurable x μ) (hy : AEMeasurable y μ)
    {n : ℕ} {s : Finset ℕ} (hc : s.card ≤ n + 1) :
    retained μ x y n ≤ ENNReal.ofReal
      (2 + log (n + 1) + n * μ.real {ω | x ω ∉ s}) := by
  refine iSup_le fun g ↦ iSup_le fun h ↦ ?_
  have hg := (measurable_of_countable g).comp_aemeasurable hx
  refine (mutual_le_shannon hg ((measurable_of_countable h).comp_aemeasurable hy)).trans ?_
  have hc' : ((s.image g).card : ℝ) ≤ n + 1 := by exact_mod_cast Finset.card_image_le.trans hc
  refine (shannon_head_tail (D := 2 ^ n) _ _ (by est [Nat.cast_nonneg (α := ℝ) n])
    (by positivity) hc' (by simp [Bits])).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [log_pow, measureReal_def, Measure.map_apply_of_aemeasurable hg .of_discrete]
  refine add_le_add le_rfl (mul_le_mul ?_ (measureReal_mono ?_)
    measureReal_nonneg (Nat.cast_nonneg _))
  · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      est [log_le_sub_one_of_pos zero_lt_two])
  · exact fun _ h' h'' ↦ h' (Finset.mem_image_of_mem g h'')

private def rate (n : ℕ) (w : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (log 2 / 8 * (n * w) - 2)

private lemma mutual_lower [Countable X] [Countable Y] [MeasurableSingletonClass Y]
    (hx : AEMeasurable x μ) (hy : AEMeasurable y μ)
    {n : ℕ} (g : X → Bits n) (h : Y → Bits n)
    {w : ℝ} (hw : 0 ≤ w)
    (hd : ∀ i, w / 2 ^ n ≤ μ.real {ω | g (x ω) = i ∧ h (y ω) = i}) :
    rate n w ≤ mutualInfo μ x y := by
  have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have hs := sq_sqrt (zero_le_one.trans hp)
  have hm := diagonal_mutual (A := fun i ↦ {x | g x = i}) (B := fun i ↦ {y | h y = i})
    hx hy (fun _ ↦ .of_discrete) (fun _ ↦ .of_discrete)
    (fun _ _ ne ↦ disjoint_left.mpr fun _ hi hj ↦ ne (Eq.trans (Eq.symm hi) hj))
    (fun _ _ ne ↦ disjoint_left.mpr fun _ hi hj ↦ ne (Eq.trans (Eq.symm hi) hj))
    (one_le_sqrt.mpr hp) (by positivity) (by simp [Bits, hs]) hd
  rw [hs, log_sqrt (zero_le_one.trans hp), log_pow] at hm
  refine (ENNReal.ofReal_le_ofReal ?_).trans hm
  est [hp]

theorem conclusion {x y : Ω → ℕ} (hx : AEMeasurable x μ) (hy : AEMeasurable y μ)
    {S : ℕ → ℝ} (hS : ∀ n, 0 ≤ S n)
    (slow : ∀ᶠ n : ℕ in atTop, 2 + log (n + 1) ≤ n * S n)
    (head : ∃ C > 0, ∀ᶠ n in atTop, ∃ s : Finset ℕ, s.card ≤ n + 1 ∧
      μ.real {ω | x ω ∉ s} ≤ C * S n)
    (diagonal : ∃ c > 0, ∀ n, ∃ g h : ℕ → Bits n, ∀ i,
      (c * S n) / 2 ^ n ≤ μ.real {ω | g (x ω) = i ∧ h (y ω) = i}) :
    Conclusion μ x y S := by
  obtain ⟨C, hC, hhead⟩ := head
  obtain ⟨c, hc, hd⟩ := diagonal
  let a := log 2 / 16 * c
  have ha : 0 < a := mul_pos (div_pos (log_pos one_lt_two) (by norm_num)) hc
  have ht : Tendsto (fun n : ℕ ↦ a * (n * S n)) atTop atTop :=
    (tendsto_atTop_mono' _ slow (tendsto_atTop_add_const_left _ _
      (tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)))).const_mul_atTop ha
  let L (n : ℕ) := ENNReal.ofReal (a * (n * S n))
  have hl : Tendsto L atTop (nhds ∞) := ENNReal.tendsto_ofReal_atTop.comp ht
  have he : ∀ᶠ n in atTop,
      L n ≤ retained μ x y n ∧ L n ≤ mutualInfo μ x y ∧ L n ≤ mutualInfo μ y x := by
    filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hn
    have hl' : L n ≤ rate n (c * S n) := ENNReal.ofReal_le_ofReal (by unfold a at *; est [hn])
    obtain ⟨g, h, hgh⟩ := hd n
    have hw := mul_nonneg hc.le (hS n)
    refine ⟨?_, hl'.trans (mutual_lower hx hy g h hw hgh),
      hl'.trans (mutual_lower hy hx h g hw (fun i ↦
        (hgh i).trans (measureReal_mono (fun _ h' ↦ h'.symm))))⟩
    refine le_iSup₂_of_le g h ?_
    exact hl'.trans (mutual_lower ((measurable_of_countable g).comp_aemeasurable hx)
      ((measurable_of_countable h).comp_aemeasurable hy) id id hw hgh)
  have h₁ := le_of_tendsto hl (he.mono fun _ hn ↦ hn.2.1)
  have h₂ := le_of_tendsto hl (he.mono fun _ hn ↦ hn.2.2)
  refine ⟨⟨a, ha, 1 + C, by positivity, ?_⟩, top_unique h₁,
    top_unique (h₁.trans (mutual_le_shannon hx hy)),
    top_unique (h₂.trans (mutual_le_shannon hy hx))⟩
  filter_upwards [he, hhead, slow] with n hn hh hs
  obtain ⟨s, hc, hp⟩ := hh
  refine ⟨hn.1, (retained_upper hx hy hc).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  est [hp, hs, Nat.cast_nonneg (α := ℝ) n]

/-! ## Signal weights -/

/-- Split each weight uniformly into a block of labels. -/
def spread (w : ℕ → ℝ) (D : ℕ → ℕ) (n : ℕ) : ℝ :=
  if n.unpair.2 < D n.unpair.1 then w n.unpair.1 * (D n.unpair.1 : ℝ)⁻¹ else 0

variable {w : ℕ → ℝ} {D : ℕ → ℕ}

lemma spread_nonneg (hw : ∀ n, 0 ≤ w n) (n : ℕ) : 0 ≤ spread w D n := by
  unfold spread
  split
  · exact mul_nonneg (hw _) (by positivity)
  · exact le_rfl

lemma spread_pair {j k : ℕ} (hk : k < D j) :
    spread w D (Nat.pair j k) = w j / D j := by
  rw [spread, Nat.unpair_pair]
  exact (ite_eq_left hk).trans (div_eq_mul_inv _ _).symm

lemma spread_sum (hw : ∀ n, 0 ≤ w n) (hd : ∀ j, 0 < D j) {t : ℝ} (hs : HasSum w t) :
    HasSum (spread w D) t := by
  let f := spread w D ∘ Nat.pairEquiv
  have hr j : HasSum (fun k ↦ f (j, k)) (w j) := by
    have h : (∑ k ∈ Finset.range (D j), f (j, k)) = w j := by
      rw [Finset.sum_congr (f := fun k ↦ f (j, k)) (g := fun _ ↦ w j / D j) rfl
        (fun k hk ↦ spread_pair (Finset.mem_range.mp hk))]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (by exact_mod_cast (hd j).ne')
    rw [← h]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    change spread _ _ (Nat.pair j k) = 0
    rw [spread, Nat.unpair_pair]
    exact ite_eq_right (mt Finset.mem_range.mpr hk)
  have hh : HasSum (fun j ↦ ∑' k, f (j, k)) t := by simp only [(hr _).tsum_eq]; exact hs
  have hs : Summable f :=
    (summable_prod_of_nonneg (fun _ ↦ spread_nonneg hw _)).mpr
      ⟨fun _ ↦ (hr _).summable, hh.summable⟩
  rw [← hh.tsum_eq, ← hs.tsum_prod]
  exact Nat.pairEquiv.hasSum_iff.mp hs.hasSum

end OAI.MathematicalPhysics.NewtonianGravity.Four.Information
