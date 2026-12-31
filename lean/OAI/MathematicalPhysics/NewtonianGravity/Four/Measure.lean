module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Four.Metric

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

public section

open MeasureTheory TopologicalSpace

/-! ## Elementary summation -/

section
open scoped ENNReal

private theorem hasSum_toReal {ι : Type*} (f : ι → ℝ≥0∞) (h : ∑' i, f i ≠ ∞) :
    HasSum (fun i => (f i).toReal) (∑' i, f i).toReal := by
  rw [ENNReal.tsum_toReal_eq (fun i =>
    ((ENNReal.le_tsum i).trans_lt (lt_top_iff_ne_top.mpr h)).ne)]
  exact ENNReal.hasSum_toReal h

theorem hasSum_measureReal {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} {s : ι → Set α} (hd : Pairwise (Function.onFun Disjoint s))
    (hm : ∀ i, MeasurableSet (s i)) (hfin : μ (⋃ i, s i) ≠ ∞) :
    HasSum (fun i => μ.real (s i)) (μ.real (⋃ i, s i)) := by
  rw [measureReal_def, measure_iUnion hd hm]
  exact hasSum_toReal _ (by rwa [← measure_iUnion hd hm])

end

/-! ## Basis criterion and basic operations -/

section

variable {o : Oracle} {α γ : Type} [Rep α] [MeasurableSpace α] [Rep γ] {μ : Measure α}

/-- Characterization by action on open sets (in the sense that we ask for behavior on a set
given by a semidecision name). -/
theorem comp_measure_iff : Comp o μ ↔ Comp o (fun s : Set α => lower (μ s)) :=
  Iff.rfl

open Classical in
omit [Rep α] in
private theorem measure_eq_iSup_lists {ι : Type} [Countable ι] (b : α → ι → Prop) (q : ι → Prop) :
    μ {x | ∃ i, q i ∧ b x i} =
      ⨆ l : List ι, if ∀ i ∈ l, q i then μ {x | ∃ i ∈ l, b x i} else 0 := by
  let L := {l : List ι // ∀ i ∈ l, q i}
  let U (l : L) := {x | ∃ i ∈ l.val, b x i}
  have he : {x | ∃ i, q i ∧ b x i} = ⋃ l, U l := by
    refine Set.ext fun x => ?_
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi, hx⟩
      exact ⟨⟨[i], by simpa⟩, i, List.mem_cons_self, hx⟩
    · rintro ⟨l, i, hi, hx⟩
      exact ⟨i, l.property i hi, hx⟩
  have hd : Directed (· ⊆ ·) U := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨⟨a ++ b, List.forall_mem_append.mpr ⟨ha, hb⟩⟩, ?_, ?_⟩
    · exact fun _ ⟨i, hi, hx⟩ => ⟨i, List.mem_append.mpr (.inl hi), hx⟩
    · exact fun _ ⟨i, hi, hx⟩ => ⟨i, List.mem_append.mpr (.inr hi), hx⟩
  rw [he, hd.measure_iUnion, iSup_subtype]
  refine iSup_congr fun l => ?_
  by_cases h : ∀ i ∈ l, q i
  · exact (iSup_pos h).trans (ite_eq_left h).symm
  · exact (iSup_neg h).trans (ite_eq_right h).symm

/-- A strict lower bound on the measure of an open set is realized
already on a computably open subset. -/
theorem exists_comp_subset [Based α] [TopologicalSpace α] [TopRep α]
    {U : Set α} (ho : IsOpen U) {r : ENNReal} (h : r < μ U) :
    ∃ R ⊆ U, Comp 0 R ∧ r < μ R := by
  classical
  obtain ⟨_, c⟩ := (TopRep.open_iff _).mp ho
  obtain ⟨p, -, e⟩ := c.decomp_obs
  have eq : U = {x | ∃ l, p l ∧ ∀ i ∈ l, obs x i} := Set.ext e
  rw [eq, measure_eq_iSup_lists] at h
  obtain ⟨l, h⟩ := lt_iSup_iff.mp h
  split at h
  · next hp =>
      exact ⟨_, fun x hx => (e x).mpr (by
        obtain ⟨a, ha, hx⟩ := hx
        exact ⟨a, hp a ha, hx⟩), by effective, h⟩
  · exact (zero_le.not_gt h).elim

/-- Characterization by a basis: enough to have uniform lower semicomputability for measures
of finite unions of basic sets (a basic set is a finite intersection of observations). -/
theorem comp_measure_iff_basis {ι : Type} [Rep ι] [Disc ι] {b : α → ι → Prop} (hb : Presents b) :
    Comp o μ ↔ Comp o (fun L : List (List ι) => lower (μ {x | ∃ l ∈ L, ∀ i ∈ l, b x i})) := by
  classical
  rw [comp_measure_iff]
  constructor
  · intro h
    have hb' := hb.comp
    exact h.comp (by effective)
  · intro h
    have : Countable ι := Disc.encode_injective.countable
    apply Comp.of_decomp hb
    refine Comp.congr ?_ fun q => congrArg lower
      (measure_eq_iSup_lists (fun x (l : List ι) => ∀ i ∈ l, b x i) q).symm
    apply EffENNReal.lower_iSup
    apply Comp.curry
    exact EffENNReal.lower_ite (by effective) (h.comp Comp.prod_snd)

namespace Comp

/-- Effective open ⇒ measure lower semicomputable, in families. -/
@[effective]
theorem lower_measure {m : γ → Measure α} {s : γ → Set α} (hm : Comp o m) (hs : Comp o s) :
    Comp o (fun x => lower (m x (s x))) := by
  change Comp o (fun x (t : Set α) => lower (m x t)) at hm
  exact hm.apply hs

@[effective]
theorem lower_measureReal [IsFiniteMeasure μ] {s : γ → Set α} (hμ : Comp o μ) (hs : Comp o s) :
    Comp o (fun x => lower (μ.real (s x))) :=
  EffENNReal.lower_toReal (hμ.const.lower_measure hs) (fun _ => measure_ne_top _ _)

/-- To compute a family of measures, test on effectively open sets, allowing a (based)
parameter space indexing the sets and members of the family. -/
theorem measure_of_based {m : γ → Measure α}
    (h : ∀ {δ : Type} [Rep δ] [Based δ] (g : δ → γ) (t : δ → Set α),
      Comp o g → Comp o t → Comp o (fun x => lower (m (g x) (t x)))) :
    Comp o m := by
  change Comp o (fun x s => lower (m x s))
  exact curry (of_based fun _ hg => h _ _ hg.fst hg.snd)

variable [TopologicalSpace α] [TopRep α] [OpensMeasurableSpace α]

theorem measurableSet_slice [Based γ] {s : γ → Set α} (hs : Comp o s) (x : γ) :
    MeasurableSet (s x) := by
  obtain ⟨_, hx⟩ := exists_oracle x
  exact ((hs.mono .ojoin_left).app (hx.mono .ojoin_right)).isOpen.measurableSet

/-- Effectively closed ⇒ probability upper semicomputable. -/
theorem upper_measureReal [IsProbabilityMeasure μ] {s : γ → Set α} (hμ : Comp o μ)
    (hs : Comp o (fun x => (s x)ᶜ)) :
    Comp o (fun x => upper (μ.real (s x))) := by
  apply of_based
  intro δ _ _ g hg
  have hl := hμ.lower_measureReal (hs.comp hg)
  refine (EffReal.upper_sub (f := fun _ => 1) (by effective) hl).congr fun x => ?_
  rw [← probReal_compl_eq_one_sub ((hs.comp hg).measurableSet_slice x), compl_compl]

/-- Restriction to an effectively open set. -/
@[effective]
theorem measure_restrict {m : γ → Measure α} {s : γ → Set α} (hm : Comp o m) (hs : Comp o s) :
    Comp o (fun x => (m x).restrict (s x)) := by
  refine measure_of_based fun g t hg ht => ?_
  refine Comp.congr ?_ fun x => congrArg lower
    (Measure.restrict_apply (ht.measurableSet_slice x)).symm
  exact (hm.comp hg).lower_measure (by
    change Comp o (fun x => {y | y ∈ t x ∧ y ∈ s (g x)})
    effective)

variable [Based α] {β : Type} [Rep β] [MeasurableSpace β]
  [TopologicalSpace β] [TopRep β] [BorelSpace β] {f : α → β}

theorem aemeasurable_of_compOn {s : Set α} (hf : CompOn o f s) (hs : ∀ᵐ x ∂μ, x ∈ s) :
    AEMeasurable f μ := by
  obtain ⟨t, hsub, ht, hnull⟩ := exists_measurable_superset_of_null (s := sᶜ) (ae_iff.mp hs)
  have hmem : ∀ᵐ x ∂μ, x ∈ tᶜ := ae_iff.mpr (by
    change μ tᶜᶜ = 0
    rw [compl_compl, hnull])
  rw [← Measure.restrict_eq_self_of_ae_mem hmem]
  exact aemeasurable_restrict_of_measurable_subtype ht.compl
    (hf.mono (Set.compl_subset_comm.mp hsub)).continuous.measurable

/-- Applying a function computable on a conull set. -/
theorem measure_map_of_ae (hμ : Comp o μ) {s : Set α} (hf : CompOn o f s)
    (hs : ∀ᵐ x ∂μ, x ∈ s) : Comp o (μ.map f) := by
  apply comp_measure_iff.mpr
  apply of_based
  intro δ _ _ t ht
  -- As sets on s, inverse images are effectively open; extend them uniformly.
  have hp : Comp o (fun z : δ × s => f z.2 ∈ t z.1) := by effective
  obtain ⟨p, hp, h⟩ := hp.extension (Presents.id.prodMap Presents.subtype)
  have ht' : Comp o (fun x : δ => {y | p (x, y)}) := by effective
  refine (hμ.const.lower_measure ht').congr fun x => congrArg lower ?_
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_of_compOn hf hs)
    (ht.measurableSet_slice x)]
  exact measure_congr (hs.mono fun y hy => propext (h (x, ⟨y, hy⟩)).symm)

@[effective]
theorem measure_map (hμ : Comp o μ) (hf : Comp o f) : Comp o (μ.map f) :=
  hμ.measure_map_of_ae (hf.compOn (s := Set.univ)) (Filter.Eventually.of_forall fun _ => trivial)

end Comp

end

/-! ## Integration -/

open scoped ENNReal

section

open Filter Topology

private theorem sandwich (x d : ℝ≥0∞) (hd : d ≠ 0) (a : ℕ → ℝ≥0∞)
    (h : ∀ k, a k = if (k + 1) • d < x then d else 0) :
    x - d ≤ ∑' k, a k ∧ (∑' k, a k) ≤ x := by
  constructor
  · rw [tsub_le_iff_right]
    by_contra! hx
    -- Then all thresholds fire.
    have ha (k : ℕ) : a k = d := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        have hk : k • d ≤ ∑' i, a i := by
          apply le_trans _ (ENNReal.sum_le_tsum (Finset.range k))
          rw [Finset.sum_congr rfl (fun i hi => ih i (Finset.mem_range.mp hi)),
            Finset.sum_const, Finset.card_range]
        exact (h k).trans (ite_eq_left (by
          rw [succ_nsmul]
          exact lt_of_le_of_lt (add_le_add_left hk d) hx))
    rw [tsum_congr ha, ENNReal.tsum_const_eq_top_of_ne_zero hd, top_add] at hx
    exact not_top_lt hx
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun k => ?_
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hx : (k + 1) • d < x
      · refine le_trans ?_ hx.le
        simpa only [Finset.card_range] using
          Finset.sum_le_card_nsmul (Finset.range (k + 1)) a d (fun i _ => by
            rw [h i]
            split
            · exact le_rfl
            · exact zero_le)
      · rw [Finset.sum_range_succ, h k, ite_eq_right hx, add_zero]
        exact ih

/-- Lower approximation of the integral by threshold sums, allowing infinity
and arbitrary measures. The n=0 term contributes nothing (all thresholds are infinite). -/
private theorem lintegral_thresholds {α : Type} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) (h : ∀ n k : ℕ, MeasurableSet {x | (k + 1) • (n : ℝ≥0∞)⁻¹ < f x}) :
    ∫⁻ x, f x ∂μ =
      ⨆ n : ℕ, ∑' k : ℕ, (n : ℝ≥0∞)⁻¹ * μ {x | (k + 1) • (n : ℝ≥0∞)⁻¹ < f x} := by
  let d (n : ℕ) := (n : ℝ≥0∞)⁻¹
  let a (n k : ℕ) := Set.indicator {x | (k + 1) • d n < f x} (fun _ => d n)
  let g n x := ∑' k, a n k x
  have hg (n x) : f x - d n ≤ g n x ∧ g n x ≤ f x := by
    apply sandwich
    · simp [d]
    · intro k
      by_cases hx : (k + 1) • d n < f x <;> simp only
        [a, Set.indicator, Set.mem_ofPred_eq, hx, ↓reduceIte]
  have hm (n k) : Measurable (a n k) := measurable_const.indicator (h n k)
  refine Eq.trans (b := ⨆ n, ∫⁻ x, g n x ∂μ) ?_ ?_
  · apply le_antisymm
    · have hf (x) : f x ≤ liminf (fun n => g n x) atTop := by
        have ht : Tendsto (fun n => f x - d n) atTop (𝓝 (f x - 0)) :=
          ENNReal.Tendsto.sub tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
            (.inr ENNReal.zero_ne_top)
        rw [tsub_zero] at ht
        exact ht.liminf_eq.ge.trans (liminf_le_liminf (.of_forall fun n => (hg n x).1))
      refine (lintegral_mono hf).trans ?_
      refine (lintegral_liminf_le fun n => Measurable.tsum (hm n)).trans ?_
      exact liminf_le_of_frequently_le (Eventually.of_forall (le_iSup _)).frequently
    · exact iSup_le fun n => lintegral_mono (fun x => (hg n x).2)
  · exact iSup_congr fun n =>
      (lintegral_tsum (fun k => (hm n k).aemeasurable)).trans
        (tsum_congr fun k => lintegral_indicator_const (h n k) _)

end

namespace Comp

variable {o : Oracle} {γ : Type} [Rep γ]
  {α : Type} [Rep α] [TopologicalSpace α] [MeasurableSpace α] [TopRep α]
  [OpensMeasurableSpace α]
  {m : γ → Measure α} {f : γ → α → ℝ≥0∞}

/-- Lower semicomputability of integrals, uniformly in a parameter. -/
@[effective]
theorem lower_lintegral (hm : Comp o m) (hf : Comp o (fun x y => lower (f x y))) :
    Comp o (fun x => lower (∫⁻ y, f x y ∂(m x))) := by
  apply of_based
  intro δ _ _ g hg
  -- The strict superlevel sets are uniformly effectively open.
  let t (x : δ) (n k : ℕ) := {y | (k + 1) • (n : ℝ≥0∞)⁻¹ < f (g x) y}
  have ht : Comp o t := by
    have smul : Comp o (fun k : ℕ => fun x : ℝ≥0∞ => k • x) := by
      have h : Comp o (fun k => fun x : ℝ≥0∞ => (x + ·)^[k] 0) := by effective
      simpa only [add_left_iterate_apply, add_zero] using h
    unfold t
    effective
  have hmset x n k : MeasurableSet (t x n k) := by
    have h : Comp o (fun x => t x n k) := by effective
    exact h.measurableSet_slice x
  refine Comp.congr ?_ fun x =>
    congrArg lower (lintegral_thresholds _ _ (hmset x)).symm
  change Comp o (fun x => lower (⨆ n : ℕ, ∑' k, (n : ℝ≥0∞)⁻¹ * m (g x) (t x n k)))
  apply EffENNReal.lower_iSup
  apply curry
  apply EffENNReal.lower_tsum
  apply curry
  exact EffENNReal.lower_mul (by effective) (by effective)

@[effective]
theorem measure_withDensity (hm : Comp o m) (hf : Comp o (fun x y => lower (f x y))) :
    Comp o (fun x => (m x).withDensity (f x)) := by
  refine measure_of_based fun g t hg ht => ?_
  refine Comp.congr ?_ fun x =>
    congrArg lower (withDensity_apply _ (ht.measurableSet_slice x)).symm
  effective

/-- Product of two computable measures. -/
@[effective]
theorem measure_prod [Based α] [SecondCountableTopology α]
    {β : Type} [Rep β] [TopologicalSpace β] [MeasurableSpace β] [TopRep β] [Based β]
    [OpensMeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] (hμ : Comp o μ) (hν : Comp o ν) :
    Comp o (μ.prod ν) := by
  apply comp_measure_iff.mpr
  apply of_based
  intro δ _ _ t ht
  refine Comp.congr ?_ fun x => congrArg lower (Measure.prod_apply (ht.measurableSet_slice x)).symm
  change Comp o (fun x => lower (∫⁻ a, ν {b | (a, b) ∈ t x} ∂μ))
  effective

end Comp

/-! ## Finite products and Lebesgue measure -/

namespace Comp

variable {o : Oracle} {n : ℕ}

theorem measure_dirac
    {α : Type} [Rep α] [TopologicalSpace α] [TopRep α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {a : α}
    (ha : Comp o a) : Comp o (Measure.dirac a) := by
  apply comp_measure_iff.mpr
  apply of_based
  intro δ _ _ t ht
  refine Comp.congr ?_ fun x =>
    congrArg lower (Measure.dirac_apply' _ (ht.measurableSet_slice x)).symm
  exact EffENNReal.lower_indicator (by effective)
    (by change Comp o (fun _ => lower (1 : ENNReal)); effective)

theorem measure_pi_fin
    {α : Type} [Rep α] [Based α] [TopologicalSpace α] [TopRep α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] {μ : Fin n → Measure α} [∀ i, SigmaFinite (μ i)]
    (h : ∀ i, Comp o (μ i)) : Comp o (Measure.pi μ) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty]
    exact measure_dirac (pi_iff.mpr isEmptyElim)
  | succ n ih =>
    let i : Fin (n + 1) := 0
    rw [← ((measurePreserving_piFinSuccAbove μ i).symm _).map_eq]
    apply measure_map
    · exact (h i).measure_prod (ih (fun j => h _))
    · change Comp o (fun x : α × (Fin n → α) =>
        Fin.insertNth (α := fun _ => α) i x.1 x.2)
      apply pi_iff₂.mpr
      rw [i.forall_iff_succAbove]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact ⟨prod_fst, fun _ => by effective⟩

open Set

private def goodCells (s : Set ℝ) (d : ℝ) : Set ℤ :=
  {k | ∀ y ∈ Icc (k * d) (k * d + d), y ∈ s}

/-- Grid intervals whose closures are contained in the set. -/
private theorem grid (s : Set ℝ) {d : ℝ} (hd : 0 < d) :
    let v := ∑' k, (goodCells s d).indicator (fun _ => ENNReal.ofReal d) k
    volume {x | Metric.closedBall x d ⊆ s} ≤ v ∧ v ≤ volume s := by
  let c (k : ℤ) := Ico (k * d) (k * d + d)
  have hc (k : ℤ) (x : ℝ) : x ∈ c k ↔ ⌊x / d⌋ = k := by
    rw [Int.floor_eq_iff, le_div_iff₀ hd, div_lt_iff₀ hd, add_mul, one_mul]
    rfl
  have pair : (goodCells s d).PairwiseDisjoint c :=
    fun i _ j _ h => disjoint_left.mpr fun x hi hj =>
      h (((hc i x).mp hi).symm.trans ((hc j x).mp hj))
  have e : volume (⋃ k ∈ goodCells s d, c k) =
      ∑' k, (goodCells s d).indicator (fun _ => ENNReal.ofReal d) k := by
    rw [measure_biUnion (to_countable _) pair (fun _ _ => measurableSet_Ico), ← tsum_subtype]
    exact tsum_congr fun k => Real.volume_Ico.trans (congrArg _ (add_sub_cancel_left _ _))
  rw [← e]
  constructor
  · refine measure_mono fun x hx => ?_
    have hx' := (hc _ x).mpr rfl
    refine mem_biUnion ?_ hx'
    refine fun y hy => hx ?_
    exact (Real.dist_le_of_mem_Icc hy (Ico_subset_Icc_self hx')).trans
      (add_sub_cancel_left _ _).le
  · exact measure_mono (iUnion₂_subset fun k hk x hx => hk x (Ico_subset_Icc_self hx))

private noncomputable def mesh (n : ℕ) : ℝ := 1 / (n + 1)

private theorem volume_eq {s : Set ℝ} (hs : IsOpen s) :
    volume s =
      ⨆ n, ∑' k, (goodCells s (mesh n)).indicator (fun _ => ENNReal.ofReal (mesh n)) k := by
  let u n := {x | Metric.closedBall x (mesh n) ⊆ s}
  have pos (n) : 0 < mesh n := Nat.one_div_pos_of_nat
  apply le_antisymm
  · have sub {m n} (h : mesh n ≤ mesh m) : u m ⊆ u n :=
      fun _ hx => (Metric.closedBall_subset_closedBall h).trans hx
    have dir : Directed (· ⊆ ·) u := by
      intro m n
      rcases le_total (mesh m) (mesh n) with h | h
      · exact ⟨m, subset_rfl, sub h⟩
      · exact ⟨n, sub h, subset_rfl⟩
    have hsub : s ⊆ ⋃ n, u n := by
      intro x hx
      obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp hs x hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact mem_iUnion.mpr ⟨n, (Metric.closedBall_subset_ball hn).trans h⟩
    refine (measure_mono hsub).trans ?_
    rw [dir.measure_iUnion]
    exact iSup_mono fun n => (grid s (pos n)).1
  · exact iSup_le fun n => (grid s (pos n)).2

@[effective]
theorem volume_real : Comp o (volume : Measure ℝ) := by
  apply comp_measure_iff.mpr
  apply of_based
  intro δ _ _ s hs
  have hm : Comp o mesh := by
    unfold mesh
    effective
    intro n
    exact (Nat.cast_add_one_pos n).ne'
  have hopen (x) : IsOpen (s x) := by
    obtain ⟨_, hx⟩ := exists_oracle x
    exact ((hs.mono .ojoin_left).app (hx.mono .ojoin_right)).isOpen
  simp only [volume_eq (hopen _)]
  apply EffENNReal.lower_iSup
  apply curry
  apply EffENNReal.lower_tsum
  apply curry
  apply EffENNReal.lower_indicator
  · change Comp o (fun z : (δ × ℕ) × ℤ =>
      ∀ y ∈ Icc (z.2 * mesh z.1.2) (z.2 * mesh z.1.2 + mesh z.1.2), y ∈ s z.1.1)
    effective
  · effective

@[effective]
theorem volume_fin_real : Comp o (volume : Measure (Fin n → ℝ)) :=
  measure_pi_fin (μ := fun _ : Fin n => (volume : Measure ℝ)) (fun _ => volume_real)

end Comp

end
end OAI.MathematicalPhysics.NewtonianGravity.Four
