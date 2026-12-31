module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Machines
import Mathlib.Data.Fin.Tuple.Sort

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {o p : Oracle}

namespace MLRandom

/-! ## Integral tests and effective Borel–Cantelli -/

variable {α : Type} [Rep α] [MeasurableSpace α] {μ : Measure α} {x : α}

theorem mono (hx : MLRandom o μ x) (h : Comp o p) : MLRandom p μ x :=
  fun G hG ↦ hx G (hG.mono h)

variable [TopologicalSpace α] [TopRep α] {f : α → ℝ≥0∞}

variable [OpensMeasurableSpace α]

theorem restrict (hx : MLRandom o μ x) {s : Set α} (hs : Comp o s) (h : x ∈ s) :
    MLRandom o (μ.restrict s) x := by
  intro G c b
  have ct : Comp o (fun n => G n ∩ s) := by
    change Comp o (fun n y => y ∈ G n ∧ y ∈ s)
    effective
  obtain ⟨n, hn⟩ := hx _ ct (fun n => by
    rw [← Measure.restrict_apply' hs.isOpen.measurableSet]
    exact b n)
  exact ⟨n, fun g => hn ⟨g, h⟩⟩

/-- Integral test: convergence at random points by testing strict superlevels. -/
theorem finite (hx : MLRandom o μ x) (hf : Comp o (fun a ↦ lower (f a)))
    (hi : ∫⁻ a, f a ∂μ ≠ ∞) : f x ≠ ∞ := by
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hi
  have hle : ∫⁻ a, f a ∂μ ≤ 2 ^ k := by
    apply hk.le.trans
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have h0 (n : ℕ) : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have ht (n : ℕ) : (2 : ℝ≥0∞) ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  let G (n : ℕ) := {a | 2 ^ (k + n) < f a}
  have hg (n) : μ (G n) ≤ 2⁻¹ ^ n := by
    apply le_trans (measure_mono (show G n ⊆ {a | 2 ^ (k + n) ≤ f a} from
      fun a ha ↦ le_of_lt (a := 2 ^ (k + n)) (b := f a) ha))
    apply (ENNReal.mul_le_mul_iff_right (h0 (k + n)) (ht _)).mp
    apply le_trans (mul_meas_ge_le_lintegral hf.lowerSemicontinuous.measurable _)
    rwa [pow_add, mul_assoc, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel (h0 _) (ht _), mul_one]
  obtain ⟨n, hn⟩ := hx G (by unfold G; effective) hg
  exact ((le_of_not_gt hn).trans_lt (lt_top_iff_ne_top.mpr (ht (k + n)))).ne

/-- Convert a sequence of bad sets into a single integral test: count the failures. -/
theorem bad_sets_test {G : ℕ → Set α} (h : Comp o G) (hs : ∑' n, μ (G n) ≠ ∞) :
    ∃ f : α → ℝ≥0∞, Comp o (fun a ↦ lower (f a)) ∧ ∫⁻ a, f a ∂μ ≠ ∞ ∧
      ∀ a, f a ≠ ∞ → ∀ᶠ n in atTop, a ∉ G n := by
  let g n := (G n).indicator (fun _ ↦ (1 : ℝ≥0∞))
  refine ⟨fun a ↦ ∑' n, g n a, ?_, ?_, fun a ha ↦ ?_⟩
  · unfold g; effective
  · have hm n := (h.app (Disc.comp n)).isOpen.measurableSet
    rw [lintegral_tsum (fun n ↦ (measurable_const.indicator (hm n)).aemeasurable)]
    simpa only [g, lintegral_indicator_const (hm _), one_mul] using hs
  · have ht : Tendsto (fun n ↦ g n a) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top ha
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
    exact fun h ↦ hn.ne (indicator_of_mem h _)

/-- Effective Borel–Cantelli. No effectiveness required in the bound on the sum. -/
theorem eventually_notMem (hx : MLRandom o μ x) {G : ℕ → Set α}
    (h : Comp o G) (hs : ∑' n, μ (G n) ≠ ∞) :
    ∀ᶠ n in atTop, x ∉ G n := by
  obtain ⟨_, hf, hi, havoid⟩ := bad_sets_test h hs
  exact havoid x (hx.finite hf hi)

theorem of_finite (h : ∀ f : α → ℝ≥0∞, Comp o (fun a ↦ lower (f a)) →
    ∫⁻ a, f a ∂μ ≠ ∞ → f x ≠ ∞) :
    MLRandom o μ x := by
  intro G hg hp
  have hs : ∑' n, μ (G n) < ∞ := by
    apply (ENNReal.tsum_le_tsum hp).trans_lt
    rw [ENNReal.tsum_geometric_two]
    exact lt_top_iff_ne_top.mpr ENNReal.ofNat_ne_top
  obtain ⟨f, hf, hi, havoid⟩ := bad_sets_test hg hs.ne
  exact (havoid x (h f hf hi)).exists

theorem tsum_ne_top {g : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ n : ℕ, g n ≤ c * 2⁻¹ ^ n) : ∑' n, g n ≠ ∞ :=
  ((ENNReal.tsum_le_tsum h).trans_lt (by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hc ENNReal.ofNat_ne_top))).ne

theorem affine {x : ℝ} (hx : MLRandom o volume x) {a b : ℝ}
    (ha : Comp o a) (hb : Comp o b) (hne : a ≠ 0) :
    MLRandom o volume (a * x + b) := by
  intro G hg hp
  have h : Comp o (fun n ↦ {z | a * z + b ∈ G n}) := by effective
  refine (hx.eventually_notMem h (tsum_ne_top (c := ENNReal.ofReal |a⁻¹|)
    ENNReal.ofReal_ne_top ?_)).exists
  intro n
  change volume ((a * ·) ⁻¹' ((· + b) ⁻¹' G n)) ≤ _
  rw [Real.volume_preimage_mul_left hne, measure_preimage_add_right]
  exact mul_le_mul_right (hp n) _

theorem not_comp {x : ℝ} (hx : MLRandom o volume x) : ¬ Comp o x := by
  intro hc
  let G (n : ℕ) := Ioo (x - 2⁻¹ ^ n) (x + 2⁻¹ ^ n)
  have h : Comp o G := by
    unfold G Ioo
    effective
    intro; exact two_ne_zero
  have hs : ∑' n, volume (G n) ≠ ∞ := tsum_ne_top (c := 2) ENNReal.ofNat_ne_top (by
    intro n
    rw [Real.volume_Ioo, add_sub_sub_cancel, ← two_mul, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat])
  obtain ⟨n, hn⟩ := (hx.eventually_notMem h hs).exists
  exact hn ⟨sub_lt_self _ (Codes.dyadic_pos n), lt_add_of_pos_right _ (Codes.dyadic_pos n)⟩

/-! ## Pairing -/

variable {β : Type} [Rep β] [TopologicalSpace β] [TopRep β]
  [MeasurableSpace β] [OpensMeasurableSpace β] {ν : Measure β}

omit [TopologicalSpace α] [TopRep α] [OpensMeasurableSpace α] in
theorem map (hx : MLRandom o μ x) {t : α → β} (ht : Comp o t)
    (hm : MeasurePreserving t μ ν) :
    MLRandom o ν (t x) := by
  intro G hg hp
  apply hx (fun n ↦ {a | t a ∈ G n}) (by effective)
  intro n
  exact (hm.measure_preimage
    (hg.app (Disc.comp n)).isOpen.measurableSet.nullMeasurableSet).trans_le (hp n)

variable [TopRep (α × β)] [OpensMeasurableSpace (α × β)] [SFinite ν]

/-- A product test projects (by integrating in the second variable) to a test on the first
space, hence the section at `x` has finite integral. -/
theorem finite_section (hx : MLRandom o μ x) (hν : Comp o ν)
    {f : α × β → ℝ≥0∞} (hf : Comp o (fun z ↦ lower (f z)))
    (hi : ∫⁻ z, f z ∂(μ.prod ν) ≠ ∞) :
    ∫⁻ b, f (x, b) ∂ν ≠ ∞ := by
  rw [lintegral_prod f hf.lowerSemicontinuous.measurable.aemeasurable] at hi
  exact hx.finite (f := fun a ↦ ∫⁻ b, f (a, b) ∂ν) (by effective) hi

/-- Pair randomness via sections (the needed van Lambalgen direction). -/
theorem prod (hx : MLRandom o μ x) (hν : Comp o ν) (ho : Comp p o)
    (hc : Comp p x) {y : β} (hy : MLRandom p ν y) :
    MLRandom o (μ.prod ν) (x, y) := by
  apply of_finite
  intro f hf hi
  have := hf.mono ho
  exact hy.finite (f := fun b ↦ f (x, b)) (by effective) (hx.finite_section hν hf hi)

/-- Borel–Cantelli in the section at `x`. -/
theorem ae_eventually_notMem (hx : MLRandom o μ x) (hν : Comp o ν)
    {G : ℕ → Set (α × β)} (h : Comp o G) (hs : ∑' n, μ.prod ν (G n) ≠ ∞) :
    ∀ᵐ b ∂ν, ∀ᶠ n in atTop, (x, b) ∉ G n := by
  obtain ⟨f, hf, hi, havoid⟩ := bad_sets_test h hs
  have hm : Measurable (fun b ↦ f (x, b)) :=
    hf.lowerSemicontinuous.measurable.comp (measurable_const.prodMk measurable_id')
  exact (ae_lt_top hm (hx.finite_section hν hf hi)).mono (fun _ hb ↦ havoid _ hb.ne)

end MLRandom

/-- Randomness is Borel jointly with the oracle. -/
theorem measurableSet_mlRandom :
    MeasurableSet {p : Oracle × ℝ | MLRandom p.1 volume p.2} := by
  obtain ⟨u, hu, he⟩ := Comp.universal (ℕ × ℝ)
  let g o i n := {x | u o i (n, x)}
  have hg : Comp 0 g := by unfold g; effective
  have iff (o : Oracle) (x : ℝ) :
      MLRandom o volume x ↔ ∀ i, (∀ n, volume (g o i n) ≤ 2⁻¹ ^ n) → ∃ n, x ∉ g o i n := by
    constructor
    · exact fun hx i ↦ hx (g o i) (by effective)
    intro h G hG
    obtain ⟨i, hi⟩ := he o (fun z ↦ z.2 ∈ G z.1) (by effective)
    have eq : g o i = G := by unfold g; rw [hi]; rfl
    rw [← eq]; exact h i
  simp only [iff]
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ .imp ?_ ?_
  · rw [ofPred_forall]
    refine MeasurableSet.iInter fun n ↦ measurableSet_le ?_ measurable_const
    apply LowerSemicontinuous.measurable
    exact Comp.lowerSemicontinuous (o := 0) (by effective)
  · rw [ofPred_exists]
    refine MeasurableSet.iUnion fun n ↦ ?_
    have : Comp 0 (fun z : Oracle × ℝ ↦ z.2 ∈ g z.1 i n) := by effective
    exact this.isOpen_pred.measurableSet.compl

/-! ## Omega is random -/

open Codes

theorem IsOmega.random {x : ℝ} (hx : IsOmega o x) : MLRandom o volume x := by
  obtain ⟨U, hu, rfl⟩ := hx
  have law : IsUniversalLaw o U.mass := ⟨U, hu, rfl⟩
  obtain ⟨S, hS⟩ := requests law.comp_lower law.nonneg
  apply MLRandom.of_finite
  intro f hf hi heq
  -- Amplified weights.
  let ν := volume.withDensity f
  have : IsFiniteMeasure ν := by
    constructor
    rw [withDensity_apply f MeasurableSet.univ, setLIntegral_univ]
    exact lt_top_iff_ne_top.mpr hi
  let r i := ν.real (S.pool 0 i)
  have hν : Comp o ν := by unfold ν; effective
  have hr : Comp o (fun i ↦ lower (r i)) :=
    hν.lower_measureReal ((Requests.comp_pool hS).app (by effective))
  have hm i := (S.isOpen_pool 0 i).measurableSet
  have hs : Summable r :=
    (hasSum_measureReal (S.disjoint_pool 0) hm (measure_ne_top ν _)).summable
  obtain ⟨d, hd, h, -⟩ := law.allowance hr (fun _ ↦ measureReal_nonneg) hs
  have hd' : 0 < (d : ℝ) := Rat.cast_pos.mpr hd
  -- A late pool lies entirely in a high superlevel.
  let K := ENNReal.ofReal (2 / (d : ℝ))
  have nh : {a | K < f a} ∈ 𝓝 U.prob :=
    (hf.lowerSemicontinuous.isOpen_preimage K).mem_nhds
      (heq.symm ▸ ENNReal.ofReal_lt_top : K < f U.prob)
  obtain ⟨i, hi⟩ := (S.eventually_pool_subset 0 U.hasSum (U := {a | K < f a})
    (by rwa [Rat.cast_zero, zero_add])).exists
  have amp : K * volume (S.pool 0 i) ≤ ν (S.pool 0 i) := by
    rw [withDensity_apply f (hm i), ← setLIntegral_const]
    exact setLIntegral_mono' (hm i) fun a ha ↦ (hi ha : K < f a).le
  have amp' : 2 / (d : ℝ) * U.mass i ≤ r i := by
    have le := ENNReal.toReal_mono (measure_ne_top _ _) amp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg zero_le_two hd'.le)] at le
    rw [← S.volume_pool 0 U.hasSum]; exact le
  rw [div_mul_eq_mul_div, div_le_iff₀' hd'] at amp'
  exact (lt_mul_of_one_lt_left (mass_pos U hu i) one_lt_two).not_ge (amp'.trans (h i))

/-! ## Joint randomness -/

namespace Codes

theorem random_cons {n : ℕ} {x : ℝ} {f : Fin n → ℝ}
    (h : MLRandom o volume (x, f)) :
    MLRandom o volume (Fin.cons x f : Fin (n + 1) → ℝ) := by
  let t (z : ℝ × (Fin n → ℝ)) : Fin (n + 1) → ℝ := Fin.cons z.1 z.2
  apply h.map (t := t)
  · let g : Fin (n + 1) → Option (Fin n) := Fin.cons none some
    have hg : Comp o g := Comp.of_finite _
    have hc : Comp o (fun (z : ℝ × (Fin n → ℝ)) i ↦ (g i).elim z.1 z.2) := by effective
    refine hc.congr fun z ↦ funext (Fin.cases ?_ (fun i ↦ ?_))
    · simp only [g, t, Fin.cons_zero, Option.elim_none]
    · simp only [g, t, Fin.cons_succ, Option.elim_some]
  · have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm _
    have eq : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm = t :=
      funext fun z ↦ Fin.insertNth_zero' z.1 z.2
    exact eq ▸ hp

/-- Triangular pairing. At coordinate i we use oracle q(i); the one-step stronger
oracle computes the coordinate and will serve as base for randomness of the tail. -/
theorem joint {n : ℕ} (f : Fin n → ℝ) (q : Fin n → Oracle)
    (h : ∀ i, MLRandom (q i) volume (f i) ∧ Comp (jump (q i)) (f i))
    (hm : ∀ i j, i < j → Comp (q j) (jump (q i))) (ho : ∀ i, Comp (q i) o) :
    MLRandom o volume f := by
  induction n generalizing o with
  | zero =>
    rw [Measure.volume_pi_eq_dirac f]
    intro G _ hp
    refine ⟨1, fun h ↦ ?_⟩
    specialize hp 1
    rw [Measure.dirac_apply_of_mem h, pow_one] at hp
    exact (ENNReal.inv_lt_one.mpr (by norm_num : (1 : ℝ≥0∞) < 2)).not_ge hp
  | succ n ih =>
    rw [← Fin.cons_self_tail f]
    apply random_cons
    apply ((h 0).1.mono (ho 0)).prod Comp.volume_fin_real (ho 0).toJump (h 0).2
    exact ih _ (fun i ↦ q i.succ) (fun i ↦ h _) (fun _ _ h ↦ hm _ _ (Fin.succ_lt_succ_iff.mpr h))
      (fun i ↦ hm _ _ (Fin.succ_pos i))

end Codes

private theorem random_strict {n : ℕ} (f : Fin n → ℝ) (o : Oracle) (r : Fin n → ℕ)
    (hr : StrictMono r)
    (h : ∀ i, IsOmega (iterJump o (r i)) (f i) ∨ IsOmega (iterJump o (r i)) (1 - f i)) :
    MLRandom o volume f := by
  apply joint _ (fun i ↦ iterJump o (r i))
  · intro i
    rcases h i with hx | hx
    · exact ⟨hx.random, hx.comp_jump⟩
    · have := hx.comp_jump
      rw [show f i = -1 * (1 - f i) + 1 by rw [neg_one_mul, neg_sub, sub_add_cancel]]
      exact ⟨hx.random.affine (by effective) (by effective) (neg_ne_zero.mpr one_ne_zero),
        by effective⟩
  · intro i j hij
    rw [← iterJump_succ]
    exact Comp.iterJump_le (hr hij)
  · exact fun _ ↦ Comp.orcl.toIterJump _

/-- Joint randomness at distinct jumps. -/
theorem mlRandom_of_isOmega {n : ℕ} (f : Fin n → ℝ) (o : Oracle) (r : Fin n → ℕ)
    (hr : Function.Injective r)
    (h : ∀ i, IsOmega (iterJump o (r i)) (f i) ∨ IsOmega (iterJump o (r i)) (1 - f i)) :
    MLRandom o volume f := by
  let e := Tuple.sort r
  have hj := random_strict (f ∘ e) o (r ∘ e)
    ((Tuple.monotone_sort r).strictMono_of_injective (hr.comp e.injective))
    (fun i => h (e i))
  have : Comp o ⇑e.symm := Comp.of_finite _
  have hp : Comp o (fun (y : Fin n → ℝ) i => y (e.symm i)) := by effective
  have he := hj.map hp ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) e.symm).symm _)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he

variable {x y : ℝ}

/-! ## Comparing monotone approximations

The moving intervals from "Random lifetimes and growth near the singularity". We will
also use a product version, taking sections as in the pairing proof, to show that in
the presence of extra information, Ω is almost surely still Ω. This combines transfer
of randomness and the Solovay completeness argument without tape conversion.
-/

namespace Codes

variable (a b : ℕ → ℝ) (d : ℝ)

/-- Left endpoints in the Kučera–Slaman interval argument. -/
def cursor : ℕ → ℝ :=
  Nat.recAux (a 0) fun s z ↦ max (a (s + 1)) (z + d * (b (s + 1) - b s))

theorem cursor_succ (s) :
    cursor a b d (s + 1) = max (a (s + 1)) (cursor a b d s + d * (b (s + 1) - b s)) := rfl

/-- Also extend each interval symmetrically left for endpoint issues. -/
def sweep : Set ℝ :=
  ⋃ s, Ioo (cursor a b d s - d * (b (s + 1) - b s)) (cursor a b d s + d * (b (s + 1) - b s))

@[local effective] theorem comp_cursor : Comp o cursor := by
  unfold cursor; effective

theorem comp_sweep : Comp o sweep := by
  change Comp o (fun a b d x ↦ x ∈ sweep a b d)
  simp only [sweep, mem_iUnion, mem_Ioo]
  effective

theorem telescope (mb : Monotone b) (tb : Tendsto b atTop (𝓝 y)) :
    HasSum (fun s ↦ b (s + 1) - b s) (y - b 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun s ↦ sub_nonneg.mpr (mb (Nat.le_succ s)))]
  simp only [Finset.sum_range_sub]
  exact tb.sub_const _

theorem tsum_Ioo {l u w : ℕ → ℝ} {t : ℝ} (hs : HasSum w t) (hp : ∀ s, 0 ≤ w s)
    (hw : ∀ s, u s - l s = w s) : ∑' s, volume (Ioo (l s) (u s)) = ENNReal.ofReal t := by
  simp only [Real.volume_Ioo, hw]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp hs.summable, hs.tsum_eq]

theorem volume_sweep (n : ℕ) (mb : Monotone b) (tb : Tendsto b atTop (𝓝 y)) :
    volume (sweep a b (2⁻¹ ^ n)) ≤ ENNReal.ofReal (2 * (y - b 0)) * 2⁻¹ ^ n := by
  have hs := ((telescope b mb tb).mul_left (2⁻¹ ^ n)).mul_left 2
  apply (measure_iUnion_le _).trans
  rw [tsum_Ioo hs]
  · rw [mul_comm (2⁻¹ ^ n), ← mul_assoc, ENNReal.ofReal_mul' (dyadic_pos n).le,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  · exact fun s ↦ mul_nonneg zero_le_two (mul_nonneg (dyadic_pos n).le
      (sub_nonneg.mpr (mb (Nat.le_succ s))))
  · intro; rw [add_sub_sub_cancel, two_mul]

variable {a b d}

theorem avoid_sweep (ha : ∀ s, a s ≤ x) (tb : Tendsto b atTop (𝓝 y))
    (h : x ∉ sweep a b d) (s) :
    d * (y - b s) ≤ x - a s := by
  have hz (n) : cursor a b d n ≤ x := by
    induction n with
    | zero => exact ha _
    | succ n ih =>
      rw [cursor_succ]
      refine max_le (ha _) (le_of_not_gt fun gt ↦ h (mem_iUnion.mpr ⟨n, ?_, gt⟩))
      exact (sub_lt_self _ (pos_of_lt_add_right (ih.trans_lt gt))).trans_le ih
  have h0 (n) : a n ≤ cursor a b d n := by
    cases n with
    | zero => exact le_rfl
    | succ n => rw [cursor_succ]; exact le_max_left _ _
  apply le_of_tendsto ((tb.sub_const _).const_mul d)
  filter_upwards [eventually_ge_atTop s] with n hn
  rw [le_sub_iff_add_le']
  apply le_trans _ (hz n)
  induction n, hn using Nat.le_induction with
  | base => rw [sub_self, mul_zero, add_zero]; exact h0 _
  | succ n _ ih =>
    rw [cursor_succ, ← sub_add_sub_cancel (b (n + 1)) (b n) (b s), add_comm (b (n + 1) - b n),
      mul_add, ← add_assoc]
    exact le_max_of_le_right (add_le_add_left ih _)

end Codes

attribute [local effective] comp_sweep

/-- Solovay completeness, in a form on errors of monotone approximations. -/
theorem MLRandom.remainder_dom (hx : MLRandom o volume x) (a b : ℕ → ℝ)
    (ha : Comp o a) (hb : Comp o b) (ma : Monotone a) (mb : Monotone b)
    (ta : Tendsto a atTop (𝓝 x)) (tb : Tendsto b atTop (𝓝 y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, y - b n ≤ C * (x - a n) := by
  let G (n : ℕ) := sweep a b (2⁻¹ ^ n)
  have h : Comp o G := by unfold G; effective; intro; exact two_ne_zero
  have hs : ∑' n, volume (G n) ≠ ∞ :=
    MLRandom.tsum_ne_top ENNReal.ofReal_ne_top (fun n ↦ volume_sweep _ _ n mb tb)
  obtain ⟨n, hn⟩ := (hx.eventually_notMem h hs).exists
  exact ⟨_, inv_pos.mpr (dyadic_pos n), fun s ↦
    (le_inv_mul_iff₀ (dyadic_pos n)).mpr (avoid_sweep (ma.ge_of_tendsto ta) tb hn s)⟩

namespace IsOmega

private theorem uniform :
    ∃ (X : Oracle → ℝ) (b : Oracle → ℕ → ℝ), Comp 0 b ∧
      (∀ p, IsOmega p (X p)) ∧ (∀ p, 0 ≤ b p 0) ∧ (∀ p, Monotone (b p)) ∧
      ∀ p, Tendsto (b p) atTop (𝓝 (X p)) := by
  obtain ⟨X, h, hx⟩ := omegas
  obtain ⟨q, hq, mq, -, tq⟩ := h.approx_lower
  refine ⟨X, fun p s ↦ max 0 (q p s), by effective, hx, fun p ↦ le_max_left ..,
    fun p _ _ h ↦ max_le_max le_rfl (Rat.cast_le.mpr (mq p h)), fun p ↦ ?_⟩
  exact max_eq_right (hx p).mem_Ioo.1.le ▸ tendsto_const_nhds.max (tq p)

/-- Almost-sure robustness to additional information. For a computable law of oracles, a
single family of intervals can be laid out uniformly in the oracle, so success at a random
real still holds for a.e. oracle by projecting a test. Apply to uniform approximations of
the halting probabilities in the new oracles. The reservation criterion finishes. -/
theorem ae (hx : IsOmega o x) (ν : Measure Oracle) [IsProbabilityMeasure ν] (h : Comp o ν) :
    ∀ᵐ p ∂ν, Comp p o → IsOmega p x := by
  obtain ⟨X, b, hb, hX, bp, mb, tb⟩ := uniform
  obtain ⟨q, hq, -, hq', tq⟩ := hx.comp_lower.approx_lower'
  let a s := (q s : ℝ)
  have ha : Comp o a := by unfold a; effective
  let G (n : ℕ) := {z : ℝ × Oracle | z.1 ∈ sweep a (b z.2) (2⁻¹ ^ n)}
  have hg : Comp o G := by unfold G; effective; intro; exact two_ne_zero
  have hs : ∑' n, volume.prod ν (G n) ≠ ∞ := by
    apply MLRandom.tsum_ne_top (c := ENNReal.ofReal (2 * 1)) ENNReal.ofReal_ne_top
    intro n
    rw [Measure.prod_apply_symm (hg.app (Disc.comp n)).isOpen.measurableSet]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (2 * 1) * 2⁻¹ ^ n) ?_).trans ?_
    · intro p
      apply (volume_sweep a (b p) n (mb p) (tb p)).trans
      have hle := (sub_le_self _ (bp p)).trans (hX p).mem_Ioo.2.le
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hle zero_le_two)) _
    · rw [lintegral_const, measure_univ, mul_one]
  filter_upwards [hx.random.ae_eventually_notMem h hg hs] with p hp
  intro ho
  obtain ⟨n, hn⟩ := hp.exists
  have := ha.mono ho
  refine (hX p).of_remainder (b p) a (by effective) (by effective)
    (tb p) tq ((mb p).ge_of_tendsto (tb p)) ⟨_, dyadic_pos n, ?_⟩ (Ioo_subset_Icc_self hx.mem_Ioo)
  exact .of_forall (avoid_sweep (a := a) (fun s ↦ (hq' s).le) (tb p) hn)

end IsOmega

/-! ## Equal-limit ratio

For two computable monotone approximations to the same random limit, their remaining errors must
be asymptotically equivalent. As in the manuscript, we show certain gaps small by effective
Borel–Cantelli and then suitably interlace the approximations. We only need this equal-limit
case here, not a ratio theorem comparing different numbers.
-/

namespace MLRandom

open Asymptotics

variable {a b : ℕ → ℝ}

/-- The gap over two steps is small compared to the remaining error. -/
private theorem two_step (hx : MLRandom o volume x)
    (ha : Comp o a) (ma : Monotone a) (ta : Tendsto a atTop (𝓝 x))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, a (n + 2) - a n ≤ c * (x - a (n + 2)) := by
  obtain ⟨r, hr, hrc⟩ := exists_rat_btwn hc
  let G n := Ioo (a (n + 2)) (a (n + 2) + (a (n + 2) - a n) / r)
  have hg : Comp o G := by unfold G Ioo; effective; intro; exact hr.ne'
  have hs : ∑' n, volume (G n) ≠ ∞ := by
    have h1 := telescope (fun n ↦ a (n + 1)) (fun _ _ h ↦ ma (Nat.succ_le_succ h))
      (ta.comp (tendsto_add_atTop_nat 1))
    have h := h1.add (telescope a ma ta)
    simp only [sub_add_sub_cancel] at h
    unfold G
    rw [tsum_Ioo (h.div_const (r : ℝ))]
    · exact ENNReal.ofReal_ne_top
    · exact fun n ↦ div_nonneg (sub_nonneg.mpr (ma (Nat.le_add_right n 2))) hr.le
    · exact fun n ↦ add_sub_cancel_left _ _
  filter_upwards [hx.eventually_notMem hg hs] with n hn
  have hlt : a (n + 2) < x := (ma.ge_of_tendsto ta _).lt_of_ne fun e ↦
    hx.not_comp (e ▸ ha.app (Disc.comp _))
  apply le_trans _ (mul_le_mul_of_nonneg_right hrc.le (sub_nonneg.mpr hlt.le))
  rw [← div_le_iff₀' hr, le_sub_iff_add_le']
  exact le_of_not_gt fun gt ↦ hn ⟨hlt, gt⟩

private theorem bracket {u : ℕ → ℕ} (hu : StrictMono u) {N n} (hn : u N ≤ n) :
    ∃ k, N ≤ k ∧ u k ≤ n ∧ n < u (k + 1) := by
  have hb : BddAbove {k | u k ≤ n} := ⟨n, fun _ h ↦ hu.le_apply.trans h⟩
  refine ⟨_, le_csSup hb hn, Nat.sSup_mem ⟨N, hn⟩ hb, lt_of_not_ge fun h ↦ ?_⟩
  exact Nat.not_succ_le_self _ (le_csSup hb h)

private theorem ratio_ordered (hx : MLRandom o volume x)
    (ha : Comp o a) (hb : Comp o b) (ma : Monotone a) (mb : Monotone b)
    (ta : Tendsto a atTop (𝓝 x)) (tb : Tendsto b atTop (𝓝 x)) (h : ∀ n, a n ≤ b n) :
    (fun n ↦ x - a n) ~[atTop] (fun n ↦ x - b n) := by
  -- Interlace along computably chosen indices.
  obtain ⟨s, hs, hs'⟩ := Comp.search (p := fun i j ↦ i < j ∧ b i < a j) (o := o)
    (by effective) (by
      intro i
      have : b i < x := (mb.ge_of_tendsto tb _).lt_of_ne fun e ↦
        hx.not_comp (e ▸ hb.app (Disc.comp _))
      exact ((eventually_gt_atTop i).and (ta.eventually (lt_mem_nhds this))).exists)
  let u : ℕ → ℕ := Nat.recAux 0 (fun _ ↦ s)
  have mu : StrictMono u := strictMono_nat_of_lt_succ fun _ ↦ (hs' _).1
  apply isLittleO_iff.mpr
  intro c hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.two_step (a := fun k ↦ a (u k))
    (by unfold u; effective) (ma.comp mu.monotone) (ta.comp mu.tendsto_atTop) hc)
  filter_upwards [eventually_ge_atTop (u N)] with n hn
  obtain ⟨k, hk, hl, hr⟩ := bracket mu hn
  have hle : b n ≤ a (u (k + 2)) := (mb hr.le).trans (hs' _).2.le
  rw [Pi.sub_apply, sub_sub_sub_cancel_left, Real.norm_of_nonneg (sub_nonneg.mpr (h n))]
  apply ((sub_le_sub hle (ma hl)).trans (hN k hk)).trans
  exact mul_le_mul_of_nonneg_left ((sub_le_sub le_rfl hle).trans (le_abs_self _)) hc.le

/-- Equal-limit case of “Errors in approximating random reals.” -/
theorem ratio (hx : MLRandom o volume x) (a b : ℕ → ℝ)
    (ha : Comp o a) (hb : Comp o b) (ma : Monotone a) (mb : Monotone b)
    (ta : Tendsto a atTop (𝓝 x)) (tb : Tendsto b atTop (𝓝 x)) :
    (fun n ↦ x - a n) ~[atTop] (fun n ↦ x - b n) := by
  let u n := max (a n) (b n)
  have hu : Comp o u := by unfold u; effective
  have mu : Monotone u := fun _ _ h ↦ max_le_max (ma h) (mb h)
  have tu : Tendsto u atTop (𝓝 x) := max_self x ▸ ta.max tb
  exact (hx.ratio_ordered ha hu ma mu ta tu (fun _ ↦ le_max_left ..)).trans
    (hx.ratio_ordered hb hu mb mu tb tu (fun _ ↦ le_max_right ..)).symm

end MLRandom
end OAI.MathematicalPhysics.NewtonianGravity.Four
