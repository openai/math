module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Wave
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Coupling through a contraction

This is for the coupling argument in §6. Consider a contraction on L² and
two readings into a compact metrizable space (a launch and a terminal reading). Suppose
an ensemble of norm one goes through the contraction with no loss of norm,
and the two laws converge.

The asymptotic support relation is the set of pairs where no surrounding block
of the operator vanishes in the limit. **There is a coupling of the limiting
laws supported on this relation.** Indeed we follow the paper: if a closed
target can't be reached from a compact set, split off the wave there. This
part can't contribute to the target (or even a neighborhood), by operator
norm and finite covering. So just bound with the norm of the rest and use
Strassen's criterion. Here we work on packet space directly: the wave
can be split with sharp localization and the contraction transports the
parts. This avoids an extra diagonal argument with anti-Wick approximants.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open MeasureTheory Filter Set Topology
open scoped ENNReal OAI.MathematicalPhysics.NewtonianGravity.FastNormed

noncomputable section

/-! ## Strassen's theorem (compact case)

We want a probability on the closed relation with prescribed marginals. This
prescribes integrals on linear combinations `f(x) + g(y)`; a layer cake argument
shows the prescription is positive, and we appeal to positive extension and
Riesz representation.
-/

namespace Strassen

/-- Extend a positive functional defined indirectly on a majorizing subspace. -/
private lemma extend {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    (I : E →ₗ[ℝ] ℝ) (T : E →ₗ[ℝ] F)
    (h : ∀ x, 0 ≤ T x → 0 ≤ I x)
    (d : ∀ y, ∃ x, y ≤ T x) :
    ∃ J : F →ₚ[ℝ] ℝ, ∀ x, J (T x) = I x := by
  have mono {a b} (hle : T a ≤ T b) : I a ≤ I b :=
    sub_nonneg.mp (map_sub I b a ▸ h (b - a) (by rw [map_sub]; exact sub_nonneg.mpr hle))
  obtain ⟨S, hS⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have hh (y) : T (S y) = y.val := congrArg Subtype.val (LinearMap.congr_fun hS y)
  obtain ⟨J, hJ, m⟩ := riesz_extension (PointedCone.positive ℝ F)
    ⟨T.range, I ∘ₗ S⟩ (fun x hx => h (S x) ((hh x).symm ▸ hx)) (fun y => by
      obtain ⟨x, hx⟩ := d (-y)
      exact ⟨T.rangeRestrict x, neg_le_iff_add_nonneg.mp hx⟩)
  refine ⟨⟨J, ?_⟩, ?_⟩
  · intro x y hle
    exact sub_nonneg.mp (map_sub J y x ▸ m (y - x) (sub_nonneg.mpr hle))
  intro x
  refine (hJ (T.rangeRestrict x)).trans ?_
  have hs := hh (T.rangeRestrict x)
  exact le_antisymm (mono hs.le) (mono hs.ge)

private lemma represent {E X : Type} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (I : E →ₗ[ℝ] ℝ) (T : E →ₗ[ℝ] C(X, ℝ)) (one : E) (ho : T one = 1)
    (hprob : I one = 1)
    (h : ∀ x, 0 ≤ T x → 0 ≤ I x) :
    ∃ p : ProbabilityMeasure X, ∀ x, ∫ u, T x u ∂p = I x := by
  have : IsOrderedAddMonoid C(X, ℝ) :=
    { add_le_add_left := fun _ _ h f x => add_le_add_left (h x) (f x) }
  have : PosSMulMono ℝ C(X, ℝ) := ⟨fun _ hr _ _ h x => mul_le_mul_of_nonneg_left (h x) hr⟩
  obtain ⟨J, hJ⟩ := extend I T h (fun f => by
    refine ⟨‖f‖ • one, ?_⟩
    rw [map_smul, ho]
    exact fun x => ((le_abs_self _).trans (f.norm_coe_le_norm x)).trans_eq (mul_one _).symm)
  let L : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    ⟨⟨⟨fun f => J f.toContinuousMap, fun _ _ => map_add J ..⟩, fun _ _ => map_smul J ..⟩,
      fun _ _ h => J.monotone h⟩
  have e (x) : ∫ u, T x u ∂(RealRMK.rieszMeasure L) = I x :=
    (RealRMK.integral_rieszMeasure L ⟨T x, .of_compactSpace _⟩).trans (hJ x)
  refine ⟨⟨RealRMK.rieszMeasure L, ⟨?_⟩⟩, e⟩
  have p := e one
  rw [ho, hprob] at p
  rw [← ENNReal.toReal_eq_one_iff]
  simpa only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, Measure.real] using p

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {R : Set (X × X)} {μ ν : ProbabilityMeasure X}

/-- Disjointness from a rectangle implies the two masses sum to at most one. -/
private def Bound (R : Set (X × X)) (μ ν : ProbabilityMeasure X) : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → A ×ˢ B ⊆ Rᶜ → ν.toMeasure B ≤ μ.toMeasure Aᶜ

private lemma int (μ : ProbabilityMeasure X) (f : C(X, ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private def I (μ : ProbabilityMeasure X) : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add (int μ f) (int μ g)
  map_smul' r _ := integral_smul r _

private lemma I_const (μ : ProbabilityMeasure X) (c : ℝ) : I μ (.const _ c) = c := by
  change ∫ _ : X, c ∂μ = _
  rw [integral_const, probReal_univ, one_smul]

private lemma layer (μ : ProbabilityMeasure X) (f : C(X, ℝ)) (hf : 0 ≤ f) :
    ENNReal.ofReal (I μ f) = ∫⁻ t in Ioi (0 : ℝ), μ.toMeasure {x | t < f x} := by
  have hn := ae_of_all μ.toMeasure hf
  exact (ofReal_integral_eq_lintegral_ofReal (int μ f) hn).trans
    (lintegral_eq_lintegral_meas_lt _ hn f.continuous.measurable.aemeasurable)

variable [T2Space X] [SecondCountableTopology X]

private lemma mono_nonneg (h : Bound R μ ν)
    (f g : C(X, ℝ)) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hle : ∀ x y, (x, y) ∈ R → g y ≤ f x) :
    I ν g ≤ I μ f := by
  have hn : 0 ≤ I μ f := integral_nonneg hf
  rw [← ENNReal.ofReal_le_ofReal_iff hn, layer _ _ hf, layer _ _ hg]
  refine lintegral_mono fun t => ?_
  have ho := isOpen_lt (continuous_const (y := t)) g.continuous
  rw [ho.measurableSet.measure_eq_iSup_isCompact]
  refine iSup_le fun B => iSup_le fun hb => iSup_le fun hc => ?_
  rw [← compl_compl {x | t < f x}]
  exact h _ _ (isOpen_lt continuous_const f.continuous).isClosed_compl hc.isClosed
    fun ⟨x, y⟩ ⟨hx, hy⟩ hp => hx ((show t < g y from hb hy).trans_le (hle _ _ hp))

private lemma mono (h : Bound R μ ν)
    (f g : C(X, ℝ)) (hle : ∀ x y, (x, y) ∈ R → g y ≤ f x) :
    I ν g ≤ I μ f := by
  let c := max ‖f‖ ‖g‖
  have hn {p : C(X, ℝ)} (hp : ‖p‖ ≤ c) : 0 ≤ p + .const _ c :=
    fun x => neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans ((p.norm_coe_le_norm x).trans hp))
  have H := mono_nonneg h _ _ (hn (le_max_left ..)) (hn (le_max_right ..))
    (fun _ _ h => add_le_add_left (hle _ _ h) c)
  rwa [map_add, map_add, I_const, I_const, add_le_add_iff_right] at H

/-- Strassen criterion via layer cake and positive extension. -/
private theorem coupling (hc : IsClosed R) (h : Bound R μ ν) :
    ∃ p : ProbabilityMeasure (X × X),
      p.toMeasure.map Prod.fst = μ.toMeasure ∧ p.toMeasure.map Prod.snd = ν.toMeasure ∧
      (∀ᵐ z ∂p.toMeasure, z ∈ R) := by
  have : CompactSpace R := isCompact_iff_compactSpace.mp hc.isCompact
  let pull (g : C(R, X)) := (ContinuousMap.compCLM ℝ ℝ g).toLinearMap
  let T := (pull ⟨_, continuous_subtype_val.fst⟩).coprod
    (pull ⟨_, continuous_subtype_val.snd⟩)
  obtain ⟨p, e⟩ := represent ((I μ).coprod (I ν)) T (1, 0)
    (ContinuousMap.ext fun _ => add_zero _)
    (by change I μ (.const _ 1) + I ν 0 = _; rw [I_const, map_zero, add_zero]) (by
      rintro ⟨f, g⟩ hle
      change 0 ≤ I μ f + I ν g
      rw [← neg_le_iff_add_nonneg, ← map_neg]
      exact mono h _ _ (fun x y h => neg_le_iff_add_nonneg.mpr (hle ⟨(x, y), h⟩)))
  have m : Measurable (Subtype.val : R → _) := measurable_subtype_coe
  refine ⟨p.map Subtype.val, ?_, ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst m]
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (measurable_fst.comp m).aemeasurable f.continuous.aestronglyMeasurable]
    have he := e (f.toContinuousMap, 0)
    change (∫ z : R, f z.val.1 + 0 ∂p) = I μ f.toContinuousMap + I ν 0 at he
    simpa only [map_zero, add_zero] using! he
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd m]
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (measurable_snd.comp m).aemeasurable f.continuous.aestronglyMeasurable]
    have he := e (0, f.toContinuousMap)
    change (∫ z : R, 0 + f z.val.2 ∂p) = I μ 0 + I ν f.toContinuousMap at he
    simpa only [map_zero, zero_add] using! he
  · rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff m.aemeasurable hc.measurableSet).mpr
      (.of_forall fun z => z.property)

end Strassen

/-! ## Asymptotic support -/

namespace Blocks

open scoped InnerProductSpace FastWave

variable {Z : Type} [MeasureSpace Z] {a b : Set Z}

/-- A wave supported a.e. in a set. -/
@[expose] public def On (a : Set Z) (v : Wave Z) : Prop :=
  ∀ᵐ z ∂volume, v z ≠ 0 → z ∈ a

public lemma On.mono {v : Wave Z} (hv : On a v) (hab : a ⊆ b) : On b v :=
  Eventually.mono hv fun _ h hv => hab (h hv)

/-- Multipliers preserve support. -/
public lemma On.mult_on {f : Z → ℂ} {v : Wave Z} (hv : On a v) (hf : MemLp f ∞) :
    On a (mult f v) := by
  filter_upwards [hv, mult_ae hf v] with z hz he hn
  exact hz (right_ne_zero_of_mul (he ▸ hn))

public lemma On.norm_mult_le {f : Z → ℂ} {v : Wave Z} (hv : On a v) (hf : MemLp f ∞)
    {c : ℝ} (hb : ∀ z ∈ a, ‖f z‖ ≤ c) :
    ‖mult f v‖ ≤ c * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hv, mult_ae hf v] with z hz he
  rw [he, norm_mul]
  rcases eq_or_ne (v z) 0 with h | h
  · rw [h, norm_zero, mul_zero, mul_zero]
  exact mul_le_mul_of_nonneg_right (hb z (hz h)) (norm_nonneg _)

private lemma on_onSet (ha : MeasurableSet a) (v : Wave Z) : On a (onSet a v) := by
  filter_upwards [onSet_ae ha v] with z hz hn
  exact of_not_not fun he => hn (hz.trans (indicator_of_notMem he _))

private lemma On.empty {v : Wave Z} (h : On ∅ v) : v = 0 :=
  Lp.ext (EventuallyEq.trans (Eventually.mono h fun _ he => not_ne_iff.mp he)
    (Lp.coeFn_zero ..).symm)

private lemma cut_split (ha : MeasurableSet a) {v : Wave Z} (hv : On (a ∪ b) v) :
    On b (onSet aᶜ v) := by
  filter_upwards [on_onSet ha.compl v, hv.mult_on (memLp_indicator_one ha.compl)] with z h e hc
  exact (e hc).resolve_left (h hc)

variable {X ι : Type} {l : Filter ι}
  {r s : ι → Z → X} {T : ι → Wave Z →L[ℂ] Wave Z}

/-- The block `A → B` is tiny if it tends to zero in operator norm. -/
@[expose] public def Tiny (l : Filter ι) (r s : ι → Z → X)
    (T : ι → Wave Z →L[ℂ] Wave Z) (A B : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ v w : Wave Z, On (r i ⁻¹' A) v → On (s i ⁻¹' B) w →
    ‖⟪w, T i v⟫_ℂ‖ ≤ ε * (‖v‖ * ‖w‖)

/-- A pair belongs to the asymptotic relation if there is no neighborhood
rectangle with vanishing operator block. -/
@[expose] public def Linked [TopologicalSpace X] (l : Filter ι) (r s : ι → Z → X)
    (T : ι → Wave Z →L[ℂ] Wave Z) (x y : X) : Prop :=
  ∀ A ∈ 𝓝 x, ∀ B ∈ 𝓝 y, ¬ Tiny l r s T A B

variable {A A' B B' : Set X}

private lemma Tiny.mono (h : Tiny l r s T A B) (ha : A' ⊆ A) (hb : B' ⊆ B) :
    Tiny l r s T A' B' :=
  fun ε he => (h ε he).mono fun _ h v w hv hw =>
    h v w (hv.mono (preimage_mono ha)) (hw.mono (preimage_mono hb))

private lemma Tiny.empty_left : Tiny l r s T ∅ B :=
  fun _ _ => .of_forall fun _ _ _ hv _ => by
    rw [On.empty hv, map_zero, inner_zero_right, norm_zero, norm_zero, zero_mul, mul_zero]

private lemma Tiny.empty_right : Tiny l r s T A ∅ :=
  fun _ _ => .of_forall fun _ _ _ _ hw => by
    rw [On.empty hw, inner_zero_left, norm_zero, norm_zero, mul_zero, mul_zero]

private lemma Tiny.union_left (ha : ∀ i, MeasurableSet (r i ⁻¹' A))
    (h : Tiny l r s T A B) (h' : Tiny l r s T A' B) : Tiny l r s T (A ∪ A') B := by
  intro ε he
  filter_upwards [h _ (half_pos he), h' _ (half_pos he)] with i hi hi' v w hv hw
  nth_rw 1 [← onSet_add (ha i) v]
  rw [map_add, inner_add_right]
  refine (norm_add_le ..).trans
    ((add_le_add (hi _ _ (on_onSet (ha i) v) hw) (hi' _ _ (cut_split (ha i) hv) hw)).trans ?_)
  have hle (a) := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (norm_onSet_le a v) (norm_nonneg w)) (half_pos he).le
  exact (add_le_add (hle _) (hle _)).trans_eq (by rw [← add_mul, add_halves])

private lemma Tiny.union_right (hb : ∀ i, MeasurableSet (s i ⁻¹' B))
    (h : Tiny l r s T A B) (h' : Tiny l r s T A B') : Tiny l r s T A (B ∪ B') := by
  intro ε he
  filter_upwards [h _ (half_pos he), h' _ (half_pos he)] with i hi hi' v w hv hw
  nth_rw 1 [← onSet_add (hb i) w]
  rw [inner_add_left]
  refine (norm_add_le ..).trans
    ((add_le_add (hi _ _ hv (on_onSet (hb i) w)) (hi' _ _ hv (cut_split (hb i) hw))).trans ?_)
  have hle (b) := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_onSet_le b w) (norm_nonneg v)) (half_pos he).le
  exact (add_le_add (hle _) (hle _)).trans_eq (by rw [← add_mul, add_halves])

variable [TopologicalSpace X]

private def Local (l : Filter ι) (r s : ι → Z → X)
    (T : ι → Wave Z →L[ℂ] Wave Z) (A B : Set X) : Prop :=
  ∃ U V, A ⊆ U ∧ B ⊆ V ∧ IsOpen U ∧ IsOpen V ∧ Tiny l r s T U V

private lemma not_linked {x y : X} (h : ¬Linked l r s T x y) :
    Local l r s T {x} {y} := by
  unfold Linked at h
  push Not at h
  obtain ⟨A, ha, B, hb, ht⟩ := h
  exact ⟨_, _, singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr ha),
    singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hb),
    isOpen_interior, isOpen_interior, ht.mono interior_subset interior_subset⟩

private lemma closed_linked : IsClosed {p : X × X | Linked l r s T p.1 p.2} := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun p hp => ?_)
  obtain ⟨U, V, hx, hy, hu, hv, ht⟩ := not_linked hp
  have hn := (hu.prod hv).mem_nhds (show p ∈ U ×ˢ V from ⟨hx rfl, hy rfl⟩)
  exact mem_of_superset hn fun q hq (h : Linked ..) =>
    h _ (hu.mem_nhds hq.1) _ (hv.mem_nhds hq.2) ht

variable [MeasurableSpace X] [BorelSpace X]

/-- Tiny neighborhoods of points give tiny neighborhoods of compact rectangles. -/
private lemma rectangle (hr : ∀ i, Measurable (r i)) (hs : ∀ i, Measurable (s i))
    (ha : IsCompact A) (hb : IsCompact B)
    (h : ∀ x ∈ A, ∀ y ∈ B, ¬Linked l r s T x y) :
    Local l r s T A B := by
  refine ha.induction_on (p := fun A => Local l r s T A B) ?_ ?_ ?_ ?_
  · exact ⟨_, _, Subset.rfl, subset_univ _, isOpen_empty, isOpen_univ, Tiny.empty_left⟩
  · rintro _ _ hsub ⟨U, V, hx, rest⟩
    exact ⟨U, V, hsub.trans hx, rest⟩
  · rintro _ _ ⟨U, V, hx, hy, hu, hv, ht⟩ ⟨U', V', hx', hy', hu', hv', ht'⟩
    exact ⟨_, _, union_subset_union hx hx', subset_inter hy hy', hu.union hu', hv.inter hv',
      Tiny.union_left (fun i => hu.measurableSet.preimage (hr i))
        (ht.mono Subset.rfl inter_subset_left) (ht'.mono Subset.rfl inter_subset_right)⟩
  intro x hx
  suffices Local l r s T {x} B by
    obtain ⟨U, V, hx, hy, hu, hv, ht⟩ := this
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (hx rfl)), U, V,
      Subset.rfl, hy, hu, hv, ht⟩
  refine hb.induction_on (p := Local l r s T {x}) ?_ ?_ ?_ ?_
  · exact ⟨_, _, subset_univ _, Subset.rfl, isOpen_univ, isOpen_empty, Tiny.empty_right⟩
  · rintro _ _ hsub ⟨U, V, hx, hy, rest⟩
    exact ⟨U, V, hx, hsub.trans hy, rest⟩
  · rintro _ _ ⟨U, V, hx, hy, hu, hv, ht⟩ ⟨U', V', hx', hy', hu', hv', ht'⟩
    exact ⟨_, _, subset_inter hx hx', union_subset_union hy hy', hu.inter hu', hv.union hv',
      Tiny.union_right (fun i => hv.measurableSet.preimage (hs i))
        (ht.mono inter_subset_left Subset.rfl) (ht'.mono inter_subset_right Subset.rfl)⟩
  · intro y hy
    obtain ⟨U, V, hx, hy, hu, hv, ht⟩ := not_linked (h x hx y hy)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hv.mem_nhds (hy rfl)), U, V,
      hx, Subset.rfl, hu, hv, ht⟩

private lemma num {x y z ε : ℝ} (h : x ^ 2 ≤ x * y + ε * z ^ 2) :
    x ^ 2 ≤ y ^ 2 + (2 * ε) * z ^ 2 := by
  linarith only [h, sq_nonneg (x - y)]

private lemma onSet_inner_self (ha : MeasurableSet a) (v : Wave Z) :
    ‖⟪onSet a v, v⟫_ℂ‖ = ‖onSet a v‖ ^ 2 := by
  have e : ⟪onSet a v, v⟫_ℂ = ⟪onSet a v, onSet a v⟫_ℂ := by
    rw [← onSet_inner ha, onSet_mono ha ha .rfl]
  rw [e, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

private lemma prob_est (ha : MeasurableSet a) (hb : MeasurableSet b)
    (L : Wave Z →L[ℂ] Wave Z) (hc : ∀ v, ‖L v‖ ≤ ‖v‖)
    (ψ φ : State Z) (he : ∀ n, L (ψ.vec n) = φ.vec n)
    {ε : ℝ} (heps : 0 ≤ ε)
    (h : ∀ v w, On a v → On b w → ‖⟪w, L v⟫_ℂ‖ ≤ ε * (‖v‖ * ‖w‖)) :
    φ.law.toMeasure.real b ≤ ψ.law.toMeasure.real aᶜ + 2 * ε := by
  rw [← φ.weight_onSet hb, ← ψ.weight_onSet ha.compl, ← mul_one (2 * ε)]
  refine hasSum_le ?_ (φ.hasSum_weight _) ((ψ.hasSum_weight _).add (ψ.mass_one.mul_left _))
  intro n
  refine num ?_
  let w := onSet b (φ.vec n)
  let v := ψ.vec n
  have hw : ‖w‖ ≤ ‖v‖ := (norm_onSet_le b _).trans ((he n) ▸ hc _)
  rw [← onSet_inner_self hb]
  change ‖⟪w, φ.vec n⟫_ℂ‖ ≤ ‖w‖ * ‖onSet aᶜ v‖ + ε * ‖v‖ ^ 2
  rw [← he, ← onSet_add ha (ψ.vec n), map_add, inner_add_right, add_comm (_ * _), sq]
  refine (norm_add_le ..).trans (add_le_add
    ((h _ _ (on_onSet ha _) (on_onSet hb _)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_onSet_le a _) hw (norm_nonneg _) (norm_nonneg _)) heps))
    ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _))))

variable [CompactSpace X] [T2Space X] [SecondCountableTopology X]

/-- Coupling supported on the relation of a contractive transport. -/
public theorem couple [l.NeBot]
    (hr : ∀ i, Measurable (r i)) (hs : ∀ i, Measurable (s i))
    (hc : ∀ i v, ‖T i v‖ ≤ ‖v‖)
    (ψ φ : ι → State Z) (he : ∀ i n, T i ((ψ i).vec n) = (φ i).vec n)
    (μ ν : ProbabilityMeasure X)
    (hμ : Tendsto (fun i => (ψ i).law.map (r i)) l (𝓝 μ))
    (hν : Tendsto (fun i => (φ i).law.map (s i)) l (𝓝 ν)) :
    ∃ p : ProbabilityMeasure (X × X),
      p.toMeasure.map Prod.fst = μ.toMeasure ∧ p.toMeasure.map Prod.snd = ν.toMeasure ∧
      (∀ᵐ z ∂p.toMeasure, Linked l r s T z.1 z.2) := by
  refine Strassen.coupling closed_linked fun A B ha hb h => ?_
  obtain ⟨U, V, hau, hbv, hu, hv, ht⟩ :=
    rectangle (l := l) (T := T) hr hs ha.isCompact hb.isCompact (fun x hx y hy =>
      @h (x, y) ⟨hx, hy⟩)
  have hi := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hu.isClosed_compl
  have lo := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hv
  simp only [ProbabilityMeasure.map_apply' _ (hs _).aemeasurable hv.measurableSet] at lo
  simp only [ProbabilityMeasure.map_apply' _ (hr _).aemeasurable hu.measurableSet.compl] at hi
  refine (measure_mono hbv).trans (lo.trans
    (le_trans liminf_le_limsup
      (le_trans ?_ (hi.trans (measure_mono (compl_subset_compl.mpr hau))))))
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  rw [← limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine limsup_le_limsup ?_
  have heps := half_pos (NNReal.coe_pos.mpr hδ)
  filter_upwards [ht _ heps] with i h
  have e := prob_est (hu.measurableSet.preimage (hr i)) (hv.measurableSet.preimage (hs i))
    (T i) (hc i) _ _ (he i) heps.le h
  rw [mul_div_cancel₀ _ two_ne_zero] at e
  have g := (ENNReal.ofReal_le_ofReal e).trans ENNReal.ofReal_add_le
  rwa [ofReal_measureReal, ofReal_measureReal, ENNReal.ofReal_coe_nnreal] at g

end Blocks
end
end OAI.MathematicalPhysics.NewtonianGravity.Five
