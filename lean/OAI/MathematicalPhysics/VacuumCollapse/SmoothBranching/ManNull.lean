module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManNullDefs
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Lower-dimensional null sets on manifolds

Lemmas for Hausdorff-null sets, including the product with a Euclidean space;
then the corresponding theory in charts. No measurability hypotheses.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology

section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {d : ℕ} {s : Set X}

theorem hNull_iff [MeasurableSpace X] [BorelSpace X] :
    HNull d s ↔ μH[d] s = 0 := by
  simp [HNull, Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric]

namespace HNull

theorem mono (hs : HNull d s) {t : Set X} (ht : t ⊆ s) : HNull d t :=
  measure_mono_null ht hs

theorem empty : HNull d (∅ : Set X) :=
  measure_empty

theorem union (hs : HNull d s) {t : Set X} (ht : HNull d t) : HNull d (s ∪ t) :=
  measure_union_null hs ht

theorem iUnion {ι : Sort*} [Countable ι] {s : ι → Set X}
    (h : ∀ i, HNull d (s i)) : HNull d (⋃ i, s i) :=
  measure_iUnion_null h

/-- A convenient local-to-global principle for nullity. It can be applied to
images of nondeterministic maps, e.g. the union of fibers. -/
theorem biUnion_local {Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    {t : Set Z} {f : Z → Set X}
    (h : ∀ z ∈ t, ∃ u ∈ 𝓝[t] z, HNull d (⋃ y ∈ u, f y)) :
    HNull d (⋃ y ∈ t, f y) := by
  choose! u hu h using h
  obtain ⟨s, hs, hc, hcover⟩ := countable_cover_nhdsWithin hu
  have := hc.to_subtype
  apply (iUnion (fun z : s ↦ h z (hs z.property))).mono
  refine iUnion₂_subset fun y hy ↦ ?_
  obtain ⟨z, hz, hy⟩ := mem_iUnion₂.1 (hcover hy)
  exact subset_iUnion_of_subset (⟨z, hz⟩ : s) (subset_biUnion_of_mem hy)

theorem image_local {Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    {t : Set Z} {f : Z → X} (h : ∀ z ∈ t, ∃ u ∈ 𝓝[t] z, HNull d (f '' u)) :
    HNull d (f '' t) := by
  simp only [image_eq_iUnion] at h ⊢
  exact biUnion_local h

theorem mono_dim {e : ℕ} (hs : HNull d s) (h : d ≤ e) : HNull e s := by
  borelize X
  rw [hNull_iff] at hs ⊢
  exact nonpos_iff_eq_zero.mp ((Measure.hausdorffMeasure_mono (by exact_mod_cast h) s).trans_eq hs)

theorem image_lip (hs : HNull d s) {f : X → Y} {K : ℝ≥0} (h : LipschitzOnWith K f s) :
    HNull d (f '' s) := by
  borelize X Y
  rw [hNull_iff] at hs ⊢
  exact nonpos_iff_eq_zero.mp ((h.hausdorffMeasure_image_le d.cast_nonneg).trans_eq
    (by rw [hs, mul_zero]))

theorem image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {s : Set E} {f : E → F} (hs : HNull d s) (hf : DifferentiableOn ℝ f s) :
    HNull d (f '' s) := by
  obtain ⟨t, A, -, hcover, hA, -⟩ :=
    exists_closed_cover_approximatesLinearOn_of_hasFDerivWithinAt f s _
      (fun x hx ↦ (hf x hx).hasFDerivWithinAt) (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
  rw [← inter_eq_self_of_subset_left hcover, inter_iUnion, image_iUnion]
  refine iUnion fun n ↦ ?_
  have h := (hA n).lipschitzOnWith.add (A n).lipschitzWith.lipschitzOnWith
  simp only [Pi.sub_apply, sub_add_cancel] at h
  exact (hs.mono inter_subset_left).image_lip h

/-! ### Products with the line

To estimate the Hausdorff premeasure at any scale, project its restriction to a strip of
width 1 / 2. On small sets of diameter ≤ r, subdivide that interval into intervals of
length r to control the projected measure by r ^ d.
-/
open Metric

private theorem strip_bound {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2)
    (hs : ediam s ≤ ENNReal.ofReal r)
    (μ : OuterMeasure (X × ℝ))
    (hμ : ∀ t, ediam t ≤ ENNReal.ofReal r → μ t ≤ ediam t ^ (d + 1))
    (a : ℝ) :
    μ (s ×ˢ Ioc a (a + 1 / 2)) ≤ ENNReal.ofReal r ^ d := by
  let R := ENNReal.ofReal r
  have bound (n : ℕ) :
      μ (s ×ˢ Ioc a (a + n * r)) ≤ R ^ (d + 1) * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      let b := a + n * r
      rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      have ab : a ≤ b := le_add_of_nonneg_right (by positivity)
      rw [← Ioc_union_Ioc_eq_Ioc ab (le_add_of_nonneg_right hr.le), prod_union, mul_add, mul_one]
      apply (measure_union_le _ _).trans (add_le_add ih ?_)
      have hb : ediam (s ×ˢ Ioc b (b + r)) ≤ R := by
        apply ediam_le
        intro x hx y hy
        rw [Prod.edist_eq]
        refine max_le ((edist_le_ediam_of_mem hx.1 hy.1).trans hs) ?_
        exact (edist_le_ediam_of_mem hx.2 hy.2).trans (by rw [Real.ediam_Ioc, add_sub_cancel_left])
      exact (hμ _ hb).trans (pow_le_pow_left' hb _)
  let n := ⌈(1 / 2) / r⌉₊
  have hn : (1 / 2 : ℝ) ≤ n * r := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have hn' : n * r ≤ (1 : ℝ) := calc
    _ ≤ (1 / 2 / r + 1) * r :=
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hr.le
    _ ≤ 1 := by
      rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul]
      exact (add_le_add le_rfl hr').trans_eq (add_halves (1 : ℝ))
  have nr : R * n ≤ 1 := by
    rw [mul_comm]
    simpa only [ENNReal.ofReal_mul' hr.le, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      using ENNReal.ofReal_le_ofReal hn'
  refine (measure_mono (prod_mono Subset.rfl (Ioc_subset_Ioc_right
    (add_le_add le_rfl hn)))).trans ((bound n).trans ?_)
  rw [pow_succ, mul_assoc]
  exact mul_le_of_le_one_right zero_le nr

private theorem prod_strip (hs : HNull d s) (a : ℝ) :
    HNull (d + 1) (s ×ˢ Ioc a (a + 1 / 2)) := by
  unfold HNull OuterMeasure.mkMetric OuterMeasure.mkMetric'
  simp only [OuterMeasure.iSup_apply]
  refine nonpos_iff_eq_zero.mp (iSup₂_le (fun δ hδ ↦ ?_))
  let μ : OuterMeasure (X × ℝ) :=
    OuterMeasure.mkMetric'.pre (fun t ↦ ediam t ^ (d + 1)) δ
  let ν := OuterMeasure.map Prod.fst
    (OuterMeasure.restrict (Prod.snd ⁻¹' Ioc a (a + 1 / 2)) μ)
  let R := min δ (ENNReal.ofReal (1 / 2))
  obtain ⟨ε, hε, hε'⟩ := exists_between (show 0 < R from lt_min hδ (by positivity))
  have e (t) : ν t = μ (t ×ˢ Ioc a (a + 1 / 2)) := by
    simp only [ν, OuterMeasure.map_apply, OuterMeasure.restrict_apply]
    rfl
  suffices ν ≤ OuterMeasure.mkMetric (fun r ↦ r ^ d) from
    (e s).ge.trans ((this s).trans hs.le)
  refine OuterMeasure.le_mkMetric _ ν ε hε (fun t ht ↦ ?_)
  have h := ht.trans_lt hε'
  let := nhdsGT_neBot_of_exists_gt ⟨R, h⟩
  apply ge_of_tendsto (ENNReal.Tendsto.pow (show Tendsto id (𝓝[>] (ediam t)) _ from
    tendsto_id'.mpr nhdsWithin_le_nhds))
  filter_upwards [Ioo_mem_nhdsGT h] with r hr
  change _ ≤ r ^ d
  have eq := ENNReal.ofReal_toReal hr.2.ne_top
  rw [← eq]
  rw [e]
  refine strip_bound ?_ ?_ ?_ μ ?_ a
  · exact ENNReal.toReal_pos hr.1.pos.ne' hr.2.ne_top
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (le_min_iff.mp hr.2.le).2
  · rw [eq]
    exact hr.1.le
  · intro t ht
    rw [eq] at ht
    exact OuterMeasure.mkMetric'.pre_le (ht.trans (le_min_iff.mp hr.2.le).1)

theorem prod_real (hs : HNull d s) :
    HNull (d + 1) (s ×ˢ (univ : Set ℝ)) := by
  apply (iUnion (fun q : ℚ ↦ prod_strip hs q)).mono
  intro p hp
  obtain ⟨q, h, h'⟩ := exists_rat_btwn (show p.2 - 1 / 2 < p.2 from sub_lt_self _ (by positivity))
  exact mem_iUnion.mpr ⟨q, hp.1, h', (sub_lt_iff_lt_add.mp h).le⟩

theorem prod_pi (hs : HNull d s) (m : ℕ) :
    HNull (d + m) (s ×ˢ (univ : Set (Fin m → ℝ))) := by
  induction m with
  | zero =>
    have h := hs.image_lip
      (LipschitzWith.id.prodMk (LipschitzWith.const (0 : Fin 0 → ℝ))).lipschitzOnWith
    exact h.mono fun (x, y) hx ↦ ⟨x, hx.1, Prod.ext rfl (Subsingleton.elim _ _)⟩
  | succ m ih =>
    let e : ((Fin m → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
      .ofFinrankEq (by simp)
    let f (p : (X × (Fin m → ℝ)) × ℝ) := (p.1.1, e (p.1.2, p.2))
    open _root_.LipschitzWith (prod_fst prod_snd) in
    apply (ih.prod_real.image_lip (f := f) ((prod_fst.comp prod_fst).prodMk (e.toContinuousLinearMap.lipschitzWith.comp
      ((prod_snd.comp prod_fst).prodMk prod_snd))).lipschitzOnWith).mono
    exact fun (x, y) hx ↦ ⟨((x, (e.symm y).1), (e.symm y).2), ⟨⟨hx.1, trivial⟩, trivial⟩,
      Prod.ext rfl (e.apply_symm_apply y)⟩

theorem pi_iff {s : Set (Fin d → ℝ)} : HNull d s ↔ volume s = 0 := by
  rw [hNull_iff, ← hausdorffMeasure_pi_real, Fintype.card_fin]

theorem singleton (x : X) (hd : 0 < d) : HNull d ({x} : Set X) := by
  borelize X
  have := Measure.nullSingletonClass_hausdorff X (show (0 : ℝ) < d by exact_mod_cast hd)
  rw [hNull_iff, measure_singleton]

theorem of_lt_pi {m : ℕ} (h : m < d) (s : Set (Fin m → ℝ)) : HNull d s := by
  have hp : HNull (d - m) ({0} : Set ℝ) := singleton _ (by omega)
  have := (hp.prod_pi m).image_lip LipschitzWith.prod_snd.lipschitzOnWith
  rw [Nat.sub_add_cancel h.le] at this
  exact this.mono fun x _ ↦ ⟨(0, x), ⟨rfl, trivial⟩, rfl⟩

end HNull

end

open scoped ContDiff
namespace Mfd

variable {m n : ℕ} {M : Mfd m} {N : Mfd n} {d : ℕ} {s : Set M}

namespace Null

theorem mono (hs : M.Null d s) {t : Set M} (ht : t ⊆ s) : M.Null d t :=
  fun p ↦ (hs p).mono (image_mono (inter_subset_inter_left _ ht))

theorem empty : M.Null d ∅ := by
  intro p
  rw [empty_inter, image_empty]
  exact HNull.empty

theorem singleton (x : M) (hd : 0 < d) : M.Null d {x} :=
  fun p ↦ (HNull.singleton (M.chart p x) hd).mono (by
    rintro _ ⟨_, ⟨rfl, _⟩, rfl⟩
    exact rfl)

theorem union (hs : M.Null d s) {t : Set M} (ht : M.Null d t) : M.Null d (s ∪ t) := by
  intro p
  rw [union_inter_distrib_right, image_union]
  exact (hs p).union (ht p)

theorem iUnion {ι : Sort*} [Countable ι] {s : ι → Set M}
    (hs : ∀ i, M.Null d (s i)) : M.Null d (⋃ i, s i) := by
  intro p
  rw [iUnion_inter, image_iUnion]
  exact HNull.iUnion (fun i ↦ hs i p)

theorem mono_dim (hs : M.Null d s) {e : ℕ} (h : d ≤ e) : M.Null e s :=
  fun p ↦ (hs p).mono_dim h

theorem of_lt (hd : m < d) : M.Null d s :=
  fun _ ↦ HNull.of_lt_pi hd _

theorem biUnion_local {Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    {t : Set Z} {f : Z → Set M}
    (h : ∀ z ∈ t, ∃ u ∈ 𝓝[t] z, M.Null d (⋃ y ∈ u, f y)) :
    M.Null d (⋃ y ∈ t, f y) := by
  intro p
  simp only [iUnion_inter, image_iUnion]
  refine HNull.biUnion_local (fun z hz ↦ ?_)
  obtain ⟨u, hu, hu'⟩ := h z hz
  exact ⟨u, hu, by simpa only [iUnion_inter, image_iUnion] using hu' p⟩

theorem image_local {Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    {t : Set Z} {f : Z → M} (h : ∀ z ∈ t, ∃ u ∈ 𝓝[t] z, M.Null d (f '' u)) :
    M.Null d (f '' t) := by
  simp only [image_eq_iUnion] at h ⊢
  exact biUnion_local h

theorem of_local (h : ∀ x ∈ s, ∃ u ∈ 𝓝[s] x, M.Null d u) : M.Null d s := by
  rw [← image_id s]
  apply image_local
  simpa only [image_id]

theorem image (hs : M.Null d s) {f : M → N} {k : ℕ∞ω} (hf : CdOn M N k f s)
    (hk : k ≠ 0) : N.Null d (f '' s) := by
  intro q
  rw [← image_inter_preimage, ← image_comp]
  apply HNull.image_local
  intro x _
  let t := s ∩ f ⁻¹' (N.chart q).source
  let u := t ∩ (M.chart x).source
  refine ⟨u, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    ((M.chart x).open_source.mem_nhds (M.mem x))), ?_⟩
  have hu : HNull d (M.chart x '' u) :=
    (hs x).mono (image_mono fun _ hy ↦ ⟨hy.1.1, hy.2⟩)
  have h : DifferentiableOn ℝ (inCharts M N f x q) (M.chart x '' u) := by
    rintro _ ⟨y, hy, rfl⟩
    apply (((hf y hy.1.1).2 x q hy.2 hy.1.2).differentiableWithinAt hk).mono
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_preimage, (M.chart x).left_inv hz.2]
    exact hz.1.1
  apply (hu.image h).mono
  rw [← image_comp]
  refine (image_congr ?_).le
  intro y hy
  simp only [Function.comp_apply, inCharts, (M.chart x).left_inv hy.2]

theorem prod_right (hs : M.Null d s) {t : Set N} :
    (M ×ᵐ N).Null (d + n) (s ×ˢ t) := by
  intro p
  apply (((hs p.1).prod_pi n).image_lip (vprod m n).toContinuousLinearMap.lipschitzWith.lipschitzOnWith).mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(_, _), ⟨⟨x.1, ⟨hx.1.1, hx.2.1.1⟩, rfl⟩, trivial⟩, rfl⟩

theorem prod_left (hs : M.Null d s) {t : Set N} :
    (N ×ᵐ M).Null (n + d) (t ×ˢ s) := by
  rw [Nat.add_comm n d]
  intro p
  apply (((hs p.2).prod_pi n).image_lip
    ((vprod n m).toContinuousLinearMap.lipschitzWith.comp (LipschitzWith.prod_snd.prodMk
      LipschitzWith.prod_fst)).lipschitzOnWith).mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(_, _), ⟨⟨x.2, ⟨hx.1.2, hx.2.1.2⟩, rfl⟩, trivial⟩, rfl⟩

theorem interior_eq_empty (hs : M.Null m s) : interior s = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  let e := M.chart x
  have hm := (e.isOpen_image_of_subset_source
    (isOpen_interior.inter e.open_source) inter_subset_right).measure_pos volume
    ⟨e x, x, ⟨hx, M.mem x⟩, rfl⟩
  exact hm.ne' (HNull.pi_iff.mp ((hs x).mono
    (image_mono (inter_subset_inter_left _ interior_subset))))

theorem dense_compl (hs : M.Null m s) : Dense sᶜ := by
  rw [dense_iff_closure_eq, closure_compl, hs.interior_eq_empty, compl_empty]

theorem of_chart {p : M} (hs : s ⊆ (M.chart p).source)
    (h : HNull d (M.chart p '' s)) : M.Null d s := by
  intro q
  have h' := h.mono (image_mono (inter_subset_left (t := (M.chart q).source)))
  apply (h'.image (((M.compat p q).differentiableOn one_ne_zero).mono ?_)).mono
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, congrArg (M.chart q) ((M.chart p).left_inv (hs hx.1))⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨(M.chart p).map_source (hs hx.1), ?_⟩
    rw [mem_preimage, (M.chart p).left_inv (hs hx.1)]
    exact hx.2

end Null
end Mfd

section euclidean

variable {m n d : ℕ}

theorem null_flat {s : Set (V m)} : (flat m).Null d s ↔ HNull d s := by
  change (∀ _ : V m, HNull d (id '' (s ∩ univ))) ↔ _
  rw [inter_univ, image_id, forall_const]

theorem null_flat_volume {s : Set (V m)} : (flat m).Null m s ↔ volume s = 0 :=
  null_flat.trans HNull.pi_iff

theorem HNull.image_cle_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (e : E ≃L[ℝ] F) :
    HNull d (e '' s) ↔ HNull d s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_lip e.toContinuousLinearMap.lipschitzWith.lipschitzOnWith⟩
  exact (h.image_lip e.symm.toContinuousLinearMap.lipschitzWith.lipschitzOnWith).mono fun x hx ↦
    ⟨_, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩

theorem null_line {s : Set ℝ} : line.Null d s ↔ HNull d s := by
  let e := (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 ↦ ℝ)).symm
  change (∀ _ : ℝ, HNull d (e '' (s ∩ univ))) ↔ _
  rw [inter_univ, forall_const, HNull.image_cle_iff]

theorem HNull.haar_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (hd : Module.finrank ℝ E = d)
    {s : Set E} : HNull d s ↔ μ s = 0 := by
  rw [← hd, hNull_iff]
  exact ⟨fun h ↦ Measure.absolutelyContinuous_isAddHaarMeasure _ _ h,
    fun h ↦ Measure.absolutelyContinuous_isAddHaarMeasure _ _ h⟩

theorem null_line_volume {s : Set ℝ} : line.Null 1 s ↔ volume s = 0 :=
  null_line.trans (HNull.haar_iff _ (by simp))

theorem null_flat_prod_flat {s : Set (V m × V n)} :
    (flat m ×ᵐ flat n).Null d s ↔ HNull d s := by
  have E (p : flat m ×ᵐ flat n) : ((flat m ×ᵐ flat n).chart p).source = univ :=
    eq_univ_of_forall fun _ ↦ ⟨⟨trivial, trivial⟩, trivial⟩
  change (∀ _ : V m × V n, HNull d (vprod m n '' (s ∩
    ((flat m ×ᵐ flat n).chart ((0, 0) : V m × V n)).source))) ↔ _
  rw [E, inter_univ, forall_const, HNull.image_cle_iff]

theorem null_flat_prod_flat_volume {s : Set (V m × V n)} :
    (flat m ×ᵐ flat n).Null (m + n) s ↔ volume s = 0 := by
  have : Measure.IsAddHaarMeasure (volume : Measure (V m × V n)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  exact null_flat_prod_flat.trans (HNull.haar_iff _ (by simp [V]))

end euclidean

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
