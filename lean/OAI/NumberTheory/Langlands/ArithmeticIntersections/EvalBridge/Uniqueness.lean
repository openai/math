module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Support
public import OAI.MeasureTheory.Langlands.MapOrZero
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Join
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Separating extreme points from a compact set

Auxiliary lemmas in convex geometry.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge

open Filter Topology

open Set

section Milman
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- Convex hull of two compact convex sets is compact. -/
private lemma hull_union {s t : Set E} (hs : IsCompact s) (ht : IsCompact t)
    (hs' : Convex ℝ s) (ht' : Convex ℝ t) :
    IsCompact (convexHull ℝ (s ∪ t)) := by
  rcases s.eq_empty_or_nonempty with rfl|hs₀
  · rwa [empty_union, ht'.convexHull_eq]
  rcases t.eq_empty_or_nonempty with rfl|ht₀
  · rwa [union_empty, hs'.convexHull_eq]
  rw [hs'.convexHull_union ht' hs₀ ht₀]
  have rep : convexJoin ℝ s t =
      (fun p : E × E × ℝ => (1 - p.2.2) • p.1 + p.2.2 • p.2.1) '' (s ×ˢ t ×ˢ Icc 0 1) := by
    ext
    simp [mem_convexJoin, segment_eq_image, and_assoc, exists_and_left]
  rw [rep]
  exact (hs.prod (ht.prod isCompact_Icc)).image (by fun_prop)

variable [T2Space E] [LocallyConvexSpace ℝ E]

/-- A separating functional for an extreme point outside a compact set (Milman's converse). -/
lemma extreme_separator {K s : Set E} (hc : IsCompact K) (hv : Convex ℝ K)
    (hs : IsCompact s) (hsK : s ⊆ K) {x : E} (hx : x ∈ K.extremePoints ℝ)
    (hx' : x ∉ s) :
    ∃ l : E →L[ℝ] ℝ, ∃ r, (∀ y ∈ s, l y < r) ∧ r < l x := by
  let P (s : Set E) :=
    ∃ t, s ⊆ t ∧ IsCompact t ∧ Convex ℝ t ∧ t ⊆ K ∧ x ∉ t
  suffices P s by
    obtain ⟨t, st, ht, ht', -, xt⟩ := this
    obtain ⟨l, r, hl, hx⟩ := geometric_hahn_banach_closed_point ht' ht.isClosed xt
    exact ⟨l, r, fun y hy => hl y (st hy), hx⟩
  refine hs.induction_on ?_ ?_ ?_ ?_
  · exact ⟨∅, Subset.rfl, isCompact_empty, convex_empty, empty_subset _, notMem_empty _⟩
  · rintro _ _ h ⟨t, ht, rest⟩
    exact ⟨t, h.trans ht, rest⟩
  · rintro _ _ ⟨t, ht, tc, tv, tk, xt⟩ ⟨u, hu, uc, uv, uk, xu⟩
    have sub := convexHull_min (union_subset tk uk) hv
    refine ⟨_, (union_subset_union ht hu).trans (subset_convexHull ℝ _),
      hull_union tc uc tv uv, convex_convexHull .., sub, fun hx'' => ?_⟩
    have hex := inter_extremePoints_subset_extremePoints_of_subset sub ⟨hx'', hx⟩
    exact (extremePoints_convexHull_subset hex).elim xt xu
  · intro y hy
    obtain ⟨l, hl⟩ := geometric_hahn_banach_point_point (show y ≠ x by rintro rfl; contradiction)
    obtain ⟨r, hyr, hrx⟩ := exists_between hl
    let t := K ∩ {y | l y ≤ r}
    refine ⟨t, inter_mem (mem_of_superset self_mem_nhdsWithin hsK)
      (mem_nhdsWithin_of_mem_nhds (l.continuous.continuousAt (Iic_mem_nhds hyr))),
      t, Subset.rfl, hc.inter_right (isClosed_le l.continuous continuous_const),
      hv.inter (convex_halfSpace_le l.isLinear _),
      inter_subset_left, fun h => hrx.not_ge h.2⟩

end Milman

/-- Continuous linear forms on a product use finitely many coordinates. -/
lemma form_rep {I : Type*} (l : (I → ℝ) →L[ℝ] ℝ) :
    ∃ s : Finset I, ∃ c : I → ℝ, ∀ x, l x = ∑ i ∈ s, c i * x i := by
  classical
  have op : IsOpen (l ⁻¹' Iio 1) := isOpen_Iio.preimage l.continuous
  obtain ⟨s, u, hu, sub⟩ := isOpen_pi_iff.mp op 0 (by simp)
  have tail (x) (hx : ∀ i ∈ s, x i = (0 : ℝ)) : l x = 0 := by
    by_contra h
    have : l ((l x)⁻¹ • x) < 1 := sub fun i hi => by simpa [hx i hi] using (hu i hi).2
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h] at this
    exact this.false
  refine ⟨s, fun i => l (Pi.single i 1), fun x => ?_⟩
  calc
    l x = l (∑ i ∈ s, Pi.single i (x i)) := by
      rw [← sub_eq_zero, ← map_sub]
      exact tail _ fun i hi => by simp [Finset.sum_apply, Finset.sum_pi_single, hi]
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, ← smul_eq_mul, ← map_smul]
        simp only [← Pi.single_smul, smul_eq_mul, mul_one]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge

/-!
# Majorants tight on a distinguished compact subset

Suppose a class A of affine tests on a compact convex set K contains the
coordinates and the constants and is closed under rational linear combinations.
Assume that every single positive-part operation applied in A admits majorants in
A arbitrarily tight on a designated compact set X ⊆ K. We show:

* X is extreme-point valued.
* Any extreme point outside X is separated from X by a test.
* The tests are uniformly dense on X.

All three properties will be used for uniqueness of representing measures.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge

open Filter Topology

open Set ContinuousMap

variable {I : Type*} {K : Set (I → ℝ)} {X : Set K}
  {A : AddSubgroup C(K, ℝ)}

def coord (K : Set (I → ℝ)) (i : I) : C(K, ℝ) :=
  ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩

structure Majorants (X : Set K) (A : AddSubgroup C(K, ℝ)) : Prop where
  coord_mem (i : I) : coord K i ∈ A
  const_mem (c : ℝ) : const K c ∈ A
  div_mem {f : C(K, ℝ)} : f ∈ A → ∀ n : ℕ, 0 < n → (n : ℝ)⁻¹ • f ∈ A
  affine {f : C(K, ℝ)} : f ∈ A → ∀ (x y z : K) (a b : ℝ), a + b = 1 →
    a • y.val + b • z.val = x.val → a * f y + b * f z = f x
  -- Tight majorants of positive part.
  majorant {f : C(K, ℝ)} : f ∈ A → ∀ ε : ℝ, 0 < ε → ∃ g ∈ A,
    (∀ x : K, max (f x) 0 ≤ g x) ∧ ∀ x ∈ X, g x ≤ max (f x) 0 + ε

namespace Majorants

variable (h : Majorants X A)
include h

lemma extreme {x : K} (hx : x ∈ X) : x.val ∈ K.extremePoints ℝ := by
  refine ⟨x.2, ?_⟩
  rintro y hy z hz ⟨a, b, ha, hb, hab, eq⟩
  let p : K := ⟨y, hy⟩
  let q : K := ⟨z, hz⟩
  have le {f : C(K, ℝ)} (hf : f ∈ A) : f p ≤ f x := by
    apply le_of_not_gt
    intro hfx
    obtain ⟨g, hg, lo, hi⟩ := h.majorant (A.sub_mem hf (h.const_mem (f x)))
      (a * (f p - f x) / 2) (by have := sub_pos.mpr hfx; positivity)
    specialize hi x hx
    simp only [ContinuousMap.sub_apply, const_apply, sub_self, max_self, zero_add] at hi lo
    have pq : a * g p + b * g q = g x := h.affine hg _ _ _ _ _ hab eq
    have hp := (le_max_left _ _).trans (lo p)
    have hq := (le_max_right _ _).trans (lo q)
    nlinarith
  have same (i : I) : coord K i p = coord K i x :=
    le_antisymm (le (h.coord_mem i)) (neg_le_neg_iff.mp <| le <| A.neg_mem (h.coord_mem i))
  exact funext same

private lemma smul_closure {f : C(K, ℝ)} (hf : f ∈ A) (r : ℝ) :
    r • f ∈ A.topologicalClosure := by
  refine Rat.denseRange_cast.induction_on r
    (A.isClosed_topologicalClosure.preimage (continuous_id.smul continuous_const)) ?_
  intro q
  apply A.le_topologicalClosure
  rw [Rat.cast_def, div_eq_mul_inv, mul_smul, Int.cast_smul_eq_zsmul]
  exact A.zsmul_mem (h.div_mem hf q.den q.den_pos) q.num

variable [CompactSpace K] [CompactSpace X]

lemma separates (hv : Convex ℝ K) {x : K} (he : x.val ∈ K.extremePoints ℝ)
    (hx : x ∉ X) : ∃ f ∈ A, 0 < f x ∧ ∀ y ∈ X, f y ≤ 0 := by
  have hX := (isCompact_iff_compactSpace (s := X)).mpr inferInstance
  obtain ⟨l, r, hl, hlx⟩ := extreme_separator
    (isCompact_iff_compactSpace.mpr inferInstance) hv (hX.image continuous_subtype_val)
    (image_subset_iff.mpr fun y _ => y.2) he (by simpa)
  obtain ⟨s, c, rep⟩ := form_rep l
  let F : C(K, ℝ) := ⟨_, l.continuous.comp continuous_subtype_val⟩
  have mem : F ∈ closure (A : Set C(K, ℝ)) := by
    have : F = ∑ i ∈ s, c i • coord K i := by
      ext y
      rw [ContinuousMap.sum_apply]
      exact rep _
    rw [this, ← AddSubgroup.topologicalClosure_coe]
    exact A.topologicalClosure.sum_mem fun i _ => h.smul_closure (h.coord_mem i) _
  let ε := (l x.val - r) / 2
  obtain ⟨f, hf, hf'⟩ := Metric.mem_closure_iff.mp mem ε (half_pos <| sub_pos.mpr hlx)
  have near (y : K) : -ε < l y.val - f y ∧ l y.val - f y < ε :=
    abs_lt.mp (show dist (F y) (f y) < ε from (dist_apply_le_dist y).trans_lt hf')
  refine ⟨_, A.sub_mem hf (h.const_mem (r + ε)), ?_, ?_⟩
  · change 0 < f x - (r + ε)
    unfold ε at *
    linarith [(near x).2]
  intro y hy
  change f y - (r + ε) ≤ 0
  linarith [(near y).1, hl y.val ⟨y, hy, rfl⟩]

omit [CompactSpace K] in
lemma dense_restrictions : Dense (ContinuousMap.restrict X '' (A : Set C(K, ℝ))) := by
  let R : C(K, ℝ) →+ C(X, ℝ) := ⟨⟨ContinuousMap.restrict X, rfl⟩, fun _ _ => rfl⟩
  let L := (A.map R).topologicalClosure
  have cl : IsClosed (L : Set C(X, ℝ)) := (A.map R).isClosed_topologicalClosure
  -- Closed under positive part.
  have pos (f) (hf : f ∈ L) : f ⊔ 0 ∈ L := by
    change f ∈ closure (R '' (A : Set C(K, ℝ))) at hf
    have c : Continuous (fun f : C(X, ℝ) => f ⊔ 0) :=
      continuous_postcomp ⟨_, continuous_id.sup continuous_const⟩
    refine closure_minimal ?_ (cl.preimage c) hf
    rintro _ ⟨f, hf, rfl⟩
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨g, hg, lo, hi⟩ := h.majorant hf _ (half_pos hε)
    refine ⟨R g, ⟨g, hg, rfl⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    refine (dist_le (by positivity)).mpr fun x => ?_
    change dist (max (f x.val) 0) (g x.val) ≤ _
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr <| lo _)]
    exact sub_le_iff_le_add'.mpr (hi _ x.2)
  have sup (f) (hf : f ∈ L) (g) (hg : g ∈ L) : f ⊔ g ∈ L := by
    simpa [sup_add] using L.add_mem (pos _ <| L.sub_mem hf hg) hg
  -- Stone-Weierstrass.
  rw [dense_iff_closure_eq]
  change (L : Set C(X, ℝ)) = _
  rw [← cl.closure_eq]
  refine sublattice_closure_eq_top _ ⟨_, L.zero_mem⟩ ?_ sup ?_
  · intro f hf g hg
    change f ⊓ g ∈ L
    simpa only [neg_sup, neg_neg] using L.neg_mem (sup _ (L.neg_mem hf) _ (L.neg_mem hg))
  -- Two-point interpolation.
  have res {f} (hf : f ∈ A.topologicalClosure) : R f ∈ L :=
    mem_closure_image (continuous_restrict X).continuousAt hf
  have const (c) : const K c ∈ A.topologicalClosure :=
    A.le_topologicalClosure (h.const_mem c)
  intro v x y
  obtain rfl | hxy := eq_or_ne x y
  · exact ⟨_, res (const (v x)), rfl, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, coord K i x.val ≠ coord K i y.val := by
    by_contra! e
    exact hxy (Subtype.ext (Subtype.ext (funext e)))
  let a := coord K i
  let r := (v x - v y) / (a x.val - a y.val)
  refine ⟨_, res (A.topologicalClosure.add_mem
    (h.smul_closure (h.coord_mem i) r) (const (v y - r * a y.val))), ?_, ?_⟩
  · change r * a x.val + (v y - r * a y.val) = _
    have : r * (a x.val - a y.val) = v x - v y :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hi)
    linarith
  · change r * a y.val + (v y - r * a y.val) = _
    ring

end Majorants

end OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge

/-!
# Uniqueness of extreme-boundary representing measure via tight majorants

We work on a compact convex K in a product. We don't need to assume or
prove the extreme boundary is closed: we consider Borel measures on the
boundary itself. Even the product index need not be countable. Make sure to
use the Borel and **not** product σ algebra.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge

open MeasureTheory.Langlands

open Filter Topology

open Set _root_.MeasureTheory Measure ContinuousMap

variable {I : Type*} {K : Set (I → ℝ)}

/-- Boundary of extreme points. -/
abbrev Bd (K : Set (I → ℝ)) := {x : K // x.val ∈ K.extremePoints ℝ}

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

lemma integrable_bd (μ : Measure (Bd K)) [IsFiniteMeasure μ] (f : C(K, ℝ)) :
    Integrable (fun x => f x.val) μ :=
  ((integrable_const ‖f‖).mono'
    (f.continuous.comp continuous_subtype_val).aestronglyMeasurable
    (.of_forall fun _ => f.norm_coe_le_norm _))

namespace Majorants

variable {X : Set K} [CompactSpace X] {A : AddSubgroup C(K, ℝ)}
  (h : Majorants X A) (hv : Convex ℝ K)
  {μ ν : Measure (Bd K)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [ν.InnerRegular]
  (hμ : ∀ᵐ x ∂μ, x.val ∈ X)
  (eq : ∀ f ∈ A, ∫ x, f x.val ∂μ = ∫ x, f x.val ∂ν)

include h hv hμ eq

/-- The second measure is carried by X too. -/
private lemma transfer : ∀ᵐ x ∂ν, x.val ∈ X := by
  -- All tests nonpositive on X stay nonpositive almost everywhere for ν.
  have vanish {f} (hf : f ∈ A) (hf' : ∀ x ∈ X, f x ≤ 0) :
      ∀ᵐ x ∂ν, f x.val ≤ 0 := by
    let F : C(K, ℝ) := ⟨_, f.continuous.max (continuous_const (y := 0))⟩
    have nn : 0 ≤ fun x : Bd K => F x.val := fun _ => le_max_right ..
    have zero : ∫ x, F x.val ∂ν = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (integral_nonneg nn)
      obtain ⟨g, hg, lo, hi⟩ := h.majorant hf ε hε
      calc
        _ ≤ ∫ x, g x.val ∂ν := integral_mono (integrable_bd ..) (integrable_bd ..)
          (fun x => lo x.val)
        _ = ∫ x, g x.val ∂μ := (eq g hg).symm
        _ ≤ ∫ _, ε ∂μ := integral_mono_ae (integrable_bd ..) (integrable_const _)
          (hμ.mono fun _ hx => by simpa [hf' _ hx] using hi _ hx)
        _ = _ := by simp
    exact ((integral_eq_zero_iff_of_nonneg nn (integrable_bd ..)).mp zero).mono
      fun _ hx => (le_max_left _ _).trans hx.le
  -- Uncountably many tests: use inner regularity.
  have hm : MeasurableSet {x : Bd K | x.val ∉ X} :=
    ((isCompact_iff_compactSpace.mpr inferInstance).isClosed.measurableSet.preimage
      measurable_subtype_coe).compl
  rw [ae_iff]
  by_contra hn
  obtain ⟨s, sub, hs, pos⟩ := hm.exists_lt_isCompact (pos_iff_ne_zero.mpr hn)
  apply pos.ne'
  refine hs.induction_on (measure_empty) (fun _ _ => measure_mono_null) (fun _ _ =>
    measure_union_null) ?_
  intro x hx
  obtain ⟨f, hf, hfx, hf'⟩ := h.separates hv x.2 (sub hx)
  exact ⟨_, mem_nhdsWithin_of_mem_nhds
    ((f.continuous.comp continuous_subtype_val).continuousAt (Ioi_mem_nhds hfx)),
    measure_mono_null (fun _ h => not_le.mpr h) (ae_iff.mp (vanish hf hf'))⟩

private lemma eq_all (f : C(K, ℝ)) :
    ∫ x, f x.val ∂μ = ∫ x, f x.val ∂ν := by
  refine dist_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg)
  obtain ⟨_, near, g, hg, rfl⟩ := Metric.dense_iff.mp h.dense_restrictions
    (f.restrict X) (ε / 2) (half_pos hε)
  have approx (ρ : Measure (Bd K)) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x.val ∈ X) :
      dist (∫ x, f x.val ∂ρ) (∫ x, g x.val ∂ρ) ≤ ε / 2 := by
    rw [dist_comm, dist_eq_norm, ← integral_sub (integrable_bd ..) (integrable_bd ..)]
    refine (norm_integral_le_of_norm_le_const (C := ε / 2) ?_).trans_eq (by simp)
    filter_upwards [hρ] with x hx
    exact (dist_apply_le_dist (⟨_, hx⟩ : X)).trans (Metric.mem_ball.mp near).le
  have hν := h.transfer hv hμ eq
  refine (dist_triangle _ _ _).trans ((add_le_add (d := ε / 2) (approx μ hμ) ?_).trans ?_)
  · rw [eq g hg, dist_comm]
    exact approx ν hν
  · linarith

/-- Uniqueness of the extreme-boundary Radon probability with prescribed test integrals,
when represented on X. -/
lemma unique [μ.InnerRegular] : μ = ν := by
  have := InnerRegular.map_of_continuous (μ := μ) continuous_subtype_val
  have := InnerRegular.map_of_continuous (μ := ν) continuous_subtype_val
  have mapEq : μ.map Subtype.val = ν.map Subtype.val := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have cf : Continuous f := f.continuous
    simp only [integral_map measurable_subtype_coe.aemeasurable cf.aestronglyMeasurable]
    exact h.eq_all hv hμ eq f.toContinuousMap
  ext _ hs
  obtain ⟨s, hs, rfl⟩ := hs
  rw [← Measure.map_apply measurable_subtype_coe hs, mapEq, Measure.map_apply
    measurable_subtype_coe hs]

end Majorants

/-- Radon probability on the extreme boundary representing v. -/
structure Represents (μ : Measure (Bd K)) (v : K) : Prop where
  prob : IsProbabilityMeasure μ
  inner : μ.InnerRegular
  bary (i : I) : ∫ x, coord K i x.val ∂μ = coord K i v

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- E covers the evaluation base of v: more precisely, E lifts to a continuous
map into the extreme boundary. P pushes to the unique Radon probability there
representing v, and the range is exactly its support (SP's "evaluation base"). -/
def Covers (E : Ω → K) (P : Measure Ω) (v : K) : Prop :=
  ∃ p : Ω → Bd K, Continuous p ∧ (∀ ω, (p ω).val = E ω) ∧
    Represents (mapOrZero p P) v ∧ (∀ ν, Represents ν v → ν = mapOrZero p P) ∧
    range p = (mapOrZero p P).support

variable {E : Ω → K} {P : Measure Ω} {v : K} {A : AddSubgroup C(K, ℝ)}

theorem covers [IsProbabilityMeasure P] [P.InnerRegular] [P.IsOpenPosMeasure]
    (hv : Convex ℝ K)
    (h : Majorants (range E) A)
    (test : ∀ f ∈ A, ∃ (i j : I) (r : ℝ),
      ∀ x, f x = r * (coord K i x - coord K j x))
    (c : Continuous E)
    (bary : ∀ i, ∫ ω, coord K i (E ω) ∂P = coord K i v) :
    Covers E P v := by
  have := isCompact_iff_compactSpace.mp (isCompact_range c)
  let p : Ω → Bd K := fun ω => ⟨E ω, h.extreme (mem_range_self _)⟩
  have cp : Continuous p := c.subtype_mk _
  have mp : AEMeasurable p P := cp.aemeasurable
  have := (isProbabilityMeasure_map_iff mp).mpr inferInstance
  have := InnerRegular.map_of_continuous (μ := P) cp
  have rep : Represents (P.map p) v := by
    refine ⟨inferInstance, inferInstance, fun i => ?_⟩
    rw [integral_map mp (integrable_bd ..).aestronglyMeasurable]
    exact bary i
  have cl := (isCompact_range cp).isClosed
  have ae : ∀ᵐ x ∂P.map p, x ∈ range p :=
    (ae_map_iff mp cl.measurableSet).mpr (.of_forall fun _ => mem_range_self _)
  refine ⟨p, cp, fun _ => rfl, ?_⟩
  rw [mapOrZero_eq_map mp]
  refine ⟨rep, ?_, ?_⟩
  · intro ν hν
    have := hν.inner
    have := hν.prob
    symm
    refine h.unique hv ?_ ?_
    · filter_upwards [ae]
      rintro _ ⟨ω, rfl⟩
      exact ⟨ω, rfl⟩
    · intro f hf
      obtain ⟨i, j, r, e⟩ := test f hf
      simp_rw [e, integral_const_mul, integral_sub (integrable_bd ..) (integrable_bd ..),
        rep.bary, hν.bary]
  · apply Subset.antisymm _ (support_subset_of_isClosed cl ae)
    rintro _ ⟨ω, rfl⟩
    exact (mem_support_iff_forall _).mpr fun s hs =>
      (P.measure_pos_of_mem_nhds (cp.continuousAt hs)).trans_le (le_map_apply mp _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalBridge
