module

public import OAI.NumberTheory.Langlands.CAT0Projection
public import OAI.NumberTheory.Langlands.CAT0ConvexMinimization
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Metric barycenter, finite version

Comparison summed over a weighted family gives strong convexity, hence the
variance inequality; quadrilateral comparison gives the sharp contraction
bound. Projection puts the barycenter in the closed convex hull, yielding
Jensen via epigraphs (in `CAT0Jensen`).
-/

public section

namespace OAI.NumberTheory.Langlands

variable {ι X : Type*} {s : Finset ι} {w : ι → ℝ}

lemma geoWeights_of_sum_one (hw : ∀ i ∈ s, 0 ≤ w i) (he : ∑ i ∈ s, w i = 1) :
    GeoWeights s w :=
  ⟨hw, he.symm ▸ zero_lt_one⟩

lemma geoWeights_one (hs : s.Nonempty) : GeoWeights s (fun _ => 1) :=
  ⟨fun _ _ => zero_le_one, Finset.sum_pos (fun _ _ => zero_lt_one) hs⟩

lemma GeoWeights.exists_pos (h : GeoWeights s w) : ∃ i ∈ s, 0 < w i := by
  by_contra! h'
  exact h.pos.not_ge (Finset.sum_nonpos h')

section
variable [PseudoMetricSpace X]

lemma geoEnergy_nonneg (hw : ∀ i ∈ s, 0 ≤ w i) (x : ι → X) (p : X) :
    0 ≤ geoEnergy s w x p :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

lemma continuous_geoEnergy (s : Finset ι) (w : ι → ℝ) (x : ι → X) :
    Continuous (geoEnergy s w x) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul ((continuous_id.dist continuous_const).pow 2)

variable {x y : ι → X} {p q : X}

lemma geoEnergy_congr (h : ∀ i ∈ s, w i ≠ 0 → x i = y i) :
    geoEnergy s w x = geoEnergy s w y := by
  ext
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hw : w i = 0
  · rw [hw, zero_mul, zero_mul]
  · rw [h i hi hw]

lemma IsGeoMean.congr (hp : IsGeoMean s w x p)
    (h : ∀ i ∈ s, 0 < w i → x i = y i) :
    IsGeoMean s w y p := by
  refine ⟨hp.weights, ?_⟩
  rw [← geoEnergy_congr fun i hi hw => h i hi ((hp.weights.nonneg _ hi).lt_of_ne hw.symm)]
  exact hp.variance

lemma IsGeoMean.min (hp : IsGeoMean s w x p) (q : X) :
    geoEnergy s w x p ≤ geoEnergy s w x q :=
  (le_add_of_nonneg_right (mul_nonneg hp.weights.pos.le (sq_nonneg _))).trans (hp.variance q)

lemma IsGeoMean.mean_spec [Nonempty X] (hp : IsGeoMean s w x p) :
    IsGeoMean s w x (geoMean s w x) :=
  Classical.epsilon_spec ⟨_, hp⟩

lemma isGeoMean_const (h : GeoWeights s w) (p : X) : IsGeoMean s w (fun _ => p) p := by
  refine ⟨h, fun q => ?_⟩
  simp [geoEnergy, dist_comm p q, Finset.sum_mul]

variable [CAT0 X]

lemma strongGeoConvexOn_geoEnergy (hw : ∀ i ∈ s, 0 ≤ w i) (x : ι → X) :
    StrongGeoConvexOn (∑ i ∈ s, w i) Set.univ (geoEnergy s w x) := by
  refine ⟨geoConvex_univ, fun p _ q _ t ht ht' => ?_⟩
  simp only [geoEnergy, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have := hw i hi
  linear_combination w i * dist_interp_sq_le p q (x i) ht ht'

lemma isGeoMean_of_min (h : GeoWeights s w)
    (hp : ∀ q, geoEnergy s w x p ≤ geoEnergy s w x q) :
    IsGeoMean s w x p :=
  ⟨h, fun q => (strongGeoConvexOn_geoEnergy h.nonneg x).gap
    (Set.mem_univ _) (fun z _ => hp z) q (Set.mem_univ _)⟩

lemma exists_isGeoMean [CompleteSpace X] (h : GeoWeights s w) (x : ι → X) :
    ∃ p, IsGeoMean s w x p := by
  obtain ⟨i, -⟩ := h.exists_pos
  obtain ⟨p, -, hp⟩ := (strongGeoConvexOn_geoEnergy h.nonneg x).exists_min h.pos
    isClosed_univ.isComplete ⟨x i, trivial⟩ (continuous_geoEnergy ..).continuousOn
    ⟨0, fun q _ => geoEnergy_nonneg h.nonneg _ _⟩
  exact ⟨p, h, fun q => hp q trivial⟩

lemma isGeoMean_geoMean [CompleteSpace X] [Nonempty X] (h : GeoWeights s w) (x : ι → X) :
    IsGeoMean s w x (geoMean s w x) :=
  Classical.epsilon_spec (exists_isGeoMean h x)

/-- Contraction with respect to mean distance. -/
lemma IsGeoMean.dist_le (hp : IsGeoMean s w x p) (hq : IsGeoMean s w y q) :
    (∑ i ∈ s, w i) * dist p q ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with he | hd
  · rw [← he, mul_zero]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hp.weights.nonneg i hi) dist_nonneg
  have h : geoEnergy s w y p + geoEnergy s w x q -
      geoEnergy s w x p - geoEnergy s w y q ≤
      2 * dist p q * ∑ i ∈ s, w i * dist (x i) (y i) := by
    unfold geoEnergy
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have := hp.weights.nonneg i hi
    linear_combination w i * CAT0.quadrilateral p q (x i) (y i)
  have h' := hq.variance p
  rw [dist_comm q p] at h'
  apply (mul_le_mul_iff_right₀ hd).mp
  linear_combination (hp.variance q + h' + h) / 2

end

section
variable [MetricSpace X] {x : ι → X} {p q : X} {S : Set X}

lemma IsGeoMean.eq_of_le (hp : IsGeoMean s w x p)
    (hq : geoEnergy s w x q ≤ geoEnergy s w x p) : p = q := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  refine le_antisymm ((mul_le_mul_iff_right₀ hp.weights.pos).mp ?_) (sq_nonneg _)
  linear_combination hp.variance q + hq

lemma IsGeoMean.unique (hp : IsGeoMean s w x p) (hq : IsGeoMean s w x q) : p = q :=
  hp.eq_of_le (hq.min _)

lemma IsGeoMean.eq [Nonempty X] (hp : IsGeoMean s w x p) : p = geoMean s w x :=
  hp.unique hp.mean_spec

lemma IsGeoProj.energy_le (hq : IsGeoProj S p q) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : ∀ i ∈ s, 0 < w i → x i ∈ S) : geoEnergy s w x q ≤ geoEnergy s w x p := by
  refine Finset.sum_le_sum fun i hi => ?_
  rcases (hw i hi).eq_or_lt with he | hw'
  · rw [← he, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (hq.obtuse _ (hx i hi hw'))) hw'.le

variable [CAT0 X]

lemma IsGeoMean.mem (hp : IsGeoMean s w x p) (hs : GeoConvex S) (hc : IsComplete S)
    (hx : ∀ i ∈ s, 0 < w i → x i ∈ S) : p ∈ S := by
  obtain ⟨i, hi, hi'⟩ := hp.weights.exists_pos
  have hq := hs.isGeoProj hc ⟨_, hx i hi hi'⟩ p
  exact (hp.eq_of_le (hq.energy_le hp.weights.nonneg hx)).symm ▸ hq.mem

lemma isGeoMean_of_minOn (hw : GeoWeights s w) (hs : GeoConvex S) (hc : IsComplete S)
    (hx : ∀ i ∈ s, 0 < w i → x i ∈ S)
    (hp : ∀ q ∈ S, geoEnergy s w x p ≤ geoEnergy s w x q) : IsGeoMean s w x p := by
  obtain ⟨i, hi, hi'⟩ := hw.exists_pos
  apply isGeoMean_of_min hw
  intro q
  have hq := hs.isGeoProj hc ⟨_, hx i hi hi'⟩ q
  exact (hp _ hq.mem).trans (hq.energy_le hw.nonneg hx)

variable {Y : Type*} [MetricSpace Y] [CAT0 Y] {f : X → Y}

lemma GeoConvex.image_isometry (hs : GeoConvex S)
    (hf : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) = dist x y) : GeoConvex (f '' S) := by
  refine hs.image (fun a ha b hb t ht ht' => ?_)
  have hm := hs ha hb ht ht'
  apply eq_interp ht ht'
  · rw [hf _ hm _ ha, hf _ ha _ hb, dist_interp_left _ _ ht ht']
  · rw [hf _ hm _ hb, hf _ ha _ hb, dist_interp_right _ _ ht ht']

lemma IsGeoMean.mapOn (hp : IsGeoMean s w x p) (hs : GeoConvex S) (hc : IsComplete S)
    (hx : ∀ i ∈ s, 0 < w i → x i ∈ S)
    (hf : ∀ a ∈ S, ∀ b ∈ S, dist (f a) (f b) = dist a b) :
    IsGeoMean s w (fun i => f (x i)) (f p) := by
  have hc' : IsComplete (f '' S) := by
    have := hc.completeSpace_coe
    have hi : Isometry (S.domRestrict f) :=
      isometry_iff_dist_eq.mpr fun a b => hf _ a.property _ b.property
    simpa using hi.isUniformInducing.isComplete_range
  apply isGeoMean_of_minOn hp.weights (hs.image_isometry hf) hc'
    (fun i hi hi' => ⟨_, hx i hi hi', rfl⟩)
  have he (q) (hq : q ∈ S) : geoEnergy s w (fun i => f (x i)) (f q) = geoEnergy s w x q := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases (hp.weights.nonneg i hi).eq_or_lt with hi' | hi'
    · rw [← hi', zero_mul, zero_mul]
    rw [hf _ hq _ (hx i hi hi')]
  rintro _ ⟨q, hq, rfl⟩
  rw [he p (hp.mem hs hc hx), he q hq]
  exact hp.min q

lemma IsGeoMean.map [CompleteSpace X] (hp : IsGeoMean s w x p) (hf : Isometry f) :
    IsGeoMean s w (fun i => f (x i)) (f p) :=
  hp.mapOn geoConvex_univ isClosed_univ.isComplete (fun _ _ _ => trivial)
    (fun _ _ _ _ => hf.dist_eq ..)

lemma _root_.OAI.NumberTheory.Langlands.Isometry.geoMean [CompleteSpace X] [Nonempty X] [Nonempty Y]
    (hf : Isometry f) (hw : GeoWeights s w) (x : ι → X) :
    f (Langlands.geoMean s w x) = Langlands.geoMean s w (fun i => f (x i)) :=
  ((isGeoMean_geoMean hw x).map hf).eq

end

end OAI.NumberTheory.Langlands
