module
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Abel
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Label elementary properties

Rank algebra, event operations, symmetric difference distance, a.e.,
normalized probabilities.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical

open scoped symmDiff

variable {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]


lemma rr_pos {x : R} : 0 < rr x ↔ x ≠ 0 := dist_pos

lemma rr_one_pos [Nontrivial R] : 0 < rr (1 : R) := rr_pos.mpr one_ne_zero

@[fun_prop] lemma continuous_rr : Continuous (rr : R → ℝ) := continuous_id.dist continuous_const

section Ranked
variable [RankedRing R]

@[simp] lemma rr_neg (x : R) : rr (-x) = rr x := by
  rw [← zero_sub, rr_sub_eq_dist, dist_comm]; rfl

lemma rr_add_le (x y : R) : rr (x+y) ≤ rr x + rr y := by
  change dist (x+y) 0 ≤ _
  apply (dist_triangle _ y _).trans
  rw [← rr_sub_eq_dist, add_sub_cancel_right]
  exact le_rfl

lemma rr_sub_le (x y : R) : rr (x-y) ≤ rr x + rr y := by
  rw [sub_eq_add_neg]; simpa using rr_add_le x (-y)

lemma rr_le_one (x : R) : rr x ≤ rr (1 : R) := by
  simpa using rr_mul_le_left 1 x

namespace RankedRing

lemma dist_mul_right_le (x y z : R) : dist (x*z) (y*z) ≤ dist x y := by
  rw [← rr_sub_eq_dist, ← rr_sub_eq_dist x, ← sub_mul]
  apply rr_mul_le_left

lemma dist_mul_left_le (x y z : R) : dist (x*y) (x*z) ≤ dist y z := by
  rw [← rr_sub_eq_dist, ← rr_sub_eq_dist y, ← mul_sub]
  apply rr_mul_le_right

lemma lipschitz_add : LipschitzWith (1 + 1) (fun p : R × R ↦ p.1 + p.2) := by
  refine LipschitzWith.uncurry (f := (· + ·)) ?_ ?_
  · exact fun z ↦ .of_dist_le_mul fun x y ↦ by
      rw [← rr_sub_eq_dist, add_sub_add_right_eq_sub, rr_sub_eq_dist]; simp
  · exact fun z ↦ .of_dist_le_mul fun x y ↦ by
      rw [← rr_sub_eq_dist, add_sub_add_left_eq_sub, rr_sub_eq_dist]; simp

lemma lipschitz_mul : LipschitzWith (1 + 1) (fun p : R × R ↦ p.1 * p.2) :=
  LipschitzWith.uncurry (f := (· * ·))
    (fun z ↦ .of_dist_le_mul fun x y ↦ by simpa using dist_mul_right_le x y z)
    (fun z ↦ .of_dist_le_mul fun x y ↦ by simpa using dist_mul_left_le z x y)

lemma topologicalRing : IsTopologicalRing R where
  continuous_add := lipschitz_add.continuous
  continuous_mul := lipschitz_mul.continuous
  continuous_neg := by
    refine LipschitzWith.continuous (K := 1) (.of_dist_le_mul fun x y ↦ ?_)
    rw [← rr_sub_eq_dist, neg_sub_neg, rr_sub_eq_dist, dist_comm]; simp

attribute [scoped instance] topologicalRing

instance subring (A : Subring R) : RankedRing A where
  rr_sub_eq_dist x y := rr_sub_eq_dist (x : R) y
  rr_mul_le_left x y := rr_mul_le_left (x : R) y
  rr_mul_le_right x y := rr_mul_le_right (x : R) y
  rr_add_of_orthogonal {x y} hx hy h h' :=
    rr_add_of_orthogonal (x := (x : R)) (y := (y : R))
      (congrArg Subtype.val hx) (congrArg Subtype.val hy)
      (congrArg Subtype.val h) (congrArg Subtype.val h')

end RankedRing

lemma rr_add_eq_rr_sub {x y : R}
    (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (h : x * y = 0) (h' : y * x = 0) :
    rr (x + y) = rr (x - y) := by
  have h1 : (x - y) * (x - y) = x + y := by
    rw [sub_mul, mul_sub, mul_sub, hx, hy, h, h']; abel
  have h2 : (x + y) * (x - y) = x - y := by
    rw [add_mul, mul_sub, mul_sub, hx, hy, h, h']; abel
  exact le_antisymm (h1 ▸ rr_mul_le_left _ _) ((congrArg rr h2).symm.trans_le
    (rr_mul_le_left _ _))

end Ranked

namespace Label

variable (L : Label R α) {s t : Set α}

lemma event_sdiff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s \ t) = L.event s - L.event s * L.event t := by
  rw [sdiff_eq, L.event_inter hs ht.compl, L.event_compl ht, mul_sub, mul_one]

lemma event_union (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s ∪ t) = L.event s + L.event t - L.event s * L.event t := by
  rw [← compl_compl (s ∪ t), compl_union, L.event_compl (hs.compl.inter ht.compl),
    L.event_inter hs.compl ht.compl, L.event_compl hs, L.event_compl ht,
    sub_mul, one_mul, mul_sub, mul_one]
  abel

lemma event_ortho (h : Disjoint s t) : L.event s * L.event t = 0 := by
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · rw [← L.event_inter hs ht, h.inter_eq, event_empty]
    · rw [L.event_nonmeas ht, mul_zero]
  · rw [L.event_nonmeas hs, zero_mul]

lemma event_union_disjoint (hs : MeasurableSet s) (ht : MeasurableSet t) (h : Disjoint s t) :
    L.event (s ∪ t) = L.event s + L.event t := by
  rw [L.event_union hs ht, L.event_ortho h, sub_zero]

lemma event_mul_of_subset (h : s ⊆ t) (ht : MeasurableSet t) :
    L.event s * L.event t = L.event s := by
  by_cases hs : MeasurableSet s
  · rw [← L.event_inter hs ht, inter_eq_left.mpr h]
  · rw [L.event_nonmeas hs, zero_mul]

lemma event_mul_of_subset' (h : s ⊆ t) (ht : MeasurableSet t) :
    L.event t * L.event s = L.event s :=
  (L.event_commute t s).eq.trans (L.event_mul_of_subset h ht)

lemma event_symmDiff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s ∆ t) = L.event (s \ t) + L.event (t \ s) :=
  L.event_union_disjoint (hs.diff ht) (ht.diff hs) (by exact disjoint_left.2 fun _ h h' ↦ h.2 h'.1)

lemma event_sub_event (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event s - L.event t = L.event (s \ t) - L.event (t \ s) := by
  rw [L.event_sdiff hs ht, L.event_sdiff ht hs, (L.event_commute s t).eq]; abel

lemma dist_event [RankedRing R] (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dist (L.event s) (L.event t) = L.law.real (s ∆ t) := by
  have hd : Disjoint (s \ t) (t \ s) := disjoint_left.2 fun _ h h' ↦ h.2 h'.1
  rw [← rr_sub_eq_dist, L.event_sub_event hs ht,
    L.law_real (hs.symmDiff ht), L.event_symmDiff hs ht,
    rr_add_eq_rr_sub (L.event_idem _) (L.event_idem _) (L.event_ortho hd) (L.event_ortho hd.symm)]

lemma event_eq_zero (hs : MeasurableSet s) : L.event s = 0 ↔ L.law s = 0 := by
  rw [L.law_apply hs, ENNReal.ofReal_eq_zero, (rr_nonneg _).ge_iff_eq', rr_eq_zero]

lemma event_mul_eq_left (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event s * L.event t = L.event s ↔ L.law (s \ t) = 0 := by
  rw [← L.event_eq_zero (hs.diff ht), L.event_sdiff hs ht, sub_eq_zero, eq_comm]

lemma event_eq_event (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event s = L.event t ↔ s =ᵐ[L.law] t := by
  rw [ae_eq_set, ← L.event_mul_eq_left hs ht, ← L.event_mul_eq_left ht hs]
  exact ⟨fun h ↦ by rw [h]; simp, fun h ↦
    h.1.symm.trans ((L.event_commute s t).eq.trans h.2)⟩

lemma event_eq_one (hs : MeasurableSet s) :
    L.event s = 1 ↔ ∀ᵐ x ∂L.law, x ∈ s := by
  rw [← L.event_univ, L.event_eq_event hs .univ, ae_eq_univ]
  rfl

lemma map_congr {f g : α → β} (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[L.law] g) : L.map f = L.map g := by
  ext s hs
  rw [L.event_map hf hs, L.event_map hg hs, L.event_eq_event (hf hs) (hg hs)]
  exact he.mono fun x h ↦ congrArg (fun y ↦ y ∈ s) h

lemma map_eq_map [MeasurableSpace.CountablySeparated β]
    {f g : α → β} (hf : Measurable f) (hg : Measurable g) :
    L.map f = L.map g ↔ f =ᵐ[L.law] g := by
  refine ⟨fun h ↦ .of_forall_separating_preimage MeasurableSet fun s hs ↦ ?_,
    L.map_congr hf hg⟩
  rw [← L.event_eq_event (hf hs) (hg hs), ← L.event_map hf hs, ← L.event_map hg hs, h]

lemma map_injective {f : α → β} (hf : MeasurableEmbedding f) :
    Function.Injective (fun L : Label R α ↦ L.map f) := by
  intro L M h
  change L.map f = M.map f at h
  ext s hs
  rw [← preimage_image_eq s hf.injective,
    ← L.event_map hf.measurable (hf.measurableSet_image' hs),
    ← M.event_map hf.measurable (hf.measurableSet_image' hs), h]

@[simp] lemma map_const (y : β) : L.map (fun _ ↦ y) = const R y := by
  ext s hs
  rw [L.event_map measurable_const hs, event_const _ hs]
  by_cases y ∈ s <;> simp [preimage, *]

lemma const_map {f : α → β} (hf : Measurable f) (x : α) :
    (const R x).map f = const R (f x) := by
  ext s hs
  rw [event_map _ hf hs, event_const _ hs, event_const _ (hf hs)]
  simp

lemma ae_map {f : α → β} (hf : Measurable f) : Tendsto f (ae L.law) (ae (L.map f).law) := by
  rw [L.law_map hf]
  exact fun s h ↦ ae_of_ae_map hf.aemeasurable (p := fun y ↦ y ∈ s) h

lemma ae_map_iff {f : α → β} (hf : Measurable f) {p : β → Prop}
    (hp : MeasurableSet {y | p y}) :
    (∀ᵐ y ∂(L.map f).law, p y) ↔ ∀ᵐ x ∂L.law, p (f x) := by
  rw [L.law_map hf, MeasureTheory.ae_map_iff hf.aemeasurable hp]

lemma commutes_const (x : β) : L.Commutes (const R x) :=
  mkCommutes fun s t _ ht ↦ by
    rw [event_const _ ht]
    split
    · exact .one_right _
    · exact .zero_right _

section Prob

lemma law_univ_pos [Nontrivial R] : 0 < L.law univ := by
  rw [law_univ]
  exact ENNReal.ofReal_pos.mpr rr_one_pos

lemma law_eq_zero [Subsingleton R] : L.law = 0 := by
  rw [← Measure.measure_univ_eq_zero, ← L.event_eq_zero .univ]
  exact Subsingleton.elim _ _

instance [Nontrivial R] : NeZero L.law :=
  ⟨mt Measure.measure_univ_eq_zero.mpr L.law_univ_pos.ne'⟩

lemma prob_apply (s) : L.prob s = L.law s / L.law univ := by
  rw [prob, Measure.smul_apply, smul_eq_mul, mul_comm, div_eq_mul_inv]

lemma prob_real (s) : L.prob.real s = L.law.real s / rr (1 : R) := by
  rw [Measure.real, prob_apply, ENNReal.toReal_div, ← Measure.real,
    ← Measure.real, law_real_univ]

instance [Nontrivial R] : IsProbabilityMeasure L.prob where
  measure_univ := by
    rw [prob, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel L.law_univ_pos.ne' (measure_ne_top _ _)

lemma prob_eq_zero [Subsingleton R] : L.prob = 0 := by
  rw [prob, law_eq_zero, smul_zero]

instance : IsZeroOrProbabilityMeasure L.prob := by
  rcases subsingleton_or_nontrivial R with _|_
  · rw [prob_eq_zero]
    infer_instance
  · infer_instance

lemma smul_prob : L.law univ • L.prob = L.law := by
  rcases subsingleton_or_nontrivial R with _|_
  · rw [prob_eq_zero, smul_zero, law_eq_zero]
  · rw [prob, smul_smul, ENNReal.mul_inv_cancel L.law_univ_pos.ne' (measure_ne_top _ _), one_smul]

lemma ae_prob : ae L.prob = ae L.law := by
  ext s
  rw [mem_ae_iff, mem_ae_iff, prob, Measure.smul_apply, smul_eq_mul, mul_eq_zero,
    ENNReal.inv_eq_zero, or_iff_right (measure_ne_top _ _)]

lemma prob_map {f : α → β} (hf : Measurable f) :
    (L.map f).prob = L.prob.map f := by
  rw [prob, prob, law_univ, law_univ, L.law_map hf, Measure.map_smul _ hf.aemeasurable]

end Prob

end Label
end OAI.NumberTheory.BSD.RADCOM
