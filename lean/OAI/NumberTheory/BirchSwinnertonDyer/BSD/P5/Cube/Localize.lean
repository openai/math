module

public import Mathlib.Analysis.BoxIntegral.Box.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Function MeasureTheory BoxIntegral
open scoped Topology ENNReal
namespace BSD.P5.Cube
noncomputable section

variable {ι : Type*} {I L R : Box ι}

/-- Rectangle cut along one coordinate. -/
structure Cut (i : ι) (I L R : Box ι) : Prop where
  lo : L.lower = I.lower
  hi : R.upper = I.upper
  left {j} : j ≠ i → L.upper j = I.upper j
  right {j} : j ≠ i → R.lower j = I.lower j
  cut : L.upper i = R.lower i


namespace Cut
variable {i : ι}

lemma le_left (h : Cut i I L R) : L ≤ I := by
  refine Box.le_iff_bounds.mpr ⟨h.lo.ge, fun j => ?_⟩
  rcases eq_or_ne j i with rfl|ne
  · rw [h.cut, ←h.hi]; exact R.lower_le_upper _
  exact (h.left ne).le

lemma le_right (h : Cut i I L R) : R ≤ I := by
  refine Box.le_iff_bounds.mpr ⟨fun j => ?_,h.hi.le⟩
  rcases eq_or_ne j i with rfl|ne
  · rw [←h.cut, ←h.lo]; exact L.lower_le_upper _
  exact (h.right ne).ge

lemma union (h : Cut i I L R) : (L : Set (ι → ℝ)) ∪ R = I := by
  refine Set.Subset.antisymm (union_subset h.le_left h.le_right) (fun x hx => ?_)
  rcases le_or_gt (x i) (L.upper i) with h'|h'
  · refine Or.inl fun j => ⟨by rw [h.lo]; exact (hx j).1, ?_⟩
    rcases eq_or_ne j i with rfl|ne
    · exact h'
    rw [h.left ne]; exact (hx j).2
  refine Or.inr fun j => ⟨?_, by rw [h.hi]; exact (hx j).2⟩
  rcases eq_or_ne j i with rfl|ne
  · rw [←h.cut]; exact h'
  rw [h.right ne]; exact (hx j).1

lemma disjoint (h : Cut i I L R) : Disjoint (L : Set (ι → ℝ)) R :=
  Set.disjoint_left.mpr fun _ hl hr => not_lt_of_ge (hl i).2 (by rw [h.cut]; exact (hr i).1)

lemma exists_cut (i : ι) (I : Box ι) (x : ℝ) (lo : I.lower i < x) (hi : x < I.upper i) :
    ∃ L R, Cut i I L R ∧ L.upper i = x := by
  classical
  let L : Box ι := ⟨I.lower, update I.upper i x, fun j => by
    rcases eq_or_ne j i with rfl|ne
    · simpa
    simp [ne]⟩
  let R : Box ι := ⟨update I.lower i x, I.upper, fun j => by
    rcases eq_or_ne j i with rfl|ne
    · simpa
    simp [ne]⟩
  exact ⟨L,R,⟨rfl,rfl,fun ne => update_of_ne ne .., fun ne => update_of_ne ne ..,
    by simp [L,R]⟩, by simp [L]⟩

end Cut

def side (J : Box ι) (i : ι) := J.upper i - J.lower i
lemma side_pos (J : Box ι) (i : ι) : 0 < side J i := sub_pos.mpr (J.lower_lt_upper i)
lemma side_mono {J : Box ι} (le : J ≤ I) (i) : side J i ≤ side I i :=
  sub_le_sub (Box.monotone_upper le i) (Box.antitone_lower le i)

variable [Fintype ι]

lemma bisect {p : Box ι → Prop} (I : Box ι)
    (step : ∀ {i J L R}, J ≤ I → Cut i J L R → p L → p R → p J)
    (small : ∀ x ∈ Box.Icc I, ∃ s ∈ 𝓝 x, ∀ J ≤ I, Box.Icc J ⊆ s → p J) :
    p I := by
  choose s hs k using fun x : Box.Icc I => small x x.2
  obtain ⟨d,hd,H⟩ := lebesgue_number_lemma_of_metric I.isCompact_Icc
    (fun x => @isOpen_interior _ _ (s x))
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hs ⟨x,hx⟩)⟩)
  by_contra hn
  let len (J : Box ι) := ∑ i, side J i
  let A := len '' {J | J ≤ I ∧ ¬p J}
  have ne : A.Nonempty := ⟨_,I,⟨le_rfl,hn⟩,rfl⟩
  have bdd : BddBelow A := by
    use 0
    rintro _ ⟨J,_,rfl⟩
    exact Finset.sum_nonneg fun _ _ => (side_pos ..).le
  obtain ⟨_,⟨J,⟨le,bad⟩,rfl⟩,lt⟩ := exists_lt_of_csInf_lt ne
    (lt_add_of_pos_right (sInf A) (half_pos hd))
  apply bad
  by_cases tiny : ∀ i, side J i < d
  · obtain ⟨x,hx⟩ := H _ (Box.Icc.monotone le J.lower_mem_Icc)
    refine k x J le (fun y hy => interior_subset (hx ((dist_pi_lt_iff hd).mpr ?_)))
    intro i
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hy.1 i))]
    exact lt_of_le_of_lt (sub_le_sub_right (hy.2 i) _) (tiny i)
  push Not at tiny
  obtain ⟨i,hi⟩ := tiny
  obtain ⟨L,R,c,mid⟩ := Cut.exists_cut i J ((J.lower i+J.upper i)/2)
    (by linarith [J.lower_lt_upper i]) (by linarith [J.lower_lt_upper i])
  have half (B : Box ι) (b : B ≤ J) (z : side B i = side J i / 2) : p B := by
    by_contra hb
    have q : side J i - side B i ≤ len J - len B := by
      unfold len
      rw [←Finset.sum_sub_distrib]
      exact Finset.single_le_sum (fun j _ => sub_nonneg.mpr (side_mono b j)) (Finset.mem_univ i)
    have g : sInf A ≤ len B := csInf_le bdd ⟨B,⟨b.trans le,hb⟩,rfl⟩
    linarith
  exact step le c (half _ c.le_left (by unfold side; rw [c.lo,mid]; ring))
    (half _ c.le_right (by unfold side; rw [c.hi,←c.cut,mid]; ring))

lemma measurableBox (I : Box ι) : MeasurableSet (I : Set (ι → ℝ)) := by
  rw [I.coe_eq_pi]
  exact (measurableSet_pi (to_countable univ)).mpr (.inl fun _ _ => measurableSet_Ioc)

lemma finiteBox (I : Box ι) : volume I.toSet ≠ ∞ :=
  I.isBounded.measure_lt_top.ne

lemma volumeBox (I : Box ι) : volume.real I.toSet = ∏ i, side I i := by
  rw [measureReal_def, I.coe_eq_pi, Real.volume_pi_Ioc, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (side_pos I i).le

lemma Cut.volume_inter {i} (h : Cut i I L R) (s : Set (ι → ℝ)) :
    volume.real (s ∩ I) = volume.real (s ∩ L) + volume.real (s ∩ R) := by
  have e : I.toSet \ L = R := by rw [← h.union]; exact union_sdiff_cancel_left h.disjoint.inter_eq.le
  rw [←measureReal_inter_add_sdiff (measurableBox L)
      (measure_ne_top_of_subset inter_subset_right (finiteBox I)),
    inter_assoc, inter_eq_self_of_subset_right (Box.coe_subset_coe.mpr h.le_left), inter_sdiff_assoc, e]


/-- Localization principle. To bound a subadditive defect with crude upper bound
a nonnegative constant times volume of the box, it suffices to bound it by zero in
a neighborhood of almost every point. -/
lemma localize {f : Box ι → ℝ} {C : ℝ} (I : Box ι) (hC : 0 ≤ C)
    (add : ∀ {i J L R}, J ≤ I → Cut i J L R → f J ≤ f L + f R)
    (bound : ∀ J ≤ I, f J ≤ C * volume.real J.toSet)
    (loc : ∀ᵐ x ∂volume, ∃ s ∈ 𝓝 x, ∀ J ≤ I, Box.Icc J ⊆ s → f J ≤ 0) :
    f I ≤ 0 := by
  refine le_of_forall_pos_lt_add fun ε he => ?_
  obtain ⟨U,hu,op,vol⟩ := Set.exists_isOpen_lt_of_lt (μ := volume)
    _ (ENNReal.ofReal (ε/(C+1)))
    ((ae_iff.mp loc).trans_lt (ENNReal.ofReal_pos.mpr (by positivity)))
  have h : f I ≤ C * volume.real (U ∩ I) := by
    refine bisect (p:=fun J => f J ≤ C * volume.real (U ∩ J)) I ?_ ?_
    · intro i J L R le c h k
      rw [c.volume_inter,mul_add]
      exact (add le c).trans (add_le_add h k)
    intro x _
    by_cases hx : x ∈ U
    · refine ⟨U,op.mem_nhds hx, fun J le sub => ?_⟩
      rw [inter_eq_self_of_subset_right (Box.coe_subset_Icc.trans sub)]
      exact bound J le
    have good := mt (@hu x) hx
    simp only [_root_.Set.mem_ofPred_eq, not_not] at good
    obtain ⟨s,hs,g⟩ := good
    exact ⟨s,hs,fun J le sub => (g J le sub).trans (by positivity)⟩
  rw [zero_add]
  have h' : volume.real (U ∩ I) < ε / (C+1) :=
    ENNReal.toReal_lt_of_lt_ofReal ((measure_mono inter_subset_left).trans_lt vol)
  rw [lt_div_iff₀ (by positivity)] at h'
  linarith [measureReal_nonneg (μ:=volume) (s:=U ∩ I)]


/-- Version bounding by volume of a subset. -/
lemma localize_support {f : Box ι → ℝ} {C : ℝ} (I : Box ι) (s : Set (ι → ℝ)) (hC : 0 ≤ C)
    (add : ∀ {i J L R}, J ≤ I → Cut i J L R → f J ≤ f L + f R)
    (bound : ∀ J ≤ I, f J ≤ C * volume.real J.toSet)
    (loc : ∀ᵐ x ∂volume, ∃ u ∈ 𝓝 x, ∀ J ≤ I, Box.Icc J ⊆ u → J.toSet ⊆ s ∨ f J ≤ 0) :
    f I ≤ C * volume.real (s ∩ I) := by
  refine sub_nonpos.mp (localize (f:=fun J => f J - C * volume.real (s ∩ J)) I hC ?_ ?_ ?_)
  · intro i J L R le c
    rw [c.volume_inter]
    linarith [add le c]
  · exact fun J le => (sub_le_self _ (by positivity)).trans (bound J le)
  filter_upwards [loc] with x hx
  obtain ⟨u,hu,g⟩ := hx
  refine ⟨u,hu,fun J le sub => sub_nonpos.mpr ?_⟩
  rcases g J le sub with incl|sm
  · rw [inter_eq_self_of_subset_right incl]
    exact bound J le
  exact sm.trans (by positivity)

/-- Standard unit box. -/
def unit (ι : Type*) : Box ι := ⟨0,1,fun _ => zero_lt_one⟩

omit [Fintype ι] in
@[simp] lemma side_unit (i : ι) : side (unit ι) i = 1 := sub_zero _

@[simp] lemma volume_unit : volume.real (unit ι).toSet = 1 := by simp [volumeBox]

def std : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure std where
  measure_univ := by simp [std]

/-- Probability measure on the unit box as subset of the full space. -/
def prob (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi (fun _ => std)

instance : IsProbabilityMeasure (prob ι) := by unfold prob; infer_instance

lemma prob_def : prob ι = volume.restrict (unit ι).toSet := by
  rw [volume_pi,(unit ι).coe_eq_pi, Measure.restrict_pi_pi]
  rfl

lemma prob_apply (s : Set (ι → ℝ)) : prob ι s = volume (s ∩ unit ι) := by
  rw [prob_def, Measure.restrict_apply' (measurableBox _)]

lemma prob_real (s : Set (ι → ℝ)) : (prob ι).real s = volume.real (s ∩ unit ι) := by
  rw [measureReal_def, prob_apply, measureReal_def]

end
end BSD.P5.Cube

end OAI.NumberTheory.BirchSwinnertonDyer
