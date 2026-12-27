module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Right-step representatives and Abel integration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open MeasureTheory Filter
open scoped Topology

variable {ι : Type}

/-- Locally finite positive times (arbitrary multiplicity, finite on bounded intervals). -/
structure Ladder (u : ι → ℝ) : Prop where
  pos (i) : 0 < u i
  finite (b : ℝ) : {i | u i ≤ b}.Finite

def front (u c : ι → ℝ) (y : ℝ) : ℝ :=
  ∑ᶠ i, if u i ≤ y then c i else 0

namespace Ladder

variable {u : ι → ℝ} (g : Ladder u) (c : ι → ℝ) {a b y : ℝ}

include g

def top (b : ℝ) := (g.finite b).toFinset

lemma mem_top {i} : i ∈ g.top b ↔ u i ≤ b := by simp [top]

lemma countable : Countable ι := by
  have e : Set.univ ⊆ ⋃ n : ℕ, {i | u i ≤ n} :=
    fun i _ => Set.mem_iUnion.mpr ⟨⌈u i⌉₊,Nat.le_ceil (u i)⟩
  exact Set.countable_univ_iff.mp
    ((Set.countable_iUnion (fun n : ℕ => (g.finite n).countable)).mono e)

lemma front_top (hy : y ≤ b) :
    front u c y = ∑ i ∈ g.top b, if u i ≤ y then c i else 0 := by
  refine finsum_eq_sum_of_support_subset _ (fun i hi => g.mem_top.mpr ?_)
  by_cases e : u i ≤ y
  · exact e.trans hy
  · exact absurd (_root_.ite_eq_right e) hi

lemma front_self (b : ℝ) : front u c b = ∑ i ∈ g.top b, c i :=
  (g.front_top c le_rfl).trans (Finset.sum_congr rfl (fun _ hi => _root_.ite_eq_left (g.mem_top.mp hi)))

lemma front_sum (y : ℝ) : HasSum (fun i => if u i ≤ y then c i else 0) (front u c y) := by
  rw [g.front_top c le_rfl]
  exact hasSum_sum_of_ne_finset_zero (fun _ hi => _root_.ite_eq_right (mt g.mem_top.mpr hi))

lemma measurable_front : Measurable (front u c) := by
  have := g.countable
  rw [show front u c = fun y => ∑' i, if u i ≤ y then c i else 0
    from funext fun _ => (g.front_sum ..).tsum_eq.symm]
  exact Measurable.tsum (fun _ => .ite measurableSet_Ici measurable_const measurable_const)

lemma bounded_front (b : ℝ) : ∃ C : ℝ, ∀ y ≤ b, ‖front u c y‖ ≤ C := by
  refine ⟨∑ i ∈ g.top b, ‖c i‖, ?_⟩
  intro y hy
  rw [g.front_top c hy]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum (fun _ _ => by split_ifs <;> simp))

lemma int_front (hab : a ≤ b) : IntervalIntegrable (front u c) volume a b := by
  obtain ⟨C,hC⟩ := g.bounded_front c b
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact .of_bound isCompact_Icc.measure_lt_top (g.measurable_front c).aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Icc).mono fun y hy => hC _ hy.2)

lemma jump (y : ℝ) :
    ∀ᶠ z in 𝓝 y, front u c z - front u c y =
      if y ≤ z then 0 else -(∑ i ∈ (g.top (y+1)).filter (fun i => u i = y), c i) := by
  have s i : ∀ᶠ z in 𝓝 y, u i ≠ y → (u i ≤ z ↔ u i ≤ y) := by
    rcases lt_trichotomy (u i) y with lt|eq|gt
    · filter_upwards [le_mem_nhds lt] with z hz using fun _ => iff_of_true hz lt.le
    · exact .of_forall fun _ h => (h eq).elim
    · filter_upwards [gt_mem_nhds gt] with z hz using fun _ => iff_of_false hz.not_ge gt.not_ge
  have p : y < y+1 := by linarith
  filter_upwards [ge_mem_nhds p,
    (g.top (y+1)).eventually_all.mpr (fun i _ => s i)] with z hz e
  rw [g.front_top c hz, g.front_top c p.le]
  split_ifs with h
  · rw [sub_eq_zero]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    by_cases t : u i = y
    · simp [t,h]
    · simp [e i hi t]
  · rw [Finset.sum_filter, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    by_cases t : u i = y
    · simp [t,h]
    · simp [t,e i hi t]

open Set

lemma abel (hab : a ≤ b) {φ φ' : ℝ → ℝ}
    (d : ∀ y ∈ uIcc a b, HasDerivAt φ (φ' y) y)
    (cont : ContinuousOn φ' (uIcc a b)) :
    (∫ y in a..b, front u c y * φ' y) =
      front u c b * φ b - front u c a * φ a -
        (front u (fun i => c i * φ (u i)) b - front u (fun i => c i * φ (u i)) a) := by
  let f i := (Ici (u i)).indicator (fun y => c i * φ' y)
  have j : IntegrableOn φ' (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp cont.intervalIntegrable
  have h : EqOn (fun y => front u c y * φ' y) (fun y => ∑ i ∈ g.top b, f i y) (Icc a b) := by
    intro y hy
    dsimp only
    rw [g.front_top c hy.2, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases e : u i ≤ y <;> simp [f, e]
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Icc h, integral_finsetSum _
      (fun i _ => (j.integrable.const_mul (c i)).indicator measurableSet_Ici),
    g.front_self c b, g.front_top c hab, g.front_self _ b, g.front_top _ hab,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hb := g.mem_top.mp hi
  have set : Icc a b ∩ Ici (u i) = Icc (max a (u i)) b := by
    ext; simp; tauto
  have le := max_le hab hb
  have sub : uIcc (max a (u i)) b ⊆ uIcc a b := by
    rw [uIcc_of_le le, uIcc_of_le hab]
    exact Icc_subset_Icc_left (le_max_left ..)
  rw [setIntegral_indicator measurableSet_Ici, set, integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => d y (sub hy))
      (cont.mono sub).intervalIntegrable]
  split_ifs with k
  · rw [max_eq_left k]; ring
  · rw [max_eq_right (le_of_not_ge k)]; ring

lemma abel_test (hab : a ≤ b) {φ φ' : ℝ → ℝ}
    (d : ∀ y ∈ uIcc a b, HasDerivAt φ (φ' y) y)
    (cont : ContinuousOn φ' (uIcc a b)) (hs : Function.support φ ⊆ Ioo a b) :
    (∫ y in a..b, front u c y * φ' y) = -(∑ᶠ i, c i * φ (u i)) := by
  have l y (hy : y ≤ a) : φ y = 0 := by
    by_contra h
    exact (hs h).1.not_ge hy
  have r y (hy : b ≤ y) : φ y = 0 := by
    by_contra h
    exact (hs h).2.not_ge hy
  have z : front u (fun i => c i * φ (u i)) a = 0 := by
    rw [g.front_self]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [l _ (g.mem_top.mp hi), mul_zero]
  rw [g.abel c hab d cont,l a le_rfl,r b le_rfl,z,mul_zero,mul_zero,sub_zero,sub_zero,zero_sub]
  unfold front
  refine congrArg Neg.neg (finsum_congr (fun i => ?_))
  split_ifs with e
  · rfl
  · rw [r _ (le_of_not_ge e),mul_zero]

end Ladder

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
