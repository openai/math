module

public import OAI.NumberTheory.Langlands.MeasureDefs
public import OAI.NumberTheory.Langlands.BandGrid
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Mass and exponential cost

Totals (counting labels). Measures are usual Lebesgue in the real coordinate.
Includes exact formulas for a single strip.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Real

variable {α G H ι : Type*}

lemma IsGrid.measurable [MeasurableSpace α] {C} {f : ℝ → α} (hf : IsGrid C f) :
    Measurable f := by
  let g (s : ℝ) (c : ↥C) : ℕ := if c.1 ≤ s then 1 else 0
  have hg : Measurable g := Measurable.of_eval (fun _ =>
    Measurable.ite measurableSet_Ici measurable_const measurable_const)
  have h : Function.FactorsThrough f g := by
    intro s t hst
    apply hf
    intro c hc
    have := congrFun hst ⟨c, hc⟩
    by_cases hs : c ≤ s <;> by_cases ht : c ≤ t <;> simp [g, hs, ht] at this ⊢
  have he : f = Function.extend g f (fun _ => f 0) ∘ g :=
    (funext (h.extend_apply _)).symm
  rw [he]
  exact (measurable_of_countable _).comp hg

namespace CompactStep

lemma measurable [MeasurableSpace α] {z} {f : ℝ → α} (hf : CompactStep z f) : Measurable f := by
  obtain ⟨_, h⟩ := hf.exists_grid
  exact h.measurable

lemma integrable_mul {f g : ℝ → ℝ} (hf : CompactStep 0 f) (hg : Continuous g) :
    Integrable (fun s => f s * g s) := by
  obtain ⟨a, ha⟩ := hf.left
  obtain ⟨b, hb⟩ := hf.right
  obtain ⟨c, hc⟩ := (hf.finite_range.image norm).bddAbove
  have hi : Integrable g (volume.restrict (Set.Icc a b)) := hg.integrableOn_Icc
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero
    (hi.bdd_mul hf.measurable.aestronglyMeasurable (Filter.Eventually.of_forall
      (fun s => hc ⟨_, ⟨s, rfl⟩, rfl⟩)))
  intro s hs
  by_cases has : a ≤ s
  · rw [hb s (not_le.mp (fun h => hs ⟨has, h⟩)).le, zero_mul]
  · rw [ha s (not_le.mp has), zero_mul]

lemma integrable {f : ℝ → ℝ} (hf : CompactStep 0 f) : Integrable f := by
  simpa using hf.integrable_mul (show Continuous (fun _ => 1) from continuous_const)

end CompactStep

namespace StepProfile

variable (x y : StepProfile G)

lemma measurable (g : G) : Measurable (fun s => x s g) :=
  (x.compactStep_eval g).measurable

lemma integrable (g : G) : Integrable (fun s => x s g) :=
  (x.compactStep_eval g).integrable

lemma integrable_exp (g : G) : Integrable (fun s => x s g * exp s) :=
  (x.compactStep_eval g).integrable_mul continuous_exp

@[simp] lemma mass_zero : (0 : StepProfile G).mass = 0 := by simp [mass]
@[simp] lemma cost_zero : (0 : StepProfile G).cost = 0 := by simp [cost]

lemma mass_nonneg : 0 ≤ x.mass :=
  tsum_nonneg fun _ => integral_nonneg fun _ => x.nonneg ..

lemma cost_nonneg : 0 ≤ x.cost :=
  tsum_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (x.nonneg ..) (exp_pos _).le

lemma mass_scale (t) : (x.scale t).mass = max t 0 * x.mass := by
  simp [mass, integral_const_mul, tsum_mul_left]

lemma cost_scale (t) : (x.scale t).cost = max t 0 * x.cost := by
  simp [cost, mul_assoc, integral_const_mul, tsum_mul_left]

@[simp] lemma mass_shift (t) (e : G ≃ H) : (x.shift t e).mass = x.mass := by
  unfold mass
  rw [← e.tsum_eq]
  apply tsum_congr
  intro g
  simp only [shift_apply, Equiv.symm_apply_apply]
  exact integral_sub_right_eq_self (fun s => x s g) _

lemma cost_shift (t) (e : G ≃ H) : (x.shift t e).cost = x.cost * exp t := by
  unfold cost
  rw [← e.tsum_eq, ← tsum_mul_right]
  apply tsum_congr
  intro g
  rw [← integral_sub_right_eq_self (μ := volume) (fun s => x s g * exp s) t,
    ← integral_mul_const]
  simp [mul_assoc, ← exp_add]

lemma mass_eq_sum [Fintype G] : x.mass = ∑ g, ∫ s, x s g := tsum_fintype _
lemma cost_eq_sum [Fintype G] : x.cost = ∑ g, ∫ s, x s g * exp s := tsum_fintype _

variable [Finite G]

@[simp] lemma mass_add : (x + y).mass = x.mass + y.mass := by
  cases nonempty_fintype G
  simp [mass_eq_sum, integral_add (x.integrable _) (y.integrable _), Finset.sum_add_distrib]

@[simp] lemma cost_add : (x + y).cost = x.cost + y.cost := by
  cases nonempty_fintype G
  simp [cost_eq_sum, add_mul, integral_add (x.integrable_exp _) (y.integrable_exp _),
    Finset.sum_add_distrib]

@[simp] lemma mass_sum (S : Finset ι) (f : ι → StepProfile G) :
    (∑ i ∈ S, f i).mass = ∑ i ∈ S, (f i).mass := by
  classical
  induction S using Finset.induction_on <;> simp [*]

@[simp] lemma cost_sum (S : Finset ι) (f : ι → StepProfile G) :
    (∑ i ∈ S, f i).cost = ∑ i ∈ S, (f i).cost := by
  classical
  induction S using Finset.induction_on <;> simp [*]

lemma mass_sup_add_inf : (x ⊔ y).mass + (x ⊓ y).mass = x.mass + y.mass := by
  rw [← mass_add, sup_add_inf, mass_add]

lemma cost_sup_add_inf : (x ⊔ y).cost + (x ⊓ y).cost = x.cost + y.cost := by
  rw [← cost_add, sup_add_inf, cost_add]

lemma mass_sup_le : (x ⊔ y).mass ≤ x.mass + y.mass :=
  (le_add_of_nonneg_right (mass_nonneg _)).trans_eq (mass_sup_add_inf x y)

lemma cost_sup_le : (x ⊔ y).cost ≤ x.cost + y.cost :=
  (le_add_of_nonneg_right (cost_nonneg _)).trans_eq (cost_sup_add_inf x y)

variable {x y}

lemma mass_sup (h : Disjoint x y) : (x ⊔ y).mass = x.mass + y.mass := by
  rw [sup_eq_add h, mass_add]

lemma cost_sup (h : Disjoint x y) : (x ⊔ y).cost = x.cost + y.cost := by
  rw [sup_eq_add h, cost_add]

lemma mass_mono (h : x ≤ y) : x.mass ≤ y.mass := by
  obtain ⟨z, rfl⟩ := exists_add_of_le h
  rw [mass_add]
  exact le_add_of_nonneg_right (mass_nonneg _)

lemma cost_mono (h : x ≤ y) : x.cost ≤ y.cost := by
  obtain ⟨z, rfl⟩ := exists_add_of_le h
  rw [cost_add]
  exact le_add_of_nonneg_right (cost_nonneg _)

lemma mass_finset_sup_le (S : Finset ι) (f : ι → StepProfile G) :
    (S.sup f).mass ≤ ∑ i ∈ S, (f i).mass := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bot_eq_zero]
  | @insert i S hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (mass_sup_le ..).trans (add_le_add le_rfl ih)

lemma cost_finset_sup_le (S : Finset ι) (f : ι → StepProfile G) :
    (S.sup f).cost ≤ ∑ i ∈ S, (f i).cost := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bot_eq_zero]
  | @insert i S hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (cost_sup_le ..).trans (add_le_add le_rfl ih)

lemma mass_finset_sup {S : Finset ι} {f : ι → StepProfile G} (h : (S : Set ι).PairwiseDisjoint f) :
    (S.sup f).mass = ∑ i ∈ S, (f i).mass := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bot_eq_zero]
  | @insert i S hi ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at h
    rw [Finset.sup_insert, Finset.sum_insert hi, mass_sup, ih h.1]
    rw [Finset.disjoint_sup_right]
    exact fun j hj => h.2 j hj (by rintro rfl; contradiction)

lemma cost_finset_sup {S : Finset ι} {f : ι → StepProfile G} (h : (S : Set ι).PairwiseDisjoint f) :
    (S.sup f).cost = ∑ i ∈ S, (f i).cost := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bot_eq_zero]
  | @insert i S hi ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at h
    rw [Finset.sup_insert, Finset.sum_insert hi, cost_sup, ih h.1]
    rw [Finset.disjoint_sup_right]
    exact fun j hj => h.2 j hj (by rintro rfl; contradiction)

lemma cost_le {a b} (h : x.support ≤ Band.Ico a b) :
    x.cost ≤ x.mass * exp b := by
  cases nonempty_fintype G
  rw [cost_eq_sum, mass_eq_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro g _
  rw [← integral_mul_const]
  apply integral_mono (x.integrable_exp g) ((x.integrable g).mul_const _)
  intro s
  by_cases hs : x s g = 0
  · simp [hs]
  · exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (h (x := (s, g)) hs).2.le) (x.nonneg ..)

lemma le_cost {a b} (h : x.support ≤ Band.Ico a b) :
    x.mass * exp a ≤ x.cost := by
  cases nonempty_fintype G
  rw [cost_eq_sum, mass_eq_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro g _
  rw [← integral_mul_const]
  apply integral_mono ((x.integrable g).mul_const _) (x.integrable_exp g)
  intro s
  by_cases hs : x s g = 0
  · simp [hs]
  · exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (h (x := (s, g)) hs).1) (x.nonneg ..)

end StepProfile

namespace Band

variable (J K : Band G)

@[simp] lemma mass_bot : (⊥ : Band G).mass = 0 := by simp [mass]
@[simp] lemma cost_bot : (⊥ : Band G).cost = 0 := by simp [cost]

lemma mass_nonneg : 0 ≤ J.mass := StepProfile.mass_nonneg _
lemma cost_nonneg : 0 ≤ J.cost := StepProfile.cost_nonneg _

@[simp] lemma mass_profile (w) : (J.profile w).mass = max w 0 * J.mass := by
  rw [profile_eq_scale, StepProfile.mass_scale]
  rfl

@[simp] lemma cost_profile (w) : (J.profile w).cost = max w 0 * J.cost := by
  rw [profile_eq_scale, StepProfile.cost_scale]
  rfl

@[simp] lemma mass_shift (t) (e : G ≃ H) : (J.shift t e).mass = J.mass :=
  (J.profile 1).mass_shift t e

lemma cost_shift (t) (e : G ≃ H) : (J.shift t e).cost = J.cost * exp t :=
  (J.profile 1).cost_shift t e

lemma measurableSet_fiber (g : G) : MeasurableSet (J.fiber g) := by
  have h : J.fiber g = {s | J.profile 1 s g = 1} := by ext; simp
  rw [h]
  exact measurableSet_eq_fun ((J.profile 1).measurable g) measurable_const

lemma mass_fiber : J.mass = ∑' g, volume.real (J.fiber g) := by
  classical
  unfold mass StepProfile.mass
  apply tsum_congr
  intro g
  have h : (fun s => J.profile 1 s g) = (J.fiber g).indicator (fun _ => 1) := by
    ext
    simp [Set.indicator]
  rw [h, integral_indicator (J.measurableSet_fiber g)]
  simp

lemma cost_fiber : J.cost = ∑' g, ∫ s in J.fiber g, exp s := by
  classical
  unfold cost StepProfile.cost
  apply tsum_congr
  intro g
  have h : (fun s => J.profile 1 s g * exp s) = (J.fiber g).indicator exp := by
    ext
    simp [Set.indicator]
  rw [h, integral_indicator (J.measurableSet_fiber g)]

@[simp] lemma fiber_one (g : G) (a b) : (one g a b).fiber g = Set.Ico a b := by ext; simp

@[simp] lemma mass_one (g : G) (a b) : (one g a b).mass = max (b - a) 0 := by
  rw [mass_fiber, tsum_eq_single g]
  · simp
  · intro g' hg'
    simp [fiber, hg']

private lemma moment_Ico (a b : ℝ) :
    (∫ s in Set.Ico a b, exp s) = max (exp b - exp a) 0 := by
  rcases le_total a b with h|h
  · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h, integral_exp,
      max_eq_left (sub_nonneg.mpr (exp_le_exp.mpr h))]
  · rw [Set.Ico_eq_empty_of_le h, max_eq_right (sub_nonpos.mpr (exp_le_exp.mpr h))]
    simp

@[simp] lemma cost_one (g : G) (a b) : (one g a b).cost = max (exp b - exp a) 0 := by
  rw [cost_fiber, tsum_eq_single g]
  · rw [fiber_one, moment_Ico]
  · intro g' hg'
    simp [fiber, hg']

@[simp] lemma fiber_Ico (g : G) (a b) : (Ico a b).fiber g = Set.Ico a b := rfl

variable [Finite G]

@[simp] lemma mass_Ico (a b) : (Ico a b : Band G).mass = Nat.card G * max (b - a) 0 := by
  cases nonempty_fintype G
  simp [mass_fiber, tsum_fintype, Nat.card_eq_fintype_card]

@[simp] lemma cost_Ico (a b) :
    (Ico a b : Band G).cost = Nat.card G * max (exp b - exp a) 0 := by
  cases nonempty_fintype G
  simp [cost_fiber, moment_Ico, tsum_fintype, Nat.card_eq_fintype_card]

lemma mass_sup_add_inf : (J ⊔ K).mass + (J ⊓ K).mass = J.mass + K.mass := by
  rw [mass, mass, profile_sup, profile_inf, StepProfile.mass_sup_add_inf]; rfl

lemma cost_sup_add_inf : (J ⊔ K).cost + (J ⊓ K).cost = J.cost + K.cost := by
  rw [cost, cost, profile_sup, profile_inf, StepProfile.cost_sup_add_inf]; rfl

lemma mass_sup_le : (J ⊔ K).mass ≤ J.mass + K.mass :=
  (le_add_of_nonneg_right (mass_nonneg _)).trans_eq (mass_sup_add_inf J K)

lemma cost_sup_le : (J ⊔ K).cost ≤ J.cost + K.cost :=
  (le_add_of_nonneg_right (cost_nonneg _)).trans_eq (cost_sup_add_inf J K)

lemma mass_finset_sup_le (S : Finset ι) (f : ι → Band G) :
    (S.sup f).mass ≤ ∑ i ∈ S, (f i).mass := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (mass_sup_le ..).trans (add_le_add le_rfl ih)

lemma cost_finset_sup_le (S : Finset ι) (f : ι → Band G) :
    (S.sup f).cost ≤ ∑ i ∈ S, (f i).cost := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (cost_sup_le ..).trans (add_le_add le_rfl ih)

variable {J K}

lemma mass_sup (h : Disjoint J K) : (J ⊔ K).mass = J.mass + K.mass := by
  simpa [h.eq_bot] using mass_sup_add_inf J K

lemma cost_sup (h : Disjoint J K) : (J ⊔ K).cost = J.cost + K.cost := by
  simpa [h.eq_bot] using cost_sup_add_inf J K

lemma mass_finset_sup {S : Finset ι} {f : ι → Band G} (h : (S : Set ι).PairwiseDisjoint f) :
    (S.sup f).mass = ∑ i ∈ S, (f i).mass := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at h
    rw [Finset.sup_insert, Finset.sum_insert hi, mass_sup, ih h.1]
    rw [Finset.disjoint_sup_right]
    exact fun j hj => h.2 j hj (by rintro rfl; contradiction)

lemma cost_finset_sup {S : Finset ι} {f : ι → Band G} (h : (S : Set ι).PairwiseDisjoint f) :
    (S.sup f).cost = ∑ i ∈ S, (f i).cost := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at h
    rw [Finset.sup_insert, Finset.sum_insert hi, cost_sup, ih h.1]
    rw [Finset.disjoint_sup_right]
    exact fun j hj => h.2 j hj (by rintro rfl; contradiction)

lemma mass_mono (h : J ≤ K) : J.mass ≤ K.mass :=
  StepProfile.mass_mono (profile_mono h le_rfl)

lemma cost_mono (h : J ≤ K) : J.cost ≤ K.cost :=
  StepProfile.cost_mono (profile_mono h le_rfl)

lemma mass_le_span (J : Band G) : J.mass ≤ Nat.card G * J.span := by
  have h := mass_mono J.le_hull
  rwa [mass_Ico, ← span, max_eq_left J.span_nonneg] at h

lemma cost_le {a b} (h : J ≤ Ico a b) : J.cost ≤ J.mass * exp b :=
  StepProfile.cost_le ((support_profile_le ..).trans h)

lemma le_cost {a b} (h : J ≤ Ico a b) : J.mass * exp a ≤ J.cost :=
  StepProfile.le_cost ((support_profile_le ..).trans h)

end Band

namespace StepProfile

variable [Finite G] {x y : StepProfile G}

lemma mass_pos (h : x ≠ 0) : 0 < x.mass := by
  obtain ⟨s, g, hs⟩ := Band.exists_mem (mt support_eq_bot.mp h)
  have hp := mem_support_iff_pos.mp hs
  obtain ⟨t, hst, ht⟩ := (x.compactStep_eval g).exists_right s
  have hle : (Band.one g s t).profile (x s g) ≤ x := by
    rw [le_iff]
    intro u g'
    rw [Band.profile_apply, max_eq_left hp.le]
    split
    · next h =>
        obtain ⟨hu, rfl⟩ := Band.mem_one.mp h
        exact (ht _ hu).ge
    · exact x.nonneg ..
  refine lt_of_lt_of_le ?_ (mass_mono hle)
  rw [Band.mass_profile, Band.mass_one]
  exact mul_pos (lt_max_of_lt_left hp) (lt_max_of_lt_left (sub_pos.mpr hst))

lemma cost_pos (h : x ≠ 0) : 0 < x.cost :=
  (mul_pos (mass_pos h) (exp_pos _)).trans_le (le_cost x.support.le_hull)

lemma mass_strictMono : StrictMono (mass (G := G)) := by
  intro x y h
  obtain ⟨z, rfl⟩ := exists_add_of_le h.le
  rw [mass_add]
  exact lt_add_of_pos_right _ (mass_pos (by rintro rfl; simp at h))

lemma cost_strictMono : StrictMono (cost (G := G)) := by
  intro x y h
  obtain ⟨z, rfl⟩ := exists_add_of_le h.le
  rw [cost_add]
  exact lt_add_of_pos_right _ (cost_pos (by rintro rfl; simp at h))

end StepProfile

namespace Band

lemma strictMono_profile {w : ℝ} (h : 0 < w) :
    StrictMono (fun J : Band G => J.profile w) := by
  intro J K hJK
  refine (profile_mono hJK.le le_rfl).lt_of_ne ?_
  intro he
  apply hJK.ne
  rw [← support_profile J h, ← support_profile K h, he]

variable [Finite G] {J : Band G}

lemma mass_strictMono : StrictMono (mass (G := G)) :=
  StepProfile.mass_strictMono.comp (strictMono_profile zero_lt_one)

lemma cost_strictMono : StrictMono (cost (G := G)) :=
  StepProfile.cost_strictMono.comp (strictMono_profile zero_lt_one)

lemma mass_pos (h : J ≠ ⊥) : 0 < J.mass := mass_bot ▸ mass_strictMono (bot_lt_iff_ne_bot.mpr h)
lemma cost_pos (h : J ≠ ⊥) : 0 < J.cost := cost_bot ▸ cost_strictMono (bot_lt_iff_ne_bot.mpr h)

end Band
end OAI.NumberTheory.Langlands
