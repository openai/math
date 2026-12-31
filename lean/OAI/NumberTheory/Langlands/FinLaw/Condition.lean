module

public import OAI.NumberTheory.Langlands.FinLaw.Map
import Mathlib.Algebra.BigOperators.Field

/-!
# Conditioning finite laws

No measurability or null-set representatives are needed. On conditioning
by an event of probability zero, we leave the law unchanged.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FinLaw

variable {α β γ : Type*} (p : FinLaw α)

section Events

variable {s t : Set α}

lemma prob_mono_of_mem (h : ∀ a ∈ p.support, a ∈ s → a ∈ t) : p.prob s ≤ p.prob t := by
  apply p.expect_mono
  intro a ha
  by_cases hs : a ∈ s
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (h a ha hs)]
  · rw [Set.indicator_of_notMem hs]
    by_cases ht : a ∈ t <;> simp [ht]

lemma prob_mono (h : s ⊆ t) : p.prob s ≤ p.prob t :=
  p.prob_mono_of_mem fun _ _ => @h _

lemma prob_congr (h : ∀ a ∈ p.support, a ∈ s ↔ a ∈ t) : p.prob s = p.prob t :=
  le_antisymm (p.prob_mono_of_mem fun a ha => (h a ha).mp)
    (p.prob_mono_of_mem fun a ha => (h a ha).mpr)

lemma mass_le_prob {x : α} (h : x ∈ s) : p x ≤ p.prob s := by
  rw [← p.prob_singleton]
  exact p.prob_mono (Set.singleton_subset_iff.mpr h)

lemma prob_compl (s : Set α) : p.prob sᶜ = 1 - p.prob s := by
  rw [eq_sub_iff_add_eq, prob_def, prob_def, ← expect_add]
  refine (p.expect_congr ?_).trans (p.expect_const 1)
  intro a _
  by_cases h : a ∈ s <;> simp [h]

end Events

lemma expect_lt_expect {f g} (h : ∀ a ∈ p.support, f a ≤ g a)
    (hs : ∃ a ∈ p.support, f a < g a) : p.expect f < p.expect g := by
  obtain ⟨a,ha,hl⟩ := hs
  exact Finset.sum_lt_sum (fun a ha => mul_le_mul_of_nonneg_left (h a ha) (p.nonneg a))
    ⟨a, ha, mul_lt_mul_of_pos_left hl (p.pos ha)⟩

lemma prob_lt_prob {s t : Set α} (h : ∀ a ∈ p.support, a ∈ s → a ∈ t)
    (hs : ∃ a ∈ p.support, a ∈ t ∧ a ∉ s) : p.prob s < p.prob t := by
  apply p.expect_lt_expect
  · intro a ha
    by_cases hm : a ∈ s
    · simp [hm, h a ha hm]
    · by_cases ht : a ∈ t <;> simp [hm, ht]
  · obtain ⟨a,ha,ht,hnot⟩ := hs
    exact ⟨a,ha,by simp [ht, hnot]⟩

section GivenEvent

open scoped Classical in
/-- Conditioning on an event. -/
def givenEvent (s : Set α) : FinLaw α :=
  if hs : 0 < p.prob s then
    ofSupport (fun x => s.indicator (⇑p) x / p.prob s) p.support
      (fun x => div_nonneg (by by_cases h : x ∈ s <;> simp [h, p.nonneg]) hs.le)
      (by
        have h : ∑ x ∈ p.support, s.indicator (⇑p) x = p.prob s := by
          simp only [Set.indicator, prob_eq_sum, Finset.sum_filter]
        rw [← Finset.sum_div, h, div_self hs.ne'])
      (by
        intro x hx
        by_cases h : x ∈ s <;> simp [h, p.eq_zero hx])
  else p

lemma givenEvent_apply {s : Set α} (hs : 0 < p.prob s) (x : α) :
    p.givenEvent s x = s.indicator (⇑p) x / p.prob s := by
  simp [givenEvent, hs]

lemma mem_support_givenEvent {s : Set α} (hs : 0 < p.prob s) (x : α) :
    x ∈ (p.givenEvent s).support ↔ x ∈ p.support ∧ x ∈ s := by
  rw [mem_support, givenEvent_apply p hs, div_pos_iff_of_pos_right hs, p.mem_support]
  by_cases h : x ∈ s <;> simp [h]

lemma support_givenEvent_subset (s : Set α) : (p.givenEvent s).support ⊆ p.support := by
  by_cases hs : 0 < p.prob s
  · exact fun x hx => ((p.mem_support_givenEvent hs x).mp hx).1
  · rw [givenEvent, dite_eq_right hs]

lemma mul_givenEvent (s : Set α) (x : α) :
    p.prob s * p.givenEvent s x = s.indicator (⇑p) x := by
  rcases (p.prob_nonneg s).eq_or_lt with hs|hs
  · rw [← hs, zero_mul]
    by_cases h : x ∈ s
    · rw [Set.indicator_of_mem h]
      exact le_antisymm (p.nonneg x) ((p.mass_le_prob h).trans_eq hs.symm)
    · rw [Set.indicator_of_notMem h]
  · rw [givenEvent_apply p hs, mul_div_cancel₀ _ hs.ne']

lemma mul_expect_givenEvent (s : Set α) (f : α → ℝ) :
    p.prob s * (p.givenEvent s).expect f = p.expect (s.indicator f) := by
  rw [expect_of_subset _ (p.support_givenEvent_subset _), expect_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, mul_givenEvent]
  by_cases h : x ∈ s <;> simp [h]

lemma mul_prob_givenEvent (s t : Set α) :
    p.prob s * (p.givenEvent s).prob t = p.prob (s ∩ t) := by
  rw [prob_def (p.givenEvent s), mul_expect_givenEvent, prob_def, Set.indicator_indicator]

end GivenEvent

section Given

/-- Conditional distribution, given an observation. -/
def given (Y : α → γ) (y : γ) : FinLaw α :=
  p.givenEvent {a | Y a = y}

lemma mem_support_given {Y : α → γ} {y} (hy : y ∈ (p.map Y).support) (a : α) :
    a ∈ (p.given Y y).support ↔ a ∈ p.support ∧ Y a = y := by
  rw [mem_support, map_apply] at hy
  exact p.mem_support_givenEvent hy a

lemma mul_given [DecidableEq γ] (Y : α → γ) (y) (a : α) :
    p.map Y y * p.given Y y a = if Y a = y then p a else 0 := by
  rw [given, map_apply, mul_givenEvent]
  by_cases h : Y a = y <;> simp [h]

lemma mul_map_given (X : α → β) (Y : α → γ) (x y) :
    p.map Y y * (p.given Y y).map X x = p.map (fun a => (X a, Y a)) (x,y) := by
  rw [given, map_apply, map_apply, mul_prob_givenEvent, map_apply]
  exact p.prob_congr fun _ _ => by simp [and_comm]

lemma map_given_self {Y : α → γ} {y} (hy : y ∈ (p.map Y).support) :
    (p.given Y y).map Y = single y :=
  (map_congr _ (Y := fun _ => y) (fun a ha => ((p.mem_support_given hy a).mp ha).2)).trans
    (map_const ..)

lemma bind_given (Y : α → γ) : (p.map Y).bind (p.given Y) = p := by
  classical
  ext a
  rw [bind_apply, expect_def]
  simp only [mul_given, Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h
    exact (p.eq_zero fun ha => h (p.map_mem _ ha)).symm

lemma expect_given (Y : α → γ) (f : γ → α → ℝ) :
    (p.map Y).expect (fun y => (p.given Y y).expect (f y)) =
      p.expect (fun a => f (Y a) a) := by
  conv_rhs => rw [← p.bind_given Y, expect_bind]
  exact expect_congr _ fun y hy => expect_congr _ fun a ha => by
    rw [((p.mem_support_given hy a).mp ha).2]

lemma bind_map_given (X : α → β) (Y : α → γ) :
    (p.map Y).bind (fun y => (p.given Y y).map X) = p.map X := by
  rw [← map_bind, bind_given]

lemma given_map (X : α → β) (Y : β → γ) (y : γ) :
    (p.map X).given Y y = (p.given (Y ∘ X) y).map X := by
  rcases (p.map (Y ∘ X)).nonneg y |>.eq_or_lt with hy|hy
  · have h₁ : ¬ 0 < p.prob {x | (Y ∘ X) x = y} := by
      rw [map_apply] at hy
      exact hy.ge.not_gt
    have h₂ : ¬ 0 < (p.map X).prob {x | Y x = y} := by
      rw [prob_map]; exact h₁
    simp only [given, givenEvent, dite_eq_right h₁, dite_eq_right h₂]
  · ext x
    apply mul_left_cancel₀ hy.ne'
    rw [mul_map_given, map_comp]
    simpa only [map_id, map_map] using! (p.map X).mul_map_given id Y x y

end Given

section Independent

variable {p} {X : α → β} {Y : α → γ}

lemma indep_iff :
    p.Indep X Y ↔ ∀ x y,
      p.map (fun a => (X a, Y a)) (x,y) = p.map X x * p.map Y y := by
  unfold Indep
  constructor
  · intro h x y; rw [h]; rfl
  · intro h; exact FinLaw.ext fun z => h z.1 z.2

lemma Indep.symm (h : p.Indep X Y) : p.Indep Y X := by
  unfold Indep at *
  rw [← map_swap_prod, ← h, map_map]
  rfl

lemma Indep.map_given (h : p.Indep X Y) (y) : (p.given Y y).map X = p.map X := by
  rcases ((p.map Y).nonneg y).eq_or_lt with h0|hy
  · rw [map_apply] at h0
    rw [given, givenEvent, dite_eq_right h0.ge.not_gt]
  · ext x
    apply mul_left_cancel₀ hy.ne'
    rw [mul_map_given, indep_iff.mp h, mul_comm]

lemma indep_of_map_given (h : ∀ y ∈ (p.map Y).support, (p.given Y y).map X = p.map X) :
    p.Indep X Y := by
  apply indep_iff.mpr
  intro x y
  rw [← mul_map_given, mul_comm]
  by_cases hy : y ∈ (p.map Y).support
  · rw [h y hy]
  · rw [(p.map Y).eq_zero hy, mul_zero, mul_zero]

variable {δ ε : Type*}

lemma Indep.comp (h : p.Indep X Y) (f : β → δ) (g : γ → ε) :
    p.Indep (f ∘ X) (g ∘ Y) := by
  unfold Indep at *
  rw [map_comp, map_comp, ← map_prod, ← h, map_map]
  rfl

lemma Indep.expect_mul (h : p.Indep X Y) (f : β → ℝ) (g : γ → ℝ) :
    p.expect (fun a => f (X a) * g (Y a)) =
      p.expect (fun a => f (X a)) * p.expect (fun a => g (Y a)) := by
  rw [← expect_map p X f, ← expect_map p Y g, ← expect_mul_prod, ← h, expect_map]

lemma indep_prod (p : FinLaw α) (q : FinLaw β) :
    (p.prod q).Indep Prod.fst Prod.snd := by
  simp [Indep]

lemma indep_map (p : FinLaw α) (T : α → δ) (X : δ → β) (Y : δ → γ) :
    (p.map T).Indep X Y ↔ p.Indep (fun a => X (T a)) (fun a => Y (T a)) := by
  simp only [Indep, map_map]

end Independent

end OAI.NumberTheory.Langlands.FinLaw
