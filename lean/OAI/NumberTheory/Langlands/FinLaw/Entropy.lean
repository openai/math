module

public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs
public import OAI.NumberTheory.Langlands.FinLaw.Condition
import Mathlib.Tactic.LinearCombination

/-!
# Basic Shannon entropy

Entropy bounds, chain rule, dependence only on the partition of the
support.
-/

public section

namespace OAI.NumberTheory.Langlands.FinLaw

variable {α β γ : Type*} (p : FinLaw α)

lemma info_nonneg (a : α) : 0 ≤ p.info a :=
  neg_nonneg.mpr (Real.log_nonpos (p.nonneg _) (p.le_one _))

lemma shannon_nonneg : 0 ≤ p.shannon := p.expect_nonneg fun _ _ => p.info_nonneg _

lemma entropy_nonneg (X : α → β) : 0 ≤ p.entropy X := shannon_nonneg _

@[simp] lemma shannon_single (a : α) : (single a).shannon = 0 := by
  classical
  simp [shannon, info, single_apply]

lemma info_unif [Finite α] [Nonempty α] (a : α) : (unif α).info a = Real.log (Nat.card α) := by
  rw [info, unif_apply, Real.log_inv, neg_neg]

lemma shannon_unif (α : Type*) [Finite α] [Nonempty α] :
    (unif α).shannon = Real.log (Nat.card α) := by
  rw [shannon, show (unif α).info = fun _ => Real.log (Nat.card α) from funext info_unif,
    expect_const]

section Shannon

lemma eq_of_mass_le {q : FinLaw α} (h : ∀ x, p x ≤ q x) : p = q := by
  have hs : p.support ⊆ q.support := fun _ hx => q.mem_support.mpr ((p.pos hx).trans_le (h _))
  ext x
  by_contra hn
  have hl := (h x).lt_of_ne hn
  have hm := q.mem_support.mpr ((p.nonneg x).trans_lt hl)
  have ht : ∑ a ∈ q.support, p a < ∑ a ∈ q.support, q a :=
    Finset.sum_lt_sum (fun _ _ => h _) ⟨x,hm,hl⟩
  rw [p.sum_one_of_subset hs, q.sum_one] at ht
  exact lt_irrefl _ ht

variable {p} {q : FinLaw α}

private lemma atom_cross_lt {x : α} (hx : 0 < p x) (hx' : 0 < q x) (hn : q x ≠ p x) :
    p x * (p.info x - q.info x) < q x - p x := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hx' hx) ((div_eq_one_iff_eq hx.ne').not.mpr hn)
  have h' := mul_lt_mul_of_pos_left h hx
  rw [Real.log_div hx'.ne' hx.ne', mul_sub (p x) (_ / _), mul_div_cancel₀ _ hx.ne',
    mul_one] at h'
  unfold info
  linear_combination h'

/-- Strict Gibbs inequality. -/
lemma shannon_lt_expect_info (h : p.support ⊆ q.support) (hn : p ≠ q) :
    p.shannon < p.expect q.info := by
  have he : ∃ x, q x < p x := by
    by_contra! hle
    exact hn (p.eq_of_mass_le hle)
  rw [← sub_neg, shannon, ← expect_sub, expect_def]
  apply lt_of_lt_of_le (b := ∑ x ∈ p.support, (q x - p x))
  · apply Finset.sum_lt_sum
    · intro x hx
      by_cases hn : q x = p x
      · simp [info, hn]
      · exact (atom_cross_lt (p.pos hx) (q.pos (h hx)) hn).le
    · obtain ⟨x,hl⟩ := he
      have hx := (q.nonneg x).trans_lt hl
      have hm := p.mem_support.mpr hx
      exact ⟨x,hm,atom_cross_lt hx (q.pos (h hm)) hl.ne⟩
  · rw [Finset.sum_sub_distrib, p.sum_one, ← prob_finset]
    exact sub_nonpos.mpr (q.prob_le_one _)

lemma shannon_le_expect_info (h : p.support ⊆ q.support) :
    p.shannon ≤ p.expect q.info := by
  by_cases hn : p = q
  · subst q; exact le_rfl
  · exact (shannon_lt_expect_info h hn).le

variable (p)

lemma shannon_le_log_card [Finite α] : p.shannon ≤ Real.log (Nat.card α) := by
  let := p.nonempty
  exact (shannon_le_expect_info (q := unif α) (fun x _ => mem_support_unif x)).trans
    (p.expect_le fun x _ => (info_unif x).le)

lemma shannon_lt_log_card [Finite α] [Nonempty α] (h : p ≠ unif α) :
    p.shannon < Real.log (Nat.card α) :=
  (shannon_lt_expect_info (fun x _ => mem_support_unif x) h).trans_le
    (p.expect_le fun x _ => (info_unif x).le)

end Shannon

section Entropy

variable (X : α → β) (Y : α → γ)

lemma entropy_eq : p.entropy X = p.expect (fun a => (p.map X).info (X a)) :=
  expect_map ..

lemma entropy_le_log_card [Finite β] : p.entropy X ≤ Real.log (Nat.card β) :=
  shannon_le_log_card _

lemma entropy_map (Y : β → γ) :
    (p.map X).entropy Y = p.entropy (fun a => Y (X a)) := by
  unfold entropy; rw [map_map]

@[simp] lemma entropy_const (x : β) : p.entropy (fun _ => x) = 0 := by
  rw [entropy, map_const, shannon_single]

@[simp] lemma entropy_id : p.entropy id = p.shannon := by rw [entropy, map_id]

/-- Refinement as partitions of the support (`X` determines `Y`). -/
@[expose] def Refines (X : α → β) (Y : α → γ) : Prop :=
  ∀ ⦃a⦄, a ∈ p.support → ∀ ⦃b⦄, b ∈ p.support → X a = X b → Y a = Y b

lemma refines_comp (g : β → γ) : p.Refines X (fun a => g (X a)) :=
  fun _ _ _ _ => congrArg g

lemma refines_left : p.Refines (fun a => (X a, Y a)) X :=
  p.refines_comp _ Prod.fst

lemma refines_right : p.Refines (fun a => (X a, Y a)) Y :=
  p.refines_comp _ Prod.snd

variable {p X Y} {δ : Type*} {Z : α → δ}

lemma Refines.trans (h : p.Refines X Y) (k : p.Refines Y Z) : p.Refines X Z :=
  fun _ ha _ hb he => k ha hb (h ha hb he)

lemma Refines.pair (h : p.Refines X Y) (k : p.Refines X Z) :
    p.Refines X (fun a => (Y a, Z a)) :=
  fun _ ha _ hb he => Prod.ext (h ha hb he) (k ha hb he)

lemma Refines.factor (h : p.Refines X Y) :
    ∃ g : β → γ, ∀ a ∈ p.support, Y a = g (X a) := by
  have := p.nonempty
  refine ⟨fun x => Y (Classical.epsilon fun a => a ∈ p.support ∧ X a = x), fun a ha => ?_⟩
  have he := Classical.epsilon_spec (p := fun b => b ∈ p.support ∧ X b = X a) ⟨a,ha,rfl⟩
  exact h ha he.1 he.2.symm

lemma Refines.info_le (h : p.Refines X Y) {a} (ha : a ∈ p.support) :
    (p.map Y).info (Y a) ≤ (p.map X).info (X a) := by
  unfold info
  apply neg_le_neg
  apply Real.log_le_log ((p.map X).pos (p.map_mem X ha))
  rw [map_apply, map_apply]
  exact p.prob_mono_of_mem fun _ hb => h hb ha

lemma Refines.entropy_le (h : p.Refines X Y) : p.entropy Y ≤ p.entropy X := by
  rw [entropy_eq, entropy_eq]
  exact p.expect_mono fun _ ha => h.info_le ha

lemma Refines.entropy_eq (h : p.Refines X Y) (k : p.Refines Y X) :
    p.entropy X = p.entropy Y :=
  le_antisymm k.entropy_le h.entropy_le

lemma Refines.entropy_lt (h : p.Refines X Y) (k : ¬ p.Refines Y X) :
    p.entropy Y < p.entropy X := by
  rw [FinLaw.entropy_eq, FinLaw.entropy_eq]
  apply p.expect_lt_expect fun _ ha => h.info_le ha
  unfold Refines at k
  push Not at k
  obtain ⟨a,ha,b,hb,he,hn⟩ := k
  refine ⟨b,hb, neg_lt_neg (Real.log_lt_log ((p.map X).pos (p.map_mem X hb)) ?_)⟩
  rw [map_apply, map_apply]
  exact p.prob_lt_prob (fun _ hc => h hc hb) ⟨a,ha,he,hn⟩

lemma Refines.entropy_eq_iff (h : p.Refines X Y) :
    p.entropy X = p.entropy Y ↔ p.Refines Y X :=
  ⟨fun he => by_contra fun k => (h.entropy_lt k).ne he.symm, h.entropy_eq⟩

variable (p)

lemma entropy_congr {X Y : α → β} (h : ∀ a ∈ p.support, X a = Y a) :
    p.entropy X = p.entropy Y := by unfold entropy; rw [p.map_congr h]

variable (X Y)

lemma entropy_comp_le (g : β → γ) :
    p.entropy (fun a => g (X a)) ≤ p.entropy X :=
  (p.refines_comp X g).entropy_le

lemma entropy_le_shannon : p.entropy X ≤ p.shannon :=
  (p.entropy_comp_le id X).trans_eq p.entropy_id

lemma entropy_comp_of_injective {g : β → γ} (hg : Function.Injective g) :
    p.entropy (fun a => g (X a)) = p.entropy X :=
  ((p.refines_comp X g).entropy_eq (fun _ _ _ _ he => hg he)).symm

lemma entropy_pair_comm :
    p.entropy (fun a => (X a,Y a)) = p.entropy (fun a => (Y a,X a)) :=
  p.entropy_comp_of_injective (g := Prod.swap) (fun a => (Y a,X a)) (Equiv.prodComm _ _).injective

lemma entropy_eq_zero_iff : p.entropy X = 0 ↔ ∃ x, ∀ a ∈ p.support, X a = x := by
  constructor
  · rw [← p.entropy_const ()]
    intro he
    have h := ((p.refines_comp X (fun _ => ())).entropy_eq_iff.mp he).factor
    obtain ⟨g,hg⟩ := h
    exact ⟨_, hg⟩
  · rintro ⟨x,hx⟩
    exact (p.entropy_congr hx).trans (p.entropy_const x)

end Entropy

lemma shannon_map_of_injective {X : α → β} (hX : Function.Injective X) :
    (p.map X).shannon = p.shannon :=
  (p.entropy_comp_of_injective id hX).trans p.entropy_id

lemma shannon_le_log_support : p.shannon ≤ Real.log p.support.card := by
  classical
  let d : p.support := Classical.choice p.support_nonempty.to_subtype
  let X (a) : p.support := if h : a ∈ p.support then ⟨a,h⟩ else d
  have h : p.Refines X id := by
    intro a ha b hb he
    simpa only [X, dite_eq_left ha, dite_eq_left hb, Subtype.mk.injEq] using! he
  rw [← p.entropy_id]
  exact h.entropy_le.trans (by simpa using p.entropy_le_log_card X)

section Chain

variable (X : α → β) (Y : α → γ)

lemma condEntropy_nonneg : 0 ≤ p.condEntropy X Y :=
  sub_nonneg.mpr (p.refines_right X Y).entropy_le

lemma condEntropy_eq_zero_iff : p.condEntropy X Y = 0 ↔ p.Refines Y X := by
  rw [condEntropy, sub_eq_zero, (p.refines_right X Y).entropy_eq_iff]
  exact ⟨fun h => h.trans (p.refines_left ..), fun h => h.pair (p.refines_comp Y id)⟩

lemma entropy_pair :
    p.entropy (fun a => (X a,Y a)) = p.condEntropy X Y + p.entropy Y :=
  (sub_add_cancel ..).symm

lemma info_pair {a} (ha : a ∈ p.support) :
    (p.map (fun b => (X b,Y b))).info (X a,Y a) =
      ((p.given Y (Y a)).map X).info (X a) + (p.map Y).info (Y a) := by
  have h := ((p.map _).pos (p.map_mem (fun b => (X b,Y b)) ha)).ne'
  unfold info
  rw [← mul_map_given] at h ⊢
  rw [Real.log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), neg_add_rev]

lemma condEntropy_eq :
    p.condEntropy X Y = (p.map Y).expect (fun y => (p.given Y y).entropy X) := by
  simp only [condEntropy, entropy_eq, ← expect_sub]
  refine Eq.trans ?_ (p.expect_given Y
    (fun y a => ((p.given Y y).map X).info (X a))).symm
  exact p.expect_congr fun _ ha => sub_eq_iff_eq_add.mpr (p.info_pair X Y ha)

variable {δ : Type*} (Z : α → δ)

lemma condEntropy_map (Y : β → γ) (Z : β → δ) :
    (p.map X).condEntropy Y Z = p.condEntropy (fun a => Y (X a)) (fun a => Z (X a)) := by
  simp only [condEntropy, entropy_map]

lemma entropy_pair_assoc :
    p.entropy (fun a => ((X a,Y a),Z a)) = p.entropy (fun a => (X a,Y a,Z a)) :=
  p.entropy_comp_of_injective (g := (Equiv.prodAssoc β γ δ).symm) (fun a => (X a,Y a,Z a))
    (Equiv.prodAssoc _ _ _).symm.injective

lemma condEntropy_pair :
    p.condEntropy (fun a => (X a,Y a)) Z =
      p.condEntropy X (fun a => (Y a,Z a)) + p.condEntropy Y Z := by
  unfold condEntropy
  rw [entropy_pair_assoc, sub_add_sub_cancel]

lemma condEntropy_pair_right :
    p.condEntropy X (fun a => (Y a,Z a)) =
      (p.map Z).expect (fun z => (p.given Z z).condEntropy X Y) := by
  conv_rhs => arg 2; ext z; rw [condEntropy]
  rw [expect_sub, ← condEntropy_eq, ← condEntropy_eq, condEntropy_pair, add_sub_cancel_right]

variable {p} in
lemma Refines.condEntropy_le {X : α → β} {Y : α → γ} (h : p.Refines X Y) :
    p.condEntropy Y Z ≤ p.condEntropy X Z := by
  have h₁ := p.refines_left X Z
  have h₂ := p.refines_right X Z
  unfold condEntropy
  exact sub_le_sub ((h₁.trans h).pair h₂).entropy_le le_rfl

end Chain

end OAI.NumberTheory.Langlands.FinLaw
