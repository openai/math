module

public import OAI.NumberTheory.Langlands.FinLaw.Entropy
import Mathlib.Tactic.LinearCombination

/-!
# Information inequalities

Conditioning reduces entropy, chain rule and data processing.
-/

public section

namespace OAI.NumberTheory.Langlands.FinLaw

variable {α β γ δ : Type*} (p : FinLaw α) (X : α → β) (Y : α → γ) (Z : α → δ)

section Concavity

lemma support_subset_bind (q : α → FinLaw β) {x} (hx : x ∈ p.support) :
    (q x).support ⊆ (p.bind q).support :=
  fun y hy => (p.mem_support_bind q y).mpr ⟨x,hx,hy⟩

lemma expect_shannon_le (q : α → FinLaw β) :
    p.expect (fun x => (q x).shannon) ≤ (p.bind q).shannon := by
  rw [shannon, expect_bind]
  exact p.expect_mono fun _ hx => shannon_le_expect_info (p.support_subset_bind q hx)

lemma eq_of_expect_shannon (q : α → FinLaw β)
    (h : p.expect (fun x => (q x).shannon) = (p.bind q).shannon)
    {x} (hx : x ∈ p.support) : q x = p.bind q := by
  by_contra hn
  refine h.not_lt ?_
  rw [shannon, expect_bind]
  exact p.expect_lt_expect
    (fun _ hy => shannon_le_expect_info (p.support_subset_bind q hy))
    ⟨x,hx,shannon_lt_expect_info (p.support_subset_bind q hx) hn⟩

lemma expect_entropy_le (q : α → FinLaw γ) (Y : γ → δ) :
    p.expect (fun x => (q x).entropy Y) ≤ (p.bind q).entropy Y := by
  unfold entropy
  rw [map_bind]
  exact p.expect_shannon_le _

end Concavity

section Conditioning

lemma condEntropy_le : p.condEntropy X Y ≤ p.entropy X := by
  rw [condEntropy_eq]
  exact (expect_entropy_le ..).trans_eq (congrArg (entropy · X) (p.bind_given Y))

lemma condEntropy_eq_iff : p.condEntropy X Y = p.entropy X ↔ p.Indep X Y := by
  rw [condEntropy_eq]
  unfold entropy
  constructor
  · intro h
    apply indep_of_map_given
    intro y hy
    rw [← bind_map_given p X Y]
    refine eq_of_expect_shannon _ (fun y => (p.given Y y).map X) ?_ hy
    rwa [bind_map_given]
  · intro h
    simp only [h.map_given, expect_const]

lemma entropy_pair_le :
    p.entropy (fun a => (X a, Y a)) ≤ p.entropy X + p.entropy Y :=
  sub_le_iff_le_add.mp (p.condEntropy_le X Y)

lemma entropy_pair_eq_iff :
    p.entropy (fun a => (X a, Y a)) = p.entropy X + p.entropy Y ↔ p.Indep X Y :=
  (sub_eq_iff_eq_add).symm.trans (p.condEntropy_eq_iff X Y)

lemma condEntropy_pair_le :
    p.condEntropy X (fun a => (Y a,Z a)) ≤ p.condEntropy X Z := by
  rw [condEntropy_pair_right, condEntropy_eq p X Z]
  exact expect_mono _ fun _ _ => condEntropy_le ..

lemma Refines.entropy_pair {p : FinLaw α} {X : α → β} {Y : α → γ}
    (h : p.Refines X Y) :
    p.entropy (fun a => (X a,Y a)) = p.entropy X :=
  (p.refines_left X Y).entropy_eq ((p.refines_comp X id).pair h)

variable {p Y Z} in
lemma Refines.condEntropy_le_right (h : p.Refines Y Z) :
    p.condEntropy X Y ≤ p.condEntropy X Z := by
  have hp := p.condEntropy_pair_le X Y Z
  unfold condEntropy at hp
  rw [h.entropy_pair, ← entropy_pair_assoc, ((p.refines_right X Y).trans h).entropy_pair] at hp
  exact hp

lemma condEntropy_subadd :
    p.condEntropy (fun a => (X a,Y a)) Z ≤ p.condEntropy X Z + p.condEntropy Y Z := by
  rw [condEntropy_pair]
  exact add_le_add (condEntropy_pair_le ..) le_rfl

lemma condEntropy_triangle :
    p.condEntropy X Z ≤ p.condEntropy X Y + p.condEntropy Y Z := by
  refine ((p.refines_left X Y).condEntropy_le Z).trans ?_
  rw [condEntropy_pair]
  exact add_le_add ((p.refines_left Y Z).condEntropy_le_right X) le_rfl

lemma entropy_submodular :
    p.entropy (fun a => (X a,Y a,Z a)) + p.entropy Z ≤
      p.entropy (fun a => (X a,Z a)) + p.entropy (fun a => (Y a,Z a)) := by
  have h := p.condEntropy_pair_le X Y Z
  unfold condEntropy at h
  linear_combination h

end Conditioning

section Mutual

lemma mutualInfo_comm : p.mutualInfo X Y = p.mutualInfo Y X := by
  unfold mutualInfo
  rw [entropy_pair_comm, add_comm]

lemma mutualInfo_eq : p.mutualInfo X Y = p.entropy X - p.condEntropy X Y := by
  unfold mutualInfo condEntropy
  linear_combination

lemma mutualInfo_nonneg : 0 ≤ p.mutualInfo X Y :=
  sub_nonneg.mpr (p.entropy_pair_le X Y)

lemma mutualInfo_eq_zero_iff : p.mutualInfo X Y = 0 ↔ p.Indep X Y := by
  rw [mutualInfo, sub_eq_zero, eq_comm, entropy_pair_eq_iff]

lemma mutualInfo_le_left : p.mutualInfo X Y ≤ p.entropy X := by
  rw [mutualInfo_eq]
  exact sub_le_self _ (condEntropy_nonneg ..)

lemma mutualInfo_le_right : p.mutualInfo X Y ≤ p.entropy Y := by
  rw [mutualInfo_comm]
  exact mutualInfo_le_left ..

lemma mutualInfo_map (Y : β → γ) (Z : β → δ) :
    (p.map X).mutualInfo Y Z = p.mutualInfo (fun a => Y (X a)) (fun a => Z (X a)) := by
  simp only [mutualInfo, entropy_map]

variable {p Y Z} in
lemma Refines.mutualInfo_le (h : p.Refines Y Z) :
    p.mutualInfo X Z ≤ p.mutualInfo X Y := by
  rw [mutualInfo_eq, mutualInfo_eq]
  exact sub_le_sub le_rfl (h.condEntropy_le_right X)

lemma mutualInfo_pair :
    p.mutualInfo X (fun a => (Y a,Z a)) = p.mutualInfo X Z +
      (p.map Z).expect (fun z => (p.given Z z).mutualInfo X Y) := by
  simp only [mutualInfo_eq, condEntropy_pair_right, expect_sub, ← p.condEntropy_eq X Z]
  linear_combination

lemma mutualInfo_le_of_indep
    (h : ∀ z ∈ (p.map Z).support, (p.given Z z).Indep X Y) :
    p.mutualInfo X Y ≤ p.mutualInfo X Z := by
  refine ((p.refines_left Y Z).mutualInfo_le X).trans ?_
  rw [mutualInfo_pair]
  exact add_le_of_nonpos_right (expect_le _ fun z hz =>
    ((mutualInfo_eq_zero_iff ..).mpr (h z hz)).le)

lemma shannon_prod (q : FinLaw β) :
    (p.prod q).shannon = p.shannon + q.shannon := by
  have h := (entropy_pair_eq_iff ..).mpr (p.indep_prod q)
  simpa [entropy] using h

lemma entropy_prod (q : FinLaw β) (Y : α → γ) (Z : β → δ) :
    (p.prod q).entropy (fun x => (Y x.1,Z x.2)) = p.entropy Y + q.entropy Z := by
  rw [entropy, map_prod, shannon_prod]
  rfl

end Mutual

end OAI.NumberTheory.Langlands.FinLaw
