module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Stack
public import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Set

/-!
# Further Stack operations

Includes splitting off one block and induction.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Stack

variable {κ : Type} {E : κ → Type} {m n p r : Type}

lemma mapComm (S : Stack E m) (T : Stack E n) :
    (S.sum T).reindex (Equiv.sumComm ..) = T.sum S := by
  ext
  simp only [mem_reindex, mem_sum, or_and_right, exists_or, existsAndEq, and_assoc, true_and]
  exact or_comm

lemma mapAssoc (S : Stack E m) (T : Stack E n) (U : Stack E p) :
    ((S.sum T).sum U).reindex (Equiv.sumAssoc ..) = S.sum (T.sum U) := by
  ext
  simp only [mem_reindex, mem_sum, or_and_right, exists_or, existsAndEq, and_assoc, true_and]
  exact or_assoc

lemma mapAssoc' (S : Stack E m) (T : Stack E n) (U : Stack E p) :
    (S.sum (T.sum U)).reindex (Equiv.sumAssoc ..).symm = (S.sum T).sum U := by
  ext
  simp only [mem_reindex, mem_sum, or_and_right, exists_or, existsAndEq, and_assoc, true_and]
  exact or_assoc.symm

lemma mapSplit (S : Stack E m) (T : Stack E n) (e : m ≃ p) (f : n ≃ r) :
    (S.sum T).reindex (Equiv.sumCongr e f) = (S.reindex e).sum (T.reindex f) := by
  ext
  simp only [mem_reindex, mem_sum, or_and_right, exists_or, existsAndEq, and_assoc, true_and]
  rfl

lemma forall_mem_sum (S : Stack E m) (T : Stack E n) {P : Block E (m ⊕ n) → Prop} :
    (∀ a ∈ S.sum T, P a) ↔ (∀ a ∈ S, P (a.push .inl)) ∧ ∀ a ∈ T, P (a.push .inr) := by
  refine ⟨fun h ↦ ⟨fun _ ha ↦ h _ (mem_sum_inl ha), fun _ ha ↦ h _ (mem_sum_inr ha)⟩, ?_⟩
  rintro ⟨h,k⟩ _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · exact h a ha
  · exact k a ha

lemma forall_mem_reindex (S : Stack E m) (e : m ≃ n) {P : Block E n → Prop} :
    (∀ a ∈ S.reindex e, P a) ↔ ∀ a ∈ S, P (a.push e.toEmbedding) := by
  refine ⟨fun h _ ha ↦ h _ (push_mem_reindex.mpr ha), ?_⟩
  rintro h _ ⟨a, ha, rfl⟩
  exact h a ha

variable {S : Stack E m} {T : Stack E n} {i : m ↪ n}

/-- Coordinate inclusion preserves blocks. -/
def Maps (S : Stack E m) (T : Stack E n) (i : m ↪ n) : Prop :=
  ∀ a ∈ S, a.push i ∈ T

lemma Maps.trans {U : Stack E p} {j : n ↪ p}
    (h : S.Maps T i) (k : T.Maps U j) :
    S.Maps U (i.trans j) :=
  fun _ ha ↦ k _ (h _ ha)

lemma maps_reindex (S : Stack E m) (e : m ≃ n) : S.Maps (S.reindex e) e.toEmbedding :=
  fun _ ha ↦ push_mem_reindex.mpr ha

lemma maps_inl (S : Stack E m) (T : Stack E n) : S.Maps (S.sum T) .inl :=
  fun _ ha ↦ mem_sum_inl ha

lemma maps_inr (S : Stack E m) (T : Stack E n) : T.Maps (S.sum T) .inr :=
  fun _ ha ↦ mem_sum_inr ha

lemma maps_emb {a : Block E m} (h : a ∈ S) : (single E a.kind).Maps S a.emb := by
  rintro _ rfl
  exact h

lemma Maps.reindex_eq [∀ k, Nonempty (E k)] {e : m ≃ n} (h : S.Maps T e.toEmbedding) :
    S.reindex e = T := by
  refine eq_of_subset ?_
  rintro _ ⟨a, ha, rfl⟩
  exact h _ ha


/-- Coordinates outside an included stack form the complementary stack. -/
def Maps.complement (h : S.Maps T i) : Stack E {x : n // x ∉ Set.range i} where
  blocks := {a | a.push (.subtype _) ∈ T}
  uniq ha hb _ _ he := (Block.push_inj _ _ _).mp
    (T.uniq ha hb (congrArg Subtype.val he))
  cover := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, y, rfl⟩ := T.cover x
    have him (z : E a.kind) : a.emb z ∉ Set.range i := by
      rintro ⟨x', e⟩
      obtain ⟨b, hb, w, rfl⟩ := S.cover x'
      have : a = b.push i := T.uniq ha (h b hb) (show a.emb z = (b.push i).emb w from e.symm)
      subst a
      exact hx ⟨_,rfl⟩
    exact ⟨⟨a.kind, ⟨fun z ↦ ⟨a.emb z, him z⟩, fun _ _ he ↦
      a.emb.injective (congrArg Subtype.val he)⟩⟩, ha, y, rfl⟩

variable [∀ k, Nonempty (E k)]

lemma Maps.split [Fintype n] (h : S.Maps T i) :
    ∃ (p : Type) (_ : Fintype p) (U : Stack E p) (e : m ⊕ p ≃ n),
      (S.sum U).reindex e = T ∧ ∀ x, e (.inl x) = i x := by
  classical
  let p := {x : n // x ∉ Set.range i}
  let e : m ⊕ p ≃ n :=
    (Equiv.sumCongr (Equiv.ofInjective i i.injective) (.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range i))

  refine ⟨p, inferInstance, h.complement, e, Maps.reindex_eq ?_, fun _ ↦ rfl⟩
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · exact h _ ha
  · exact ha

lemma eq_nil (S : Stack E m) [IsEmpty m] : S = nil E m :=
  Eq.symm (eq_of_subset fun _ ha ↦ False.elim ha)

/-- Induction over finite stacks. For `[ft : Fintype m] (S : Stack E m)`,
use `induction m, ft, S using Stack.induction`. Add `generalizing` explicitly
for other dependents if needed (especially any locals between `m` and `S`). -/
@[elab_as_elim]
theorem induction [∀ k, Fintype (E k)]
    {P : ∀ {m : Type} [Fintype m], Stack E m → Prop}
    (nil : P (Stack.nil E Empty)) (single : ∀ k, P (Stack.single E k))
    (sum : ∀ {m n : Type} [Fintype m] [Fintype n] {S T}, P S → P T →
      P (sum (ι := m) (ι' := n) S T))
    (reindex : ∀ {m n : Type} [Fintype m] [Fintype n] {S}, P S → ∀ e : m ≃ n, P (reindex S e))
    (m : Type) (ft : Fintype m) (S : Stack E m) : @P m ft S := by
  induction d : Fintype.card m using Nat.strong_induction_on generalizing m with
  | h _ ih =>
    rcases isEmpty_or_nonempty m with h | ⟨⟨x⟩⟩
    · have he := reindex nil (Equiv.equivOfIsEmpty _ m)
      rw [eq_nil (Stack.reindex ..)] at he
      rwa [eq_nil S]
    obtain ⟨a, ha, -⟩ := S.cover x
    obtain ⟨p, _, U, e, rfl, -⟩ := (maps_emb ha).split
    refine reindex (sum (single _) (ih _ ?_ _ _ U rfl)) _
    rw [← d, ← Fintype.card_congr e, Fintype.card_sum]
    exact Nat.lt_add_of_pos_left Fintype.card_pos

end OAI.NumberTheory.Langlands.BlochKato.Cal.Stack
