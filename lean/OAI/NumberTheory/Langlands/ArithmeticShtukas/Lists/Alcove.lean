module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Chart
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic

/-!
# Paths of folds

Elementary alcove combinatorics for regular trips. We connect a fold to the original
order with zero turns by reducing the turns one at a time. Positive turns can be
brought to the front by adjacent swaps across zero-turn legs; then we can recut.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

open LatticeModifications

variable {n : ℕ} {Emb : Type} {d : Lists n Emb} {f : Fold d.Leg}

lemma absPos_injective (d : Lists n Emb) : Function.Injective d.absPos := by
  rintro (i|i) (j|j) h <;> simp only [absPos] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (Nat.add_left_cancel h))

namespace Alcove

lemma eq_highFold_of_turn_zero (h : d.Alcove f) (hz : ∀ i, f.turn i = 0) :
    f = d.highFold 0 := by
  apply Fold.ext
  · rw [highFold_turn, highOnly_zero]
    exact funext hz
  · rw [highFold_order]
    let R := fun i j ↦ d.absPos i < d.absPos j
    have : Std.Irrefl R := ⟨fun _ ↦ lt_irrefl _⟩
    have : Std.Antisymm R := ⟨fun _ _ a b ↦ (lt_asymm a b).elim⟩
    have hf : f.order.Pairwise R :=
      h.tied.imp (fun {i j} h' ↦ h' ((hz i).trans (hz j).symm))
    exact hf.eq_of_mem_iff d.pairwise_absPos (fun i ↦ iff_of_true (f.mem i) (d.mem_order i))

private lemma pairwise_swap {α : Type} {R : α → α → Prop} {l : List α} {i j : α} {r : List α}
    (h : (l ++ j :: i :: r).Pairwise R) (hij : R i j) :
    (l ++ i :: j :: r).Pairwise R := by
  obtain ⟨hl, hp, hlr⟩ := List.pairwise_append.mp h
  refine List.pairwise_append.mpr ⟨hl, ?_, fun a ha b hb ↦
    hlr a ha b ((List.Perm.swap _ _ _).mem_iff.mp hb)⟩
  simp only [List.pairwise_cons, List.forall_mem_cons] at hp ⊢
  exact ⟨⟨hij, hp.2.1⟩, hp.1.2, hp.2.2⟩

lemma swap (h : d.Alcove f) {l i j r}
    (ho : f.order = l ++ j :: i :: r) (hne : f.turn i ≠ f.turn j) :
    ∃ g, d.Alcove g ∧ g.Wall f ∧ g.turn = f.turn ∧ g.order = l ++ i :: j :: r := by
  have hp : f.order.Perm (l ++ i :: j :: r) := by
    rw [ho]
    exact List.Perm.append_left _ (List.Perm.swap ..)
  let g : Fold d.Leg := ⟨f.turn, _, hp.nodup f.nodup, fun x ↦ hp.mem_iff.mp (f.mem x)⟩
  refine ⟨g, ⟨h.low, h.nonneg, h.mono, ?_⟩, ⟨rfl, l, i, j, r, rfl, ho, hne⟩, rfl, rfl⟩
  apply pairwise_swap
  · rw [← ho]
    exact h.tied
  · exact fun e ↦ False.elim (hne e)

lemma unrotate (h : d.Alcove f) {i l} (ho : f.order = i :: l) (hi : 0 < f.turn i) :
    ∃ g, d.Alcove g ∧ g.Rotate f ∧ (∀ i, g.turn i ≤ f.turn i) ∧ g.turn i < f.turn i := by
  have hp : f.order.Perm (l ++ [i]) := by
    rw [ho]
    exact List.perm_append_comm (l₁ := [i])
  let g : Fold d.Leg :=
    ⟨Function.update f.turn i (f.turn i - 1), _, hp.nodup f.nodup,
      fun x ↦ hp.mem_iff.mp (f.mem x)⟩
  have gi : g.turn i = f.turn i - 1 := Function.update_self ..
  have gx (x) (ne : x ≠ i) : g.turn x = f.turn x := Function.update_of_ne ne ..
  have le (x) : g.turn x ≤ f.turn x := by
    by_cases hx : x = i
    · subst x
      omega
    exact (gx x hx).le
  have nonneg (x) : 0 ≤ g.turn x := by
    by_cases hx : x = i
    · subst x
      omega
    exact (h.nonneg x).trans (gx x hx).ge
  refine ⟨g, ?_, ⟨l, i, rfl, ho, by omega, fun x ne ↦ (gx x ne).symm⟩, le, by omega⟩
  have ni : i ∉ l := (List.nodup_cons.mp (ho ▸ f.nodup)).1
  have at_tail (x) (hx : x ∈ l) : g.turn x = f.turn x :=
    gx x (fun e ↦ ni (e ▸ hx))
  have tied := h.tied
  rw [ho, List.pairwise_cons] at tied
  refine ⟨?_, nonneg, ?_, ?_⟩
  · intro x
    exact le_antisymm ((le _).trans_eq (h.low x)) (nonneg _)
  · intro x y lt
    refine (le x).trans ?_
    by_cases hy : y = i
    · subst y
      rw [gi]
      have xne : x ≠ i := ne_of_apply_ne d.absPos lt.ne
      have hx : x ∈ l :=
        (List.mem_cons.mp (ho ▸ f.mem x)).resolve_left xne
      have hxi : f.turn x ≠ f.turn i :=
        fun e ↦ lt_asymm lt (tied.1 x hx e.symm)
      have := lt_of_le_of_ne (h.mono lt) hxi
      omega
    · rw [gx y hy]
      exact h.mono lt
  · refine List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · apply tied.2.imp_of_mem
      intro x y hx hy
      rw [at_tail x hx, at_tail y hy]
      exact id
    · intro x hx y hy
      obtain rfl : y = i := List.mem_singleton.mp hy
      rw [gi, at_tail x hx]
      intro e
      rcases lt_trichotomy (d.absPos x) (d.absPos y) with lt | eq | lt
      · exact lt
      · exact False.elim (ni (d.absPos_injective eq ▸ hx))
      · have := h.mono lt
        omega

private lemma via_front (P : Fold d.Leg → Prop)
    (front : ∀ f, d.Alcove f → ∀ i l, f.order = i :: l → 0 < f.turn i → P f)
    (wall : ∀ f g, d.Alcove f → d.Alcove g → f.Wall g → P f → P g)
    (h : d.Alcove f) {l i r} (ho : f.order = l ++ i :: r) (hi : 0 < f.turn i) : P f := by
  induction l using List.reverseRecOn generalizing f i r with
  | nil => exact front _ h i r ho hi
  | append_singleton l j ih =>
    rw [List.append_assoc, List.singleton_append] at ho
    by_cases hj : 0 < f.turn j
    · exact ih h ho hj
    · obtain ⟨g, hg, hw, ht, ho'⟩ := h.swap ho (by omega)
      exact wall g _ hg h hw (ih hg ho' (by rw [ht]; exact hi))

/-- Connect any of the allowed alcoves to zero by swaps and rotations.
The turns can be taken weakly increasing from zero. -/
lemma fold_induction (P : Fold d.Leg → Prop)
    (base : P (d.highFold 0))
    (rotate : ∀ f g, d.Alcove f → d.Alcove g → f.Rotate g → P f → P g)
    (wall : ∀ f g, d.Alcove f → d.Alcove g → f.Wall g → P f → P g)
    (h : d.Alcove f) : P f := by
  let size (f : Fold d.Leg) : ℕ := ∑ i, (f.turn i).toNat
  generalize hs : size f = n'
  induction n' using Nat.strong_induction_on generalizing f with
  | h n' ih =>
    by_cases hz : ∀ i, f.turn i = 0
    · rw [h.eq_highFold_of_turn_zero hz]
      exact base
    obtain ⟨i, hi⟩ := not_forall.mp hz
    obtain ⟨l, r, ho⟩ := List.append_of_mem (f.mem i)
    refine via_front (fun g ↦ size g = n' → P g) ?_ ?_ h ho
      (lt_of_le_of_ne (h.nonneg i) (Ne.symm hi)) hs
    · intro g hg j l' ho' hj hs'
      obtain ⟨k, hk, hr, le, lt⟩ := hg.unrotate ho' hj
      apply rotate k g hk hg hr
      refine ih _ ?_ hk rfl
      rw [← hs']
      exact Finset.sum_lt_sum (fun x _ ↦ Int.toNat_le_toNat (le x))
        ⟨j, Finset.mem_univ _, by omega⟩
    · intro g k hg hk hw hyp hs'
      exact wall g k hg hk hw (hyp (by
        rw [← hs']
        simp only [size, hw.1]))

end Alcove

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
