module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Mark

/-!
# Label-controlled operations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Pre
open scoped Classical
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable (C : Pre O K s) {α : Type}

lemma act_slot (m : Mark I) (i : s) (j) :
    C.act i ((C.frame i).c j * (C.frame i).r j) (C.mark m) =
      if j = m i then C.mark m else 0 := by
  obtain ⟨p,h⟩ := Mark.bounds s (fun _ : Unit => m)
  rw [C.mark_eq (insert i p) (fun k hk => h () k (fun e => hk (Finset.mem_insert_of_mem e))),
    ← Finset.insert_erase (Finset.mem_insert_self i p), C.op_insert (Finset.notMem_erase _ _),
    Module.End.mul_apply,C.act_act]
  unfold col
  rw [mul_assoc,Frame.rc]
  split
  · subst j; rw [Frame.ce]
  · simp

lemma act_label_slot (m : Mark I) (x : C.V) (i : s) (j a) :
    C.act i ((C.S i).t ((C.frame i).c j * (C.frame i).r j) a) (C.label m x) =
      if j = m i then C.label m (C.act i a x) else 0 := by
  unfold label
  rw [C.valid.nat,C.act_slot]
  split <;> simp

lemma label_switch [Finite α] (i : s) (m : α → Mark I) (x : α → C.V)
    (a : α → (C.S i).R) (det : ∀ j k, m j i = m k i → a j = a k) :
    ∃ b, ∀ j, C.act i b (C.label (m j) (x j)) = C.label (m j) (C.act i (a j) (x j)) := by
  let f (j : α) : (C.S i).R →+ C.V := {
    toFun := fun b => C.act i b (C.label (m j) (x j))
    map_zero' := by simp
    map_add' := by simp }
  apply multiplex (fun j => m j i) f
  intro j
  refine ⟨(C.S i).t ((C.frame i).c (m j i) * (C.frame i).r (m j i)) (a j), fun k => ?_⟩
  refine (C.act_label_slot _ _ _ _ _).trans ?_
  split
  · rw [det j k ‹_›]
  · rfl

lemma note_label_act (i : s) (m : α → Mark I) (x : α → C.V)
    (a : α → (C.S i).R) (det : ∀ j k, m j i = m k i → a j = a k) :
    C.note (fun j => C.label (m j) (C.act i (a j) (x j))) ≤
      C.note (fun j => C.label (m j) (x j)) := by
  refine note_le_iff_forall.mpr fun _ _ f => ?_
  obtain ⟨b,h⟩ := C.label_switch i (m ∘ f) (x ∘ f) (a ∘ f) (fun _ _ => det _ _)
  simp only [Function.comp_def] at *
  simp only [← h]
  exact gives_act i.property _ _

lemma note_label_op (p : Finset s) (m : α → Mark I) (x : α → C.V)
    (a : α → C.Maps)
    (det : ∀ i ∈ p, ∀ j k, m j i = m k i → a j i = a k i) :
    C.note (fun j => C.label (m j) (C.op p (a j) (x j))) ≤
      C.note (fun j => C.label (m j) (x j)) := by
  induction p using Finset.induction_on with
  | empty => simp
  | @insert i p hi ih =>
    refine le_trans ?_ (ih (fun k hk => det k (Finset.mem_insert_of_mem hk)))
    simp only [C.op_insert hi,Module.End.mul_apply]
    exact C.note_label_act i _ _ _ (det i (by simp))

lemma note_le_label (m : α → Mark I) (x : α → C.V) :
    C.note x ≤ C.note (fun j => C.label (m j) (x j)) := by
  rw [note_label]
  exact le_mul_of_one_le_left' (C.one_le_note_mark m)

/-- Read one coefficient (or any intersection of slot-level masks).
No assumption of finite `s`. -/
lemma note_mask (m : α → Mark I) (P : s → ℕ → Prop)
    (q : α → Prop) [DecidablePred q]
    (h : ∀ j, q j ↔ ∀ i : s, P i (m j i)) (x : α → C.V) :
    C.note (fun j => if q j then x j else 0) ≤
      C.note (fun j => C.label (m j) (x j)) := by
  apply note_le_of_finite
  intro β _ f
  have ex (j : β) : ∃ t : Finset s, ¬ q (f j) → ∃ i ∈ t, ¬ P i (m (f j) i) := by
    by_cases e : q (f j)
    · exact ⟨∅, by simp [e]⟩
    rw [h, not_forall] at e
    obtain ⟨i,hi⟩ := e
    exact ⟨{i}, fun _ => ⟨i, by simp, hi⟩⟩
  let := Fintype.ofFinite β
  choose t ht using ex
  let p := Finset.univ.biUnion t
  obtain ⟨a,ha⟩ := C.op_seat C.valid.support (x ∘ f)
  let b (j : β) : C.Maps := fun i => if P i (m (f j) i) then a i else 0
  have e (j) : (if q (f j) then x (f j) else 0) = C.op p (b j) (x (f j)) := by
    split
    · rename_i hj
      have ba : b j = a := funext fun i => ite_eq_left ((h _).mp hj i)
      rw [ba]
      exact (ha p j).symm
    · obtain ⟨i,hi,no⟩ := ht j ‹_›
      have ip : i ∈ p := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩
      exact (C.op_zero_of_apply ip (by simp [b,no])).symm
  simp only [Function.comp_def,e]
  refine (C.note_le_label (fun j => m (f j)) _).trans
    (C.note_label_op _ _ _ _ (fun i _ j k he => ?_))
  simp only [b, he]

lemma note_pick (m : α → Mark I) (hm : ∀ j, (m j).On s) (n : Mark I) (hn : n.On s)
    (x : α → C.V) :
    C.note (fun j => if m j = n then x j else 0) ≤
      C.note (fun j => C.label (m j) (x j)) := by
  refine C.note_mask m (fun i l => l = n i) _ (fun j => ⟨fun e => by simp [e], fun e => ?_⟩) x
  ext i
  by_cases hi : i ∈ s
  · exact e ⟨i,hi⟩
  rw [Mark.on_iff.mp (hm _) i hi, Mark.on_iff.mp hn i hi]

/-- If the labels everywhere determine a branch, independent comparisons
on each branch combine into a comparison of labelled tuples. -/
lemma note_branch [Finite s] {β : Type} (q : α → β) (m : α → Mark I)
    (det : ∀ (i : s) j k, m j i = m k i → q j = q k) {x y : α → C.V}
    (h : ∀ (b : β) (γ : Type) (f : γ → α), (∀ j, q (f j) = b) →
      C.note (x ∘ f) ≤ C.note (y ∘ f)) :
    C.note (fun j => C.label (m j) (x j)) ≤
      C.note (fun j => C.label (m j) (y j)) := by
  let := Fintype.ofFinite s
  apply note_le_of_finite
  intro γ _ f
  have e (b) : ∃ a, ∀ j, q (f j) = b → C.op Finset.univ a (y (f j)) = x (f j) := by
    obtain ⟨a,ea⟩ := (note_le_iff.mp (h b {j // q (f j) = b} (f ∘ Subtype.val)
      (fun i => i.property))).full_op
    exact ⟨a, fun j hj => ea ⟨j,hj⟩⟩
  choose a g using e
  simpa only [Function.comp_def, fun j => g _ j rfl] using
    C.note_label_op Finset.univ (m ∘ f) (y ∘ f) (fun j => a (q (f j)))
      (fun i _ j k eq => by rw [det i _ _ eq])

lemma note_branch_prod [Finite s] {β : Type} (m : β → Mark I)
    (det : ∀ (i : s) j k, m j i = m k i → j = k)
    (x y : β → α → C.V)
    (h : ∀ j, C.note (x j) ≤ C.note (y j)) :
    C.note (fun p : β × α => C.label (m p.1) (x p.1 p.2)) ≤
      C.note (fun p : β × α => C.label (m p.1) (y p.1 p.2)) := by
  apply C.note_branch Prod.fst _ (fun i _ _ => det i _ _)
  intro b γ f e
  simp only [Function.comp_def, e]
  exact note_le_pre (h b) _

end Pre

end OAI.NumberTheory.Langlands.BlochKato.Price
