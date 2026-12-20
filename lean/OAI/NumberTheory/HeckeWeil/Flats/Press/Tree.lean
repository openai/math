module
public import OAI.NumberTheory.HeckeWeil.Flats.TaskSpec

/-! Adaptive bit query complexity, on a task's input. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

/-- Input chunks to a job (padded). -/
@[oom_inline] abbrev Inbox (c : Scale) := c.Size → Bits c.q

/-- Query tree (no size bound). -/
inductive Tree (c : Scale) (α : Type)
  | leaf (a : α)
  | node (i : c.Size) (j : Fin c.q) (sub : Bool → Tree c α)

variable {c : Scale} {α β : Type}

namespace Tree

/-- Result by following queries. -/
def eval (x : Inbox c) : Tree c α → α
  | leaf a => a
  | node i j sub => eval x (sub (x i j))

/-- Number of queries on input. -/
def time (x : Inbox c) : Tree c α → ℕ
  | leaf _ => 0
  | node i j sub => time x (sub (x i j)) + 1

/-- Continue depending on result. -/
def bind (f : α → Tree c β) : Tree c α → Tree c β
  | leaf a => f a
  | node i j s => node i j fun b => bind f (s b)

lemma eval_bind (f : α → Tree c β) (t : Tree c α) (x) :
    (t.bind f).eval x = (f (t.eval x)).eval x := by
  induction t <;> simp [bind, eval, *]

lemma time_bind (f : α → Tree c β) (t : Tree c α) (x) :
    (t.bind f).time x = (f (t.eval x)).time x + t.time x := by
  induction t <;> simp [bind, time, eval, *, add_assoc]

end Tree

/-- Query complexity bound (may depend on actual input). -/
def Read (f : Inbox c → α) (n : Inbox c → ℕ) : Prop :=
  ∃ t : Tree c α, ∀ x, t.eval x = f x ∧ t.time x ≤ n x

namespace Read

lemma const (a : α) : Read (fun _ : Inbox c => a) (fun _ => 0) :=
  ⟨.leaf a, fun _ => ⟨rfl, le_rfl⟩⟩

lemma bit (i : c.Size) (j : Fin c.q) : Read (fun x => x i j) (fun _ => 1) :=
  ⟨.node i j .leaf, fun _ => ⟨rfl, le_rfl⟩⟩

variable {f : Inbox c → α} {n : Inbox c → ℕ}

lemma le {m : Inbox c → ℕ} (h : Read f n) (hm : ∀ x, n x ≤ m x) : Read f m := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun x => ⟨(ht x).1, (ht x).2.trans (hm x)⟩⟩

lemma bind (h : Read f n) {g : α → Inbox c → β} {m : α → Inbox c → ℕ}
    (hg : ∀ a, Read (g a) (m a)) :
    Read (fun x => g (f x) x) (fun x => n x + m (f x) x) := by
  obtain ⟨t, ht⟩ := h
  choose s hs using hg
  refine ⟨t.bind s, fun x => ?_⟩
  rw [Tree.eval_bind, Tree.time_bind, (ht x).1, add_comm]
  exact ⟨(hs _ x).1, Nat.add_le_add (ht x).2 (hs _ x).2⟩

lemma map (h : Read f n) (g : α → β) : Read (fun x => g (f x)) n := by
  simpa using h.bind (fun a => const (g a))

lemma pair (h : Read f n) {g : Inbox c → β} {m : Inbox c → ℕ} (hg : Read g m) :
    Read (fun x => (f x, g x)) (fun x => n x + m x) :=
  h.bind fun a => hg.map (Prod.mk a)

lemma pi {I : Type} [Fintype I] {B : I → Type} {g : ∀ i, Inbox c → B i}
    {m : I → Inbox c → ℕ}
    (hg : ∀ i, Read (g i) (m i)) :
    Read (fun x i => g i x) (fun x => ∑ i, m i x) := by
  classical
  let d (i : I) := g i (fun _ _ => false)
  have aux (s : Finset I) :
      Read (fun x i => if i ∈ s then g i x else d i) (fun x => ∑ i ∈ s, m i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using const (c := c) d
    | @insert i s hi ih =>
      have h := ((hg i).pair ih).map (fun p => Function.update p.2 i p.1)
      simp only [sum_insert hi]
      convert h using 1
      funext x j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
  simpa using aux univ

lemma array {I : Type} [Fintype I] {B : I → Type} {g : ∀ i, Inbox c → B i}
    {m : Inbox c → ℕ}
    (hg : ∀ i, Read (g i) m) :
    Read (fun x i => g i x) (fun x => Nat.card I * m x) := by
  simpa [Nat.card_eq_fintype_card] using pi hg

end OAI.NumberTheory.HeckeWeil.Flats.Press.Read
