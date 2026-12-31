module

public import Mathlib.Order.Filter.CountableInter

/-! # Filter on countable subsets closed under binary operations -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Club

open Set Filter

variable {α : Type}

/-- Canned use: make countable `s` contain specified `a` and
closed under specified operations `f`. -/
def Closed (a : Set α) (f : α → α → Set α) (s : Set α) :=
  a ⊆ s ∧ ∀ x ∈ s, ∀ y ∈ s, f x y ⊆ s

theorem exists_closed {a : Set α} (ha : a.Countable) {f : α → α → Set α}
    (hf : ∀ x y, (f x y).Countable) : ∃ s : Set α, s.Countable ∧ Closed a f s := by
  let t : ℕ → Set α := Nat.rec a (fun _ s => s ∪ ⋃ x ∈ s, ⋃ y ∈ s, f x y)
  have hm : Monotone t := monotone_nat_of_le_succ fun _ => subset_union_left
  refine ⟨⋃ n, t n, countable_iUnion ?_, subset_iUnion t 0, ?_⟩
  · intro n
    induction n with
    | zero => exact ha
    | succ _ h =>
      exact h.union <| h.biUnion fun x _ => h.biUnion fun y _ => hf x y
  · intro x hx y hy
    obtain ⟨n,hx⟩ := mem_iUnion.mp hx
    obtain ⟨m,hy⟩ := mem_iUnion.mp hy
    intro z hz
    exact subset_iUnion t (max m n + 1) <| Or.inr <| mem_biUnion (hm (le_max_right ..) hx)
      (mem_biUnion (hm (le_max_left ..) hy) hz)

private def Often (p : Set (Set α)) : Prop :=
  ∃ (a : Set α) (f : α → α → Set α),
    a.Countable ∧ (∀ x y, (f x y).Countable) ∧
    ∀ s : Set α, s.Countable → Closed a f s → s ∈ p

private theorem sInter_often (S : Set (Set (Set α))) (h : S.Countable)
    (k : ∀ p ∈ S, Often p) : Often (⋂₀ S) := by
  choose a f ha hf H using (fun i : S => k _ i.2)
  have := h.to_subtype
  refine ⟨⋃ i, a i, fun x y => ⋃ i, f i x y, countable_iUnion ha,
    fun x y => countable_iUnion fun i => hf i x y, ?_⟩
  intro s hs hc
  rw [mem_sInter]
  intro p hp
  exact H ⟨p,hp⟩ _ hs
    ⟨(subset_iUnion ..).trans hc.1,
      fun x hx y hy => (subset_iUnion (fun i => f i x y) _).trans (hc.2 x hx y hy)⟩

def filter (α : Type) : Filter (Set α) :=
  ofCountableInter Often
    (fun S h k => sInter_often S h (fun _ hp => k hp)) fun _ _ h le => by
      obtain ⟨a,f,ha,hf,H⟩ := h
      exact ⟨a,f,ha,hf,fun s hs hc => le (H s hs hc)⟩

instance : CountableInterFilter (filter α) := countableInter_ofCountableInter ..

instance : (filter α).NeBot := by
  refine ⟨fun h => ?_⟩
  have hn : (∅ : Set (Set α)) ∈ filter α := by simp [h]
  obtain ⟨a,f,ha,hf,H⟩ := hn
  obtain ⟨s,hs,hc⟩ := exists_closed ha hf
  exact H s hs hc


theorem countable : ∀ᶠ s in filter α, s.Countable :=
  ⟨∅, fun _ _ => ∅, countable_empty, fun _ _ => countable_empty, fun _ h _ => h⟩

theorem mem (x : α) : ∀ᶠ s in filter α, x ∈ s :=
  ⟨{x}, fun _ _ => ∅, countable_singleton _, fun _ _ => countable_empty,
    fun _ _ hc => hc.1 (mem_singleton _)⟩

theorem binary (f : α → α → α) :
    ∀ᶠ s in filter α, ∀ x ∈ s, ∀ y ∈ s, f x y ∈ s :=
  ⟨∅, fun x y => {f x y}, countable_empty, fun _ _ => countable_singleton _,
    fun _ _ hc x hx y hy => hc.2 x hx y hy (mem_singleton _)⟩

theorem binary_inj {β : Type} (x y z : β → α)
    (inj : ∀ b c, x b = x c → y b = y c → z b = z c) :
    ∀ᶠ s in filter α, ∀ b, x b ∈ s → y b ∈ s → z b ∈ s := by
  classical
  let f (u v : α) := if h : ∃ b, x b = u ∧ y b = v then z h.choose else u
  refine (binary f).mono fun s hs b hx hy => ?_
  have := hs _ hx _ hy
  dsimp [f] at this
  split at this
  · rename_i h
    rwa [← inj _ _ h.choose_spec.1 h.choose_spec.2]
  · grind

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Club
