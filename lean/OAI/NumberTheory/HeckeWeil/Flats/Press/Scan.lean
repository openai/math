module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Tree

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

variable {c : Scale} {α β : Type}

namespace Tree

/-- On given inbox, stays within given state pool. -/
def Stays (pool : Finset (Tree c α)) (x : Inbox c) : Tree c α → Prop
  | leaf a => leaf a ∈ pool
  | node i j s => node i j s ∈ pool ∧ Stays pool x (s (x i j))

lemma Stays.mono {pool pool' : Finset (Tree c α)} (sub : pool ⊆ pool') {x t}
    (h : Stays pool x t) : Stays pool' x t := by
  induction t with
  | leaf => exact sub h
  | node _ _ _ ih => exact ⟨sub h.1, ih _ h.2⟩

/-- State transition from query answer. -/
def next (t : Tree c α) (b : Bool) : Tree c α :=
  match t with
  | .leaf _ => t
  | .node _ _ s => s b

/-- Query index if active. -/
def test : Tree c α → Option (c.Size × Fin c.q)
  | leaf _ => none
  | node i j _ => some (i, j)

/-- Subtrees through depth `n-1`. -/
def hull : ℕ → Tree c α → Finset (Tree c α)
  | 0, _ => ∅
  | n + 1, t => insert t (hull n (t.next false) ∪ hull n (t.next true))

lemma card_hull (n : ℕ) (t : Tree c α) : #(hull n t) < 2 ^ n := by
  induction n generalizing t with
  | zero => simp [hull]
  | succ n ih =>
    rw [hull, pow_succ]
    refine lt_of_le_of_lt ((card_insert_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) 1)) ?_
    have := ih (t.next false)
    have := ih (t.next true)
    omega

/-- For querying `t` before continuing, can augment state pool by the hull to the query
limit. -/
lemma bind_stays {pool : Finset (Tree c β)} {t : Tree c α} {g : α → Tree c β}
    {x n} (sub : hull n (t.bind g) ⊆ pool)
    (ht : t.time x ≤ n) (hg : Stays pool x (g (t.eval x))) :
    Stays pool x (t.bind g) := by
  induction t generalizing n with
  | leaf => exact hg
  | node i j s ih =>
    rw [time] at ht
    cases n with
    | zero => omega
    | succ n =>
      rw [hull] at sub
      obtain ⟨a, e⟩ := insert_subset_iff.mp sub
      obtain ⟨l, r⟩ := union_subset_iff.mp e
      exact ⟨a, ih _ (by cases x i j <;> assumption) (Nat.le_of_succ_le_succ ht) hg⟩

/-- Readout (meaningful at leaves). -/
def value : Tree c SignType → SignType
  | leaf a => a
  | _ => 0

/-- Encode states from given pool. -/
lemma processor (t : Tree c SignType) (pool : Finset (Tree c SignType))
    (card : #pool ≤ 2 ^ c.stateBits) :
    ∃ p : c.Processor, ∀ ar x, t.time x ≤ 8 * ar * c.q → Stays pool x t →
      p.eval ar x = t.eval x := by
  obtain ⟨e⟩ : Nonempty (pool ↪ c.TaskState) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe]
    oom
  let put (u : Tree c SignType) := if h : u ∈ pool then e ⟨u, h⟩ else default
  let get := Function.extend e (fun a => a.val) (fun _ => t)
  have id {u} (h : u ∈ pool) : get (put u) = u := by
    rw [show put u = e ⟨u, h⟩ by simp [put, h]]
    exact e.injective.extend_apply ..
  let p : c.Processor := {
    start := put t
    query := test ∘ get
    step s b := put ((get s).next b)
    finish := value ∘ get }
  refine ⟨p, fun ar x => ?_⟩
  change _ → _ → p.finish (((p.run x)^[8 * ar * c.q]) (put t)) = t.eval x
  generalize 8 * ar * c.q = n
  generalize t = u
  intro h hs
  induction n generalizing u with
  | zero =>
    cases u with
    | node => rw [time] at h; omega
    | leaf =>
      rw [Function.iterate_zero_apply]
      dsimp only [p, Function.comp_apply]
      rw [id hs]
      rfl
  | succ n ih =>
    have step (v) : p.run x v = put ((get v).next
        ((get v).test.elim false fun a => x a.1 a.2)) := rfl
    rw [Function.iterate_succ_apply, step]
    cases u with
    | leaf a =>
      rw [id hs]
      exact ih _ (show (leaf a).time x ≤ n from Nat.zero_le _) hs
    | node i j s =>
      rw [id hs.1]
      exact ih _ (Nat.le_of_succ_le_succ h) hs.2

end Tree

open _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Tree

/-- Scan through laps `I`, contributing values to accumulator (`B` codes its state). Each
lap built by queries (`Read`). On inputs obeying individual and total time bounds the
resulting processor gives the desired value. State count: add at most `2^limit` per
accumulator state per lap. -/
lemma scan {I A B : Type} [Fintype I] [AddCommMonoid A] [Finite B]
    (code : A → B) (step : B → A → B)
    (hstep : ∀ a v, step (code a) v = code (a + v))
    (finish : B → SignType)
    (f : I → Inbox c → A) (time : I → Inbox c → ℕ)
    (h : ∀ i, Read (f i) (time i))
    (limit : ℕ) (small : (1 + Nat.card I * 2 ^ limit) * Nat.card B ≤ 2 ^ c.stateBits) :
    ∃ p : c.Processor, ∀ ar x, (∀ i, time i x ≤ limit) →
      (∑ i, time i x) ≤ 8 * ar * c.q →
      p.eval ar x = finish (code (∑ i, f i x)) := by
  let := Fintype.ofFinite B
  have aux (s : Finset I) :
      ∃ (t : B → Tree c SignType) (p : Finset (Tree c SignType)),
        #p ≤ (1 + #s * 2 ^ limit) * Fintype.card B ∧
        ∀ a x, (∀ i, time i x ≤ limit) →
          (t (code a)).eval x = finish (code (a + ∑ i ∈ s, f i x)) ∧
          (t (code a)).time x ≤ ∑ i ∈ s, time i x ∧
          Stays p x (t (code a)) := by
    induction s using Finset.induction_on with
    | empty =>
      let t (b : B) : Tree c SignType := leaf (finish b)
      refine ⟨t, univ.image t, ?_, fun a x _ => ?_⟩
      · simpa using (card_image_le (s := univ) (f := t))
      · rw [sum_empty, sum_empty, add_zero]
        exact ⟨rfl, le_rfl, mem_image_of_mem _ (mem_univ (code a))⟩
    | @insert i s hi ih =>
      obtain ⟨t, p, cnt, ht⟩ := ih
      obtain ⟨u, hu⟩ := h i
      let v (b : B) := u.bind fun y => t (step b y)
      let d := univ.biUnion fun b => hull limit (v b)
      refine ⟨v, p ∪ d, ?_, fun a x hx => ?_⟩
      · have dc : #d ≤ ∑ _ : B, 2 ^ limit :=
          card_biUnion_le.trans (sum_le_sum fun _ _ => (card_hull ..).le)
        rw [sum_const, card_univ, smul_eq_mul] at dc
        refine (card_union_le ..).trans ((Nat.add_le_add cnt dc).trans ?_)
        rw [card_insert_of_notMem hi]
        apply le_of_eq
        ring
      · obtain ⟨e, r, w⟩ := ht (a + f i x) x hx
        rw [sum_insert hi, sum_insert hi, ← add_assoc]
        dsimp only [v]
        rw [eval_bind, time_bind, (hu x).1, hstep, add_comm (Tree.time x _)]
        refine ⟨e, Nat.add_le_add (hu x).2 r, bind_stays ?_ ((hu x).2.trans (hx i)) ?_⟩
        · intro z hz
          exact mem_union_right _ (mem_biUnion.mpr ⟨code a, mem_univ _, hz⟩)
        · rw [(hu x).1, hstep]
          exact w.mono subset_union_left
  obtain ⟨t, pool, cnt, ht⟩ := aux univ
  obtain ⟨p, hp⟩ := processor (t (code 0)) pool (cnt.trans (by
    simpa [Nat.card_eq_fintype_card] using small))
  refine ⟨p, fun ar x hx hr => ?_⟩
  obtain ⟨e, r, w⟩ := ht 0 x hx
  rw [hp _ _ (r.trans hr) w, e, zero_add]

end OAI.NumberTheory.HeckeWeil.Flats.Press
