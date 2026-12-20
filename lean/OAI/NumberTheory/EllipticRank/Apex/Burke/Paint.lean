module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Route

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Finset

variable {l m n : ℕ} {x : Fin l → Fin n → ℕ} {y : Fin l → Fin m → ℕ}

/-- Heights before and after the midpoint. -/
structure Colors (x : Fin l → Fin n → ℕ) (y : Fin l → Fin m → ℕ) where
  before : Fin (m+1) → Fin (l+1) → ℤ
  after : Fin (n+1) → Fin (l+1) → ℤ
  mid i : before (Fin.last m) i = after 0 i
  origin : before 0 0 = 0
  bDown k : Antitone (before k)
  aDown j : Antitone (after j)
  bNext i : Monotone (fun k => before k i)
  aNext i : Antitone (fun j => after j i)
  bStep (i : Fin l) (k : Fin m) :
    before k.succ i.succ =
      min (before k.castSucc i.castSucc) (before k.castSucc i.succ + y i k)
  aStep (i : Fin l) (j : Fin n) :
    after j.succ i.succ =
      min (after j.succ i.castSucc) (after j.castSucc i.succ) - x i j

namespace Colors

variable (c : Colors x y)

def top := c.after 0 0
def bot := c.after (Fin.last n) (Fin.last l)

/-- Color all x capacity units by levels immediately above the height. -/
def mark (i : Fin l) (j : Fin n) (u : ℤ) :=
  c.after j.succ i.succ < u ∧ u ≤ c.after j.succ i.succ + x i j

/-- Level first reached here on this grid row. -/
def node (i : Fin l) (k : Fin m) (u : ℤ) :=
  c.before k.castSucc i.succ < u ∧ u ≤ c.before k.succ i.succ
variable {i i' : Fin l} {j j' : Fin n} {k k' : Fin m} {u : ℤ}

theorem mark_row (h : c.mark i j u) : u ≤ c.after j.castSucc i.succ := by
  have := c.aStep i j; exact h.2.trans (by omega)

theorem mark_col (h : c.mark i j u) : u ≤ c.after j.succ i.castSucc := by
  have := c.aStep i j; exact h.2.trans (by omega)

/-- Marks of one color form a decreasing chain. -/
theorem xchain (h : c.mark i j u) (h' : c.mark i' j' u)
    (ir : i ≤ i') (jr : j ≤ j') : i=i' ∧ j=j' := by
  constructor
  · refine ir.eq_or_lt.resolve_right fun hi => h.1.not_ge ((c.mark_col h').trans ?_)
    exact (c.aDown _ (show i.succ ≤ i'.castSucc from hi)).trans
      (c.aNext _ (Nat.succ_le_succ jr))
  · refine jr.eq_or_lt.resolve_right fun hj => h.1.not_ge ((c.mark_row h').trans ?_)
    exact (c.aDown _ (show i.succ ≤ i'.succ from Nat.succ_le_succ ir)).trans
      (c.aNext _ hj)

theorem ychain (h : c.node i k u) (h' : c.node i' k' u)
    (ir : i ≤ i') (kr : k' ≤ k) : i=i' ∧ k=k' := by
  have e : k' = k := by
    refine kr.eq_or_lt.resolve_right fun hk => h.1.not_ge (h'.2.trans ?_)
    exact (c.bDown _ (show i.succ ≤ i'.succ from Nat.succ_le_succ ir)).trans
      (c.bNext _ hk)
  subst k'
  refine ⟨ir.eq_or_lt.resolve_right (fun hi => h.1.not_ge (h'.2.trans ?_)),rfl⟩
  rw [c.bStep]
  exact (min_le_left ..).trans (c.bDown _ hi)

/-- Positive color reached ⇒ there was a node. -/
theorem hit (hs : 0 < u) {a} (h : u ≤ c.before a i.succ) :
    ∃ k, c.node i k u := by
  induction a using Fin.induction with
  | zero =>
    rw [←c.origin] at hs
    exact absurd (h.trans (c.bDown _ (Fin.zero_le _))) hs.not_ge
  | succ k ih =>
    rcases lt_or_ge (c.before k.castSucc i.succ) u with hu|hu
    · exact ⟨k,hu,h⟩
    · exact ih hu

/-- Each positive color gives a route. -/
def route (hs : 0 < u) : Route l m n where
  x i j := c.mark i j u
  y i k := c.node i k u
  xchain := c.xchain
  ychain := c.ychain
  closed h le := c.hit hs (h.2.trans (c.bDown _ (Nat.succ_le_succ le)))
  link h := c.hit hs (a := Fin.last m) (by
    rw [c.mid]; exact (c.mark_row h).trans (c.aNext _ (Fin.zero_le _)))

def count (u : ℤ) : ℕ := ∑ i, ∑ j, if c.mark i j u then 1 else 0

/-- These routes respect capacities. -/
theorem win_count (s : Finset ℤ) (hs : ∀ u ∈ s, 0 < u) :
    ∑ u ∈ s, c.count u ≤ bonus x y := by
  refine Packs.wins ⟨↥s,inferInstance,fun u => c.route (hs u u.2),?_,?_,?_⟩
  · intro i j
    rw [sum_boole, Nat.cast_id]
    refine (card_le_card_of_injOn Subtype.val (t :=
      Ioc (c.after j.succ i.succ) (c.after j.succ i.succ + x i j))
      (fun _ h => by have hu := (mem_filter.mp h).2; exact mem_Ioc.mpr hu)
      Subtype.val_injective.injOn).trans ?_
    simp
  · intro i k
    rw [sum_boole, Nat.cast_id]
    refine (card_le_card_of_injOn Subtype.val (t :=
      Ioc (c.before k.castSucc i.succ) (c.before k.succ i.succ))
      (fun _ h => by have hu := (mem_filter.mp h).2; exact mem_Ioc.mpr hu)
      Subtype.val_injective.injOn).trans ?_
    rw [Int.card_Ioc, c.bStep]
    omega
  · rw [←sum_attach]
    refine sum_congr (by simp) ?_
    intro u _
    unfold count Route.marks route
    congr!

theorem count_le (u) : c.count u ≤ n := by
  unfold count; rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, 1 := by
      refine sum_le_sum fun j _ => ?_
      rw [sum_boole,Nat.cast_id,card_le_one]
      intro i hi r hr
      rcases le_total i r with h|h
      · exact (c.xchain (mem_filter.mp hi).2 (mem_filter.mp hr).2 h le_rfl).1
      · exact (c.xchain (mem_filter.mp hr).2 (mem_filter.mp hi).2 h le_rfl).1.symm
    _ = _ := by simp

theorem tally : ∑ u ∈ Ioc c.bot c.top, c.count u = ∑ i, ∑ j, x i j := by
  unfold count
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have e : {u ∈ Ioc c.bot c.top | c.mark i j u} =
      Ioc (c.after j.succ i.succ) (c.after j.succ i.succ + x i j) := by
    ext u
    rw [mem_filter,mem_Ioc,mem_Ioc]
    change (_ ∧ c.mark i j u) ↔ c.mark i j u
    refine and_iff_right_of_imp (fun h => ⟨lt_of_le_of_lt ?_ h.1,
      (c.mark_row h).trans ?_⟩)
    · exact (c.aNext _ (Fin.le_last _)).trans (c.aDown _ (Fin.le_last _))
    · exact (c.aNext _ (Fin.zero_le _)).trans (c.aDown _ (Fin.zero_le _))
  rw [sum_boole,e]
  simp

/-- Count all x except at most n marks per nonpositive level
above bottom-right height. -/
theorem earned : ∑ i, ∑ j, x i j ≤ bonus x y + (-c.bot).toNat * n := by
  rw [←c.tally,←sum_filter_add_sum_filter_not _ (0 < ·)]
  refine add_le_add (c.win_count _ (by simp)) ?_
  calc
    _ ≤ ∑ _ ∈ Ioc c.bot 0, n := by
      refine (sum_le_sum (fun _ _ => c.count_le _)).trans ?_
      gcongr
      intro u hu; simp at hu ⊢; omega
    _ = _ := by simp

end Colors
end Burke
end OAI.NumberTheory.EllipticRank.Apex
