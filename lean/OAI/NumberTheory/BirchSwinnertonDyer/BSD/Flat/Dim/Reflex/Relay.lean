module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Allocate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Machine

/-!
# Low-volume communication via blanket

Some spots are marked, with labels. Marks of the same label have
the same color. Choose line colors forcing agreement of contents at
all marks of each label, given that only few spots are marked per worker.

Cycle through spots of each label. Each edge uses one outgoing line
from each endpoint; together in a balanced intermediary worker the
lines must agree. For each pair of endpoints (workers), distribute its
edges evenly over intermediaries. Thus each ordered line bundle has
traffic at most double its fair share + lower orders.

All deterministic choices are readable in planner tiers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex

open Fintype Function Compress
open scoped Classical

variable {p : Params} {K : Type}

/-- For coherent global color contents any patch can be completed. -/
lemma Mural.complete {c : Paint p} {z} (m : Mural c z) (e : Patch p) :
    ∃ g, Legal c e z g := by
  obtain ⟨f,b,h⟩ := m.decoder
  refine ⟨f ∘ e, fun u ↦ mural_of f b ?_⟩
  rintro (s|j)
  · exact h _
  · rfl

structure Reliable (key : Here p → Option K) (c : Paint p) (e : Patch p) : Prop where
  unique {z g g'} : Legal c e z g → Legal c e z g' → g = g'
  connect {z g} : Legal c e z g → ∀ {i j k}, key i = some k → key j = some k → z i = z j

namespace Relay

abbrev Pair (p : Params) := p.Worker × p.Worker
abbrev Leg (p : Params) := Bool × Here p


def endOf (d : Bool) (q : Pair p) := if d then q.2 else q.1

variable (key : Here p → Option K)

def pair (i : Here p) : Option (Pair p) :=
  if (key i).isSome then some (i.1,(shift key i).1) else none

lemma tpos (p : Params) : 0 < p.T := Nat.pow_pos (by decide)

def via : Here p → p.Worker := rota (tpos p) (pair key)

def touch : Leg p → Here p
  | (false,i) => i
  | (true,i) => shift key i

def ask (a : Leg p) : Option (Pair p) :=
  if (key a.2).isSome then some ((touch key a).1,via key a.2) else none

def bin (l : Line p) : Pair p := (l.1,l.2.1)

def leg := Alloc.get (ask key) bin

def labels (l : Line p) := (leg key l).bind (fun a ↦ key a.2)

def patch (f : K → Color p) : Patch p := fun l ↦ (labels key l).elim 0 f

/-! ### Capacity -/

def amount (u : p.Worker) :=
  ∑ s, (key (u,s)).isSome.toNat

structure Light : Prop where
  rate (u) : 4 * amount key u ≤ p.T * card (Panel p)
  gap : 4 * card (Option (Pair p)) ≤ card (Panel p)

lemma touch_key (a) : key (touch key a) = key a.2 := by
  rcases a with ⟨_|_,i⟩
  · rfl
  · exact shift_key _ _

lemma touch_bij (d) : Bijective (fun i ↦ touch key (d,i)) := by
  cases d
  · exact bijective_id
  · exact shift_bij _

lemma half (u v : p.Worker) (d) :
    p.T * (∑ i, if ask key (d,i) = some (u,v) then 1 else 0) ≤
    amount key u + p.T * card (Option (Pair p)) := by
  let w : Option (Pair p) → ℕ := fun o ↦ if o.map (endOf d) = some u then 1 else 0
  let z (i : Here p) := if i.1 = u then (key i).isSome.toNat else 0
  have entry i : w (pair key i) = z (touch key (d,i)) := by
    simp only [z,touch_key,pair,w]
    cases d <;> cases key i <;> simp [touch,endOf]
  have lsum : (∑ i, if ask key (d,i) = some (u,v) then 1 else 0) =
      ∑ i, if via key i = v then w (pair key i) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [entry]
    simp only [z,touch_key,ask]
    by_cases g : via key i = v <;> cases key i <;> simp [g]
  have total : (∑ i, w (pair key i)) = amount key u := by
    simp_rw [entry]
    rw [Function.Bijective.sum_comp (touch_bij key d) z,Fintype.sum_prod_type,Finset.sum_comm]
    simp [z,amount]
  rw [lsum]
  have le : (∑ o, w o) ≤ card (Option (Pair p)) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun o _ ↦
      show w o ≤ 1 from by unfold w; split <;> decide)
  exact (rota_bound ..).trans (Nat.add_le_add total.le (Nat.mul_le_mul_left _ le))

lemma capacity (h : Light key) : Alloc.Fits (ask key) bin := by
  rintro ⟨u,v⟩
  have room : card (Panel p) ≤ load bin (u,v) := by
    rw [load_card]
    exact card_le_of_injective (fun i ↦ ⟨(u,v,i),rfl⟩)
      (fun _ _ h ↦ congrArg (fun x ↦ x.1.2.2) h)
  apply le_trans _ room
  rw [load_sum,Fintype.sum_prod_type,Fintype.sum_bool]
  apply Nat.le_of_mul_le_mul_left _ (tpos p)
  rw [mul_add]
  refine (Nat.add_le_add (half key u v _) (half key u v _)).trans ?_
  have g := Nat.mul_le_mul_left p.T h.gap
  rw [mul_left_comm] at g
  have := h.rate u
  omega


/-! ### Reliability -/

variable (f : K → Color p) (c : Paint p) (match_key : ∀ i k, key i = some k → c i = f k)
include match_key

/-- Outgoing line data is determined. -/
lemma out {z g} (h : Legal c (patch key f) z g) (u v s) :
    g (u,v,s) = (leg key (u,v,s)).elim (blank p) (fun a ↦ z (touch key a)) := by
  let t : Site p := .inr (false,v,s)
  cases e : leg key (u,v,s) with
  | none => exact (h u).zero t (by change patch _ _ _ = _; simp [patch,labels,e,line])
  | some a =>
    have b := Alloc.get_bin _ _ e
    cases k : key a.2 with
    | none => simp [ask,k] at b
    | some x =>
      simp [ask,k,bin] at b
      have col : patch key f (u,v,s) = c (touch key a) := by
        rw [match_key _ x (by rw [touch_key key,k])]
        simp [patch,labels,e,k]
      rcases b with ⟨rfl,_⟩
      exact (h (touch key a).1).mono t (.inl (touch key a).2) col

lemma reliable (L : Light key) : Reliable key c (patch key f) := by
  constructor
  · intro z g g' a b
    apply funext
    rintro ⟨u,v,s⟩
    rw [out key f c match_key a, out key f c match_key b]
  · intro z g h i j k
    refine shift_connected key k z ?_
    intro i e
    obtain ⟨decode,_,D⟩ := (h (via key i)).decoder
    have val (d) : z (touch key (d,i)) = decode (f k) := by
      have r : ask key (d,i) = some ((touch key (d,i)).1,via key i) := by simp [ask,e]
      obtain ⟨⟨u,v,s⟩,l⟩ := (capacity key L).cover r
      have b := Alloc.get_bin _ _ l
      rw [r] at b
      have g' := out key f c match_key h u v s
      change leg key _ = _ at l
      rw [l] at g'
      have bv : via key i = v := congrArg Prod.snd (Option.some.inj b)
      subst v
      calc
        _ = g (u,via key i,s) := g'.symm
        _ = decode (patch key f (u,via key i,s)) := D (.inr (true,u,s))
        _ = _ := by simp [patch,labels,l,e]
    exact (val false).trans (val true).symm


omit match_key in
lemma readable {Ω} {b : Board} {s : Source b Ω} {t} [Finite K]
    {k : Ω → Here p → Option K}
    (h : s.Reg t k) (L : ∀ ω, Light (k ω))
    (st : p.T ≤ b.M := by board_size)
    (sp : Nat.card (Pair p) ≤ b.M := by board_size)
    (sh : Nat.card (Here p) ≤ b.M := by board_size)
    (sl : Nat.card (Line p) ≤ b.M := by board_size)
    (sk : Nat.card K ≤ b.W 16500 := by board_size) :
    s.Reg (t+110) (fun ω ↦ labels (k ω)) := by
  have nxt := h.shift
  have flag := h.test Option.isSome
  have pa : s.Reg (t+48) (fun ω ↦ pair (k ω)) :=
    ((((s.static Prod.fst).pair (nxt.map Prod.fst)).map some).branch
      (s.static fun _ ↦ none) flag).up
  have v := pa.rota (tpos p)
  have tc : s.Reg (t+48) (fun ω ↦ touch (k ω)) :=
    (((nxt.reindex (Prod.snd (α := Bool))).branch (s.static Prod.snd) (s.const Prod.fst)).cong
      (by rintro _ ⟨_|_,_⟩ <;> rfl)).up
  have ak : s.Reg (t+76) (fun ω ↦ ask (k ω)) :=
    ((((tc.map Prod.fst).pair (v.reindex Prod.snd)).map some).branch
      (s.static fun _ ↦ none) (flag.reindex Prod.snd)).up
  exact ((ak.allocate bin (fun ω ↦ capacity _ (L ω))).bind (h.reindex Prod.snd)).up

end Relay
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex
