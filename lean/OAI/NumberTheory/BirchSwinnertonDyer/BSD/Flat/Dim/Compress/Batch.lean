module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Device

/-!
# The batch operation

Given the layout, cut each arc into three columns: two near the old
incidences, and a "bypass". Equate the bypass with each of the others
using the demand at that incidence; this would give exactly the old
device contraction.

A template per occurrence replaces demand wire identities by an expansion
using supply wires there. We keep only joint choices within both correction
budgets. This file applies the batch digit lemma and puts the result
in an intermediate form before regrouping into the new device.

Choice of placement (cheaper mask) is also defined here; the expansion
itself knows nothing about it.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

variable {q : ℕ} {S : Shape q} {m : Motif} {P Z : Type}

/-- Template book. One template for each vector of demand widths. -/
structure Book (m : Motif) where
  page (w : m.D → ℕ) : Template m.dem m.sup w

namespace Book

def Valid (k : Book m) (R : ℕ) : Prop := ∀ w, (k.page w).Valid R

/-- A picked piece; specifies local maps etc., not an occurrence index. -/
structure Piece (k : Book m) where
  dem : m.D → ℕ
  choice : (k.page dem).Choice

namespace Piece
variable {k : Book m} (p : k.Piece)

def move : Move m.dem m.sup p.dem := (k.page p.dem).move p.choice
def width : m.E → ℕ := p.move.width
def power : ℤ := p.move.power
def charge (b : Bool) : ℕ := (k.page p.dem).charge p.choice b

end Piece
end Book

/-- Device plus layout for it. -/
structure Job (f : Frame m S) (P : Type) (a : ISA S.Slot Z) where
  n : Device S P a
  l : Layout f n.g


variable {f : Frame m S} {a : ISA S.Slot Z}

namespace Job
variable (j : Job f P a)

def endWidth (i : S.Inc) := j.n.w i.2
def dem (o : f.Occ) (d : m.D) := j.endWidth (j.l.which (d,o))

abbrev Answers (k : Book m) := (o : f.Occ) → (k.page (j.dem o)).Choice

def mass (k : Book m) := ∑ o, (k.page (j.dem o)).size

/-- Assignment to incidence and bypass columns. -/
abbrev Cut := Pack j.endWidth × Pack j.n.w

def localScore (pins : P × Binary q → Msg) (x : j.Cut) : ℚ :=
  ∏ v, j.n.score pins x.1.get v

/-- Demand inputs at an occurrence for a given assignment. -/
def payload (x : j.Cut) (o : f.Occ) : Ends (j.dem o)
  | d, false => bitsAt _ (x.1.get (j.l.which (d,o)))
  | d, true => bitsAt _ (x.2.get (j.l.which (d,o)).2)
end Job

/-- One joint template choice. -/
structure Bid (f : Frame m S) (P : Type) (a : ISA S.Slot Z) (k : Book m)
    extends Job f P a where
  answer : toJob.Answers k

variable {k : Book m}

def Job.bid (j : Job f P a) (t : j.Answers k) : Bid f P a k := ⟨j,t⟩

namespace Bid
variable (b : Bid f P a k)

def piece (o : f.Occ) : k.Piece := ⟨b.toJob.dem o, b.answer o⟩

def supply (s : f.Sup) : ℕ := (b.piece s.2).width s.1

def charge (c : Bool) := ∑ o, (b.piece o).charge c
def power := ∑ o, (b.piece o).power
def loss (c : Bool) := ∑ s : f.Sup, if f.keep c s.1 then b.supply s ^ 2 else 0

/-- Placement: true if its supply exposure is cheaper. -/
def pick := decide (b.loss true < b.loss false)

def r := b.l.rt b.pick

/-- Outgoing widths. -/
def outWidth := b.r.width b.n.w b.supply

/-- Choice kept (both total charges within budget). -/
abbrev Kept (B X : ℕ) : Prop := ∀ c, B * b.charge c ≤ X

/-- Integer contraction after template replacement (before merging). -/
def val (pins : P × Binary q → Msg) : ℚ :=
  ∑ x, b.localScore pins x * ∏ o, (b.piece o).move.eval (b.payload x o)

end Bid

namespace Job
variable (j : Job f P a) (pins : P × Binary q → Msg)

theorem cut_card : Fintype.card j.Cut = 2^(3*j.n.volume) := by
  rw [Fintype.card_prod, Pack.card, Pack.card, ← pow_add]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  change j.n.volume + j.n.volume + j.n.volume = _
  omega

theorem local_dig (x) : Dig (j.localScore pins x) :=
  Dig.prod (fun _ => j.n.dig_score ..)

def cutTie (x : Pack j.n.w) : j.Cut :=
  (⟨fun i => x.get i.2, fun _ => Pack.len ..⟩, x)

theorem tie_eq (x : j.Cut)
    (h : ∀ o d, j.payload x o d false = j.payload x o d true) :
    j.cutTie x.2 = x := by
  refine Prod.ext (Pack.ext (fun i => ?_)) rfl
  obtain ⟨⟨d,o⟩,rfl⟩ := j.l.which.surjective i
  have hm := congrArg (fun y => (⟨_,y⟩ : Msg)) (h o d)
  simp only [payload] at hm
  exact (bitsAt_ok (n := j.dem o d) (x.2.len (j.l.which (d,o)).2)).symm.trans
    (hm.symm.trans (bitsAt_ok (x.1.len _)))

theorem eval_cut :
    j.n.eval pins =
      ∑ x : j.Cut, j.localScore pins x * ∏ o, wireId (j.payload x o) := by
  apply Fintype.sum_of_injective j.cutTie (fun _ _ h => congrArg Prod.snd h)
  · intro x hx
    refine mul_eq_zero_of_right _ ?_
    have h : ¬ ∀ o d, j.payload x o d false = j.payload x o d true :=
      fun h => hx ⟨_,j.tie_eq x h⟩
    obtain ⟨o,ho⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [wireId, _root_.ite_eq_right ho])
  · intro u
    have h : ∀ o, wireId (j.payload (j.cutTie u) o) = 1 := by
      intro o
      rw [wireId, _root_.ite_eq_left]
      intro d; rfl
    simp_rw [h]
    rw [Finset.prod_const_one, mul_one]
    rfl

private theorem prod_two {I : Type} (g : I → ℤ) (s : Finset I) :
    ∏ i ∈ s, (2:ℚ)^g i = 2 ^ (∑ i ∈ s, g i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.prod_insert h, ih, zpow_add₀ (by decide)]

def terms (x : j.Cut) (t : j.Answers k) : ℚ :=
  ∏ o, ((j.bid t).piece o).move.value (j.payload x o)

theorem terms_sum (t : j.Answers k) :
    ∑ x, j.localScore pins x * j.terms x t =
      2 ^ (j.bid t).power * (j.bid t).val pins := by
  simp_rw [terms, Move.value, Finset.prod_mul_distrib, prod_two]
  rw [Bid.val, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => mul_left_comm ..)

variable {B X A r R : ℕ}

theorem batch_row (rate : Expansion.rate A r B ≤ R)
    (valid : k.Valid R) (hm : j.mass k ≤ A * X) (x : j.Cut) :
    Through ((r:ℤ)*X) (∏ o, wireId (j.payload x o))
      (∑ t : j.Answers k, if (j.bid t).Kept B X then j.terms x t else 0) := by
  have h := Expansion.batch (W := X) (fun o => (k.page (j.dem o)).toExpansion)
    (fun o i => ((k.page (j.dem o)).move i).value (j.payload x o)) rate hm
    (fun o => valid _ _)
  exact h

/-- Two-sided batch substitution at all occurrences. -/
theorem batch (rate : Expansion.rate A r B ≤ R)
    (valid : k.Valid R) (hm : j.mass k ≤ A * X) :
    Through ((r:ℤ)*X - (3*j.n.volume : ℕ)) (j.n.eval pins)
      (∑ t : j.Answers k, if (j.bid t).Kept B X
        then 2 ^ (j.bid t).power * (j.bid t).val pins
        else 0) := by
  have row (x : j.Cut) := (j.batch_row rate valid hm x).mul_left
    (by rw [neg_zero]; exact (j.local_dig pins x).intVal.high)
    (j.local_dig pins x).powBd
  have h := Through.sum j.cut_card.le row
  rw [sub_zero, ← j.eval_cut] at h
  simp_rw [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  refine h.congr ?_
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun t _ => ?_)
  by_cases ht : (j.bid t).Kept B X
  · simp only [_root_.ite_eq_left ht]
    exact (j.terms_sum ..).symm
  · simp only [_root_.ite_eq_right ht, mul_zero, Finset.sum_const_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Job
