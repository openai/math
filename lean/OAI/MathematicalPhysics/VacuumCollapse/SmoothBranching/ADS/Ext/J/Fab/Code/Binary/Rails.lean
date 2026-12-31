module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Binary.Dyad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Gear

/-!
# The rows of the binary presentation

The elementary checks in the Tanner code.

* Time and space rails, carrying the roots from cell to cell.
* A string of digit rows per experiment.
* Dummy relations for partners.

Here we build all those rows, verify locality and construct
compatible charges. See ADS ("Phase relations"). We can reuse
the same time port in many digit rows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Binary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Det ZoomCalc

open scoped ZoomCalc.Tablet

/-! ## Packing row entries -/

section
variable {A X : Type}

/-- Up to three individual entries and a run. -/
def pack (a b c : Tag A) (n : ℕ) (d : Tag A) : ℕ → Tag A
  | 0 => a
  | 1 => b
  | 2 => c
  | i+3 => if i < n then d else none

def plus (x : A) : Tag A := some (1,x)
def minus (x : A) : Tag A := some (-1,x)

theorem pack_move (f : A → X) (a b c : Tag A) (n : ℕ) (d : Tag A) (i) :
    (pack a b c n d i).move f =
    pack (a.move f) (b.move f) (c.move f) n (d.move f) i := by
  match i with
  | 0 | 1 | 2 => rfl
  | i+3 => rw [pack,pack]; split <;> rfl

def Seen (P : A → Prop) (t : Tag A) : Prop := ∀ ⦃σ x⦄, t = some (σ,x) → P x

theorem unseen (P : A → Prop) : Seen P none := by rintro _ _ ⟨⟩

theorem seen {P : A → Prop} {x} {σ} (h : P x) : Seen P (some (σ,x)) := by rintro _ _ ⟨⟩; exact h

theorem packed {P : A → Prop} {a b c d} {n i} (ha : Seen P a) (hb : Seen P b)
    (hc : Seen P c) (hd : Seen P d) : Seen P (pack a b c n d i) := by
  match i with
  | 0 => exact ha
  | 1 => exact hb
  | 2 => exact hc
  | i+3 =>
    rw [pack]
    split
    · exact hd
    · exact unseen _

variable [AddCommGroup X] (f : A → X)

theorem act_none : Tag.act none f = 0 := rfl

theorem act_plus (x) : (plus x).act f = f x := one_smul ℤ _

theorem act_minus (x) : (minus x).act f = -f x := neg_one_smul ℤ _

private theorem run (d : Tag A) {n m : ℕ} (h : n ≤ m) :
    ∑ i : Fin m, Tag.act (if i.val < n then d else none) f = n • d.act f := by

  rw [Fin.sum_univ_eq_sum_range (fun i => Tag.act (if i < n then d else none) f)]
  rw [← Finset.sum_subset (Finset.range_mono h)]
  · exact (Finset.sum_congr rfl (fun i hi => congrArg (Tag.act · f)
      (ite_eq_left (Finset.mem_range.mp hi)))).trans (by rw [Finset.sum_const,Finset.card_range])
  · intro i _ hi
    rw [ite_eq_right (fun g => hi (Finset.mem_range.mpr g)),act_none]

theorem sum_pack (a b c d : Tag A) {n m : ℕ} (h : n+3 ≤ m) :
    ∑ i : Fin m, (pack a b c n d i.val).act f =
      a.act f + (b.act f + (c.act f + n • d.act f)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ m)
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  rw [← run f d (Nat.le_of_add_le_add_right h)]
  rfl
end

section
variable {A X R S : Type} [Reps A R] [Reps X S]

theorem plus_lifts {f : X → A} (h : Lifts f) : Lifts (fun x => plus (f x)) :=
  ((LiftsOn.const _).pair h).opt_some

theorem minus_lifts {f : X → A} (h : Lifts f) : Lifts (fun x => minus (f x)) :=
  ((LiftsOn.const _).pair h).opt_some

theorem pack_lifts {a b c d : X → Tag A} {n : X → ℕ} {i : ℕ}
    (ha : Lifts a) (hb : Lifts b) (hc : Lifts c) (hn : Lifts n) (hd : Lifts d) :
    Lifts (fun x => pack (a x) (b x) (c x) (n x) (d x) i) := by
  match i with
  | 0 => exact ha
  | 1 => exact hb
  | 2 => exact hc
  | i+3 => exact (hn.standard (i < ·)).if_then_else hd (.const none)

end

/-! ## Rails, taps and partners -/

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {h : Header s} {t : Ticket h}

namespace Plan
open scoped DPrice

variable (p : Plan t)

abbrev Level := Seg p.L

abbrev Post := p.Cell × Bool ⊕ t.Ex × p.Level

/-- Internal addresses for ports, and also for their defining
relations (or roots). -/
abbrev Node := p.Post × Bool

abbrev rail (i : p.Cell) (b : Bool) : p.Node := (.inl (i,b), false)
abbrev tap (x : t.Ex) (j : p.Level) : p.Node := (.inr (x,j), false)
abbrev mate (a : p.Post) : p.Node := (a, true)

def start : p.Cell := ⟨0,le_rfl,p.count_pos⟩
def top : p.Level := ⟨0,le_rfl,p.L_pos⟩

abbrev root (b) := p.rail p.start b

@[elab_as_elim]
theorem cases {P : p.Node → Prop}
    (u : p.Node) (rail : ∀ i b, P (p.rail i b))
    (tap : ∀ x j, P (p.tap x j)) (mate : ∀ a, P (p.mate a)) : P u := by
  rcases u with ⟨u,_|_⟩
  · rcases u with _|_
    · exact rail _ _
    · exact tap _ _
  · exact mate _

def route {X : Type}
    (r : p.Cell → Bool → X) (d : t.Ex → p.Level → X) (m : p.Post → X) :
    p.Node → X
  | (a,true) => m a
  | (.inl (i,b),false) => r i b
  | (.inr (x,j),false) => d x j

def cell : p.Post → p.Cell
  | .inl (i,_) => i
  | .inr (x,_) => p.seat x

def tag : p.Post → ℕ
  | .inl _ => 0
  | .inr (x,_) => (t.tag x.1).val

abbrev pos (u : p.Node) := p.point (p.cell u.1).val

theorem cell_lifts : Lifts p.cell :=
  .sum_cases (.fst .id) (feed p.lifts (.fst .id))

theorem tag_lifts : Lifts p.tag :=
  .sum_cases (.const _) ((feed p.ht.tag (.fst (.fst .id))).standard Fin.val)

section
variable {A X R S : Type} [Reps A R] [Reps X S]

theorem rail_lifts {i : A → p.Cell} {b : A → Bool} (hi : Lifts i) (hb : Lifts b) :
    Lifts (fun a => p.rail (i a) (b a)) :=
  (hi.pair hb).inl.pair (.const _)

theorem tap_lifts {x : A → t.Ex} {j : A → p.Level} (hx : Lifts x) (hj : Lifts j) :
    Lifts (fun a => p.tap (x a) (j a)) :=
  (hx.pair hj).inr.pair (.const _)

theorem visit {f : A × p.Node → X}
    (r : Lifts (fun y : A × (p.Cell × Bool) => f (y.1,p.rail y.2.1 y.2.2)))
    (d : Lifts (fun y : A × (t.Ex × p.Level) => f (y.1,p.tap y.2.1 y.2.2)))
    (m : Lifts (fun y : A × p.Post => f (y.1,p.mate y.2))) : Lifts f := by
  have h (b : Bool) : Lifts (fun y : A × p.Post => f (y.1,(y.2,b))) := by
    cases b
    · exact switch₂ r d
    · exact m
  refine branch (.snd (.snd .id)) fun b => (feed (h b)
    (.pair (.fst .id) (.fst (.snd .id)))).congr ?_
  intro y hy
  rw [← hy.2]

theorem visit_one {f : p.Node → X}
    (r : Lifts (fun i : p.Cell × Bool => f (p.rail i.1 i.2)))
    (d : Lifts (fun j : t.Ex × p.Level => f (p.tap j.1 j.2)))
    (m : Lifts (fun a => f (p.mate a))) : Lifts f :=
  feed (p.visit (f:=fun z : Unit × p.Node => f z.2)
    (feed r (.snd .id)) (feed d (.snd .id)) (feed m (.snd .id)))
    (.pair (.const ()) .id)

end

theorem prev_ok (i : p.Cell) :
    within p.count (if i = p.start then 0 else i.val - 1) := by
  split
  · exact p.start.property
  · rename_i h
    have g := step (i.property.1.lt_of_ne (fun e => h (Subtype.ext e.symm)))
    exact ⟨le_sub_iff_add_le.mpr g,
      (sub_one_lt _).trans i.property.2⟩

def prev (i : p.Cell) : p.Cell := ⟨_,p.prev_ok i⟩

theorem prev_val {i} (h : i ≠ p.start) : (p.prev i).val = i.val - 1 := ite_eq_right h

theorem prev_lifts : Lifts p.prev :=
  ((LiftsOn.id.eq (.const _)).if_then_else (.const _) ((LiftsOn.val .id).sub (.const _))).subtype_mk _

/-- Not the last digit. -/
abbrev more (j : p.Level) : Prop := j.val + 1 < p.L

theorem next_ok (j : p.Level) :
    within p.L (if p.more j then j.val+1 else 0) := by
  split
  · exact ⟨add_nonneg j.property.1 zero_le_one,by assumption⟩
  · exact p.top.property

def next (j : p.Level) : p.Level := ⟨_,p.next_ok j⟩

theorem next_val {j} (h : p.more j) : (p.next j).val = j.val+1 := ite_eq_left h

theorem last {j} (h : ¬ p.more j) : j.val+1 = p.L :=
  le_antisymm (step j.property.2) (le_of_not_gt h)

theorem more_lifts : Lifts p.more := Zed.lifts_lt ((LiftsOn.val .id).add (.const _)) (.const _)

theorem next_lifts : Lifts p.next :=
  (p.more_lifts.if_then_else ((LiftsOn.val .id).add (.const _)) (.const _)).subtype_mk _

/-! ## The fractional tap -/

theorem level_ok (j : p.Level) : OK j.val := p.ok.down j.property.1 j.property.2.le

def frac (x : t.Ex) (j : p.Level) := p.fraction (t.tone x.1) j.val

def digit (x : t.Ex) (j : p.Level) : Zed :=
  ⟨p.bit (t.tone x.1) j.val, p.bit_int _ (p.level_ok j)⟩

theorem digit_cases (x j) : p.digit x j = 0 ∨ p.digit x j = 1 ∨ p.digit x j = -1 :=
  (p.bit_cases _ (p.level_ok j)).imp Zed.ext (Or.imp Zed.ext Zed.ext)

theorem digit_eq (x j) :
    (p.digit x j).val = 2 * p.frac x j - if p.more j then p.frac x (p.next j) else 0 := by
  dsimp only [digit,frac,Clock.bit]
  split
  · rw [p.next_val (by assumption)]
  · rw [p.last (by assumption), p.fraction_end]

section
variable {A R : Type} [Reps A R] {x : A → t.Ex} {j : A → p.Level}

theorem frac_lifts (hx : Lifts x) (hj : Lifts j) :
    Lifts (fun a => p.frac (x a) (j a)) :=
  p.fraction_lifts (feed p.ht.tone hx.fst) hj.val (fun _ => p.level_ok _)

theorem digit_lifts (hx : Lifts x) (hj : Lifts j) :
    Lifts (fun a => p.digit (x a) (j a)) := by
  apply Zed.lifts_val_iff.mp
  simp only [digit_eq]
  exact ((LiftsOn.const _).mul (p.frac_lifts hx hj)).sub ((feed p.more_lifts hj).if_then_else
    (p.frac_lifts hx (feed p.next_lifts hj)) (.const _))
end

/-! ## Row programming -/

def bal (x : t.Ex) (j : p.Level) : Tag p.Node :=
  let t := p.rail (p.seat x) false
  if p.digit x j = 1 then minus t else if p.digit x j = -1 then plus t else none

/-- Rail relation: difference along the rail, also subtracting
the preceding time charge when on the space rail. At the starting
cell this instead reads out the root. -/
def tie (i : p.Cell) (b : Bool) : ℕ → Tag p.Node :=
  pack (plus (p.rail i b))
    (if i = p.start then none else minus (p.rail (p.prev i) b))
    (if i = p.start ∨ b = false then none else minus (p.rail (p.prev i) false))
    0 none

/-- One halving. -/
def half (x : t.Ex) (j : p.Level) : ℕ → Tag p.Node :=
  pack (plus (p.tap x j)) (plus (p.tap x j))
    (if p.more j then minus (p.tap x (p.next j)) else none)
    1 (p.bal x j)

def offset (a : p.Post) : ℕ → Tag p.Node :=
  pack (plus (p.mate a)) none none (p.tag a) (minus (p.rail (p.cell a) true))

def row (u : p.Node) (i : Lane s) : Tag p.Node :=
  p.route p.tie p.half p.offset u i.val

theorem bal_zero {x j} (h : p.digit x j = 0) : p.bal x j = none := by simp [bal,h]

private theorem bal_lifts : Lifts (Function.uncurry p.bal) := by
  have a : Lifts (fun y : t.Ex × p.Level => p.rail (p.seat y.1) false) :=
    p.rail_lifts (feed p.lifts (.fst .id)) (.const _)
  have d : Lifts (fun y : t.Ex × p.Level => p.digit y.1 y.2) := p.digit_lifts (.fst .id) (.snd .id)
  exact (d.eq (.const _)).if_then_else (minus_lifts a)
    ((d.eq (.const _)).if_then_else (plus_lifts a) (.const _))

theorem row_lifts : Lifts p.row := by
  refine LiftsOn.pi fun i => p.visit_one ?_ ?_ ?_
  · refine pack_lifts (plus_lifts (p.rail_lifts (.fst .id) (.snd .id))) ?_ ?_ (.const _) (.const _)
    · exact ((LiftsOn.fst .id).eq (.const _)).if_then_else (.const _)
        (minus_lifts (p.rail_lifts (feed p.prev_lifts (.fst .id)) (.snd .id)))
    · exact (((LiftsOn.fst .id).eq (.const _)).or ((LiftsOn.snd .id).eq (.const _))).if_then_else (.const _)
        (minus_lifts (p.rail_lifts (feed p.prev_lifts (.fst .id)) (.const _)))
  · have t := plus_lifts (p.tap_lifts (.fst .id) (.snd .id))
    exact pack_lifts t t ((feed p.more_lifts (.snd .id)).if_then_else
      (minus_lifts (p.tap_lifts (.fst .id) (feed p.next_lifts (.snd .id)))) (.const _)) (.const _) p.bal_lifts
  · exact pack_lifts (plus_lifts (.pair .id (.const _))) (.const _) (.const _) p.tag_lifts
      (minus_lifts (p.rail_lifts p.cell_lifts (.const _)))

theorem adjacent (u i) : Seen (fun v => Shadows (p.pos v - p.pos u) 0) (p.row u i) := by
  have self (i : p.Cell) : Shadows (p.point i.val - p.point i.val) 0 := by
    rw [sub_self]; exact .zero
  cases u using p.cases with
  | rail j b =>
    have e : Shadows (p.point (p.prev j).val - p.point j.val) 0 := by
      by_cases h : j = p.start
      · have : p.prev j = j := Subtype.ext (by simp [prev,h,start])
        rw [this]; exact self j
      rw [p.diff, p.prev_val h, Zed.val_sub,Zed.val_one,
        sub_right_comm,sub_self,zero_sub,neg_one_mul]
      simpa only [neg_zero] using p.gap_slow.small.neg
    refine packed (seen (self j)) ?_ ?_ (unseen _)
    · split
      · exact unseen _
      · exact seen e
    · split
      · exact unseen _
      · exact seen e
  | tap x j =>
    have e := self (p.seat x)
    refine packed (seen e) (seen e) ?_ ?_
    · split
      · exact seen e
      · exact unseen _
    · simp only [bal]
      split
      · exact seen e
      split
      · exact seen e
      · exact unseen _
  | mate a =>
    exact packed (seen (self (p.cell a))) (unseen _) (unseen _) (seen (self (p.cell a)))

/-! ## Reading -/

private theorem spare (s : Stage) : s.m.v 230.091 + 4 ≤ s.m.v 230.092 := by
  have : s.v 230.091 + 4 ≤ s.v 230.092 := by eprice []
  exact_mod_cast this

private theorem enough (s : Stage) : 4 ≤ s.m.v 230.092 :=
  (Nat.le_add_left _ _).trans (spare s)

theorem tag_le (a) : p.tag a ≤ s.m.v 230.091 := by
  cases a
  · exact Nat.zero_le _
  · exact Fin.isLt _ |>.le

section
variable {X : Type} [AddCommGroup X]

def read (f : p.Node → X) (u : p.Node) : X := ∑ i, (p.row u i).act f

variable (f : p.Node → X)

private theorem rail_line (i b) :
    p.read f (p.rail i b) =
    f (p.rail i b) +
      (Tag.act (if i = p.start then none else minus (p.rail (p.prev i) b)) f +
      Tag.act (if i = p.start ∨ b = false then none else minus (p.rail (p.prev i) false)) f) := by
  change ∑ j : Lane s, (p.tie i b j.val).act f = _
  unfold tie
  rw [sum_pack, act_plus, zero_smul, add_zero]
  exact le_trans (by decide) (enough s)

theorem read_root (b) : p.read f (p.root b) = f (p.root b) := by
  rw [root,rail_line,ite_eq_left rfl,ite_eq_left (.inl rfl),act_none,add_zero,add_zero]

theorem read_rail {i} (h : i ≠ p.start) (b) :
    p.read f (p.rail i b) =
    f (p.rail i b) - f (p.rail (p.prev i) b) -
      if b = false then 0 else f (p.rail (p.prev i) false) := by
  rw [rail_line,ite_eq_right h,act_minus,sub_eq_add_neg,sub_eq_add_neg, add_assoc]
  simp only [h, false_or]
  split
  · rw [act_none, neg_zero]
  · rw [act_minus]

variable [Module K X]

private theorem bal_act (x j) :
    (p.bal x j).act f = -((p.digit x j).val • f (p.rail (p.seat x) false)) := by
  rcases p.digit_cases x j with g|g|g
  · rw [p.bal_zero g, act_none,g,Zed.val_zero,zero_smul,neg_zero]
  · simp only [bal,g, ↓reduceIte, act_minus,Zed.val_one,one_smul]
  · have : (-1 : Zed) ≠ 1 := (neg_neg_of_pos zero_lt_one).trans zero_lt_one |>.ne
    simp only [bal,g,this, ↓reduceIte,act_plus,Zed.val_neg,Zed.val_one,neg_smul,one_smul,neg_neg]

theorem read_tap (x j) :
    p.read f (p.tap x j) = (2 : K) • f (p.tap x j) -
      (if p.more j then f (p.tap x (p.next j)) else 0) -
      (p.digit x j).val • f (p.rail (p.seat x) false) := by
  change ∑ i : Lane s, (p.half x j i.val).act f = _
  unfold half
  rw [sum_pack, act_plus, one_smul,bal_act,two_smul K,
    sub_eq_add_neg,sub_eq_add_neg,← add_assoc,← add_assoc]
  · split
    · rw [act_minus]
    · rw [act_none,neg_zero]
  · exact enough s

theorem read_mate (a) :
    p.read f (p.mate a) = f (p.mate a) - (p.tag a : K) • f (p.rail (p.cell a) true) := by
  change ∑ i : Lane s, (p.offset a i.val).act f = _
  unfold offset
  rw [sum_pack, act_plus,act_none,act_minus,smul_neg,zero_add,zero_add,
    sub_eq_add_neg,Nat.cast_smul_eq_nsmul]
  exact (Nat.add_le_add (p.tag_le a) (by decide)).trans (spare s)
end

/-- After subtracting a particular solution fed by the time rail,
tap rows are unadorned halving constraints. -/
theorem residual {X : Type} [AddCommGroup X] [Module K X] (f : p.Node → X) (x : t.Ex)
    (g : p.Level → X)
    (h : ∀ j, f (p.tap x j) - p.frac x j • f (p.rail (p.seat x) false) = g j)
    (j) :
    p.read f (p.tap x j) = (2 : K) • g j - if p.more j then g (p.next j) else 0 := by
  rw [read_tap, digit_eq, ← h, smul_sub, ← mul_smul]
  split
  · rw [← h (p.next j), sub_smul, sub_sub_sub_comm]
  · rw [sub_zero,sub_zero,sub_zero]

/-! ## Charged ports -/

abbrev temporal : Freq := (p.time,0)
def spatial (i : p.Cell) := p.space + i.val.val • p.temporal

def charge : p.Node → Freq :=
  p.route (fun i b => if b = false then p.temporal else p.spatial i)
    (fun x j => p.frac x j • p.temporal)
    (fun a => (p.tag a : K) • p.spatial (p.cell a))

theorem charge_tap (x j) :
    p.charge (p.tap x j) = p.frac x j • p.temporal := rfl

theorem charge_lifts : Lifts p.charge := by
  have s : Lifts p.spatial :=
    (LiftsOn.const _).add ((Zed.lifts_val_iff.mpr (.val .id)).smul (.const _))
  exact p.visit_one
    (((LiftsOn.snd .id).eq (.const _)).if_then_else (.const _) (feed s (.fst .id)))
    ((p.frac_lifts (.fst .id) (.snd .id)).smul (.const _))
    ((p.tag_lifts.standard (Nat.cast : ℕ → K)).smul (feed s p.cell_lifts))

theorem cancel (u) (g : ∀ b, u ≠ p.root b) : p.read p.charge u = 0 := by
  cases u using p.cases with
  | mate a => rw [read_mate]; exact sub_self _
  | tap x j =>
    rw [p.residual _ _ (fun _ => 0) (fun _ => sub_self _),smul_zero,ite_self,sub_self]
  | rail i b =>
    have hi : i ≠ p.start := by rintro rfl; exact g b rfl
    rw [read_rail _ _ hi]
    cases b
    · rw [ite_eq_left rfl, sub_zero]; exact sub_self _
    · change p.spatial i - p.spatial (p.prev i) - p.temporal = _
      rw [spatial,spatial, add_sub_add_left_eq_sub, ← sub_smul,
        p.prev_val hi,Zed.val_sub,Zed.val_one, sub_sub_cancel,one_smul,sub_self]

theorem b_space (i) :
    lab s (p.spatial i) = (p.point i.val * h.q, h.q) := by
  rw [spatial,lab_add,lab_mul,p.lab_space,p.lab_time]
  apply Prod.ext
  · change _ + _ * _ = (p.origin + _) * _
    rw [add_mul,mul_assoc]
  · change h.q + _ * 0 = _
    rw [mul_zero,add_zero]

theorem b_tap (x j) :
    lab s (p.charge (p.tap x j)) = (p.frac x j * (p.gap*h.q),0) := by
  rw [charge_tap,lab_mul,p.lab_time]
  exact Prod.ext rfl (mul_zero _)

theorem mate_site (a) :
    (lab s (p.charge (p.mate a))).site (p.pos (p.mate a)) = (0, (p.tag a : K) * h.q) := by
  change (lab s ((p.tag a : K) • p.spatial (p.cell a))).site _ = _
  rw [lab_mul,b_space]
  refine Prod.ext ?_ rfl
  change (p.tag a : K) * (p.pos (p.mate a) * _) - p.pos (p.mate a) * (_ * _) = 0
  rw [mul_left_comm,sub_self]

theorem area :
    let a := lab s (p.charge (p.root false))
    let b := lab s (p.charge (p.root true))
    Low (s.fy 100) (a.b * b.q - a.q * b.b) := by
  change Low _ ((lab s p.temporal).b * (lab s (p.spatial _)).q - (lab s p.temporal).q * _)
  rw [p.lab_time,p.b_space]
  change Low _ (p.gap * h.q * h.q - 0 * _)
  rw [zero_mul,sub_zero]
  dprice s.weight_pos [p.b_time_price,p.q_price]

private theorem weak_zero (s : Stage) : Shadows ((0:K) / s.n) 0 := by rw [zero_div]; exact .zero

private theorem weak_mul {x y : K} (hx : Limited x) (hy : Shadows (y / s.n) 0) :
    Shadows ((x*y) / s.n) 0 := by
  obtain ⟨_,h⟩ := hx
  rw [mul_div_assoc]
  simpa only [mul_zero] using h.mul hy

theorem frac_limited (x j) : Limited (p.frac x j) :=
  Limited.one.of_abs_le ((p.fraction_bound ..).trans (by norm_num))

theorem weak (u) :
    let z := (lab s (p.charge u)).site (p.pos u)
    Shadows (z.b / s.n) 0 ∧ Shadows (z.q / s.n) 0 := by
  have t := weak_mul p.gap_slow.small.limited p.hh.small
  cases u using p.cases with
  | rail i b =>
    cases b
    · rw [show p.charge (p.rail i false) = p.temporal from rfl,p.lab_time]
      refine ⟨?_,weak_zero s⟩
      change Shadows ((_ - _ * 0)/_) _
      rw [mul_zero,sub_zero]
      exact t
    · rw [show p.charge (p.rail i true) = p.spatial i from rfl,p.b_space]
      refine ⟨?_,p.hh.small⟩
      change Shadows ((p.point i.val * h.q - p.point i.val * h.q)/_) _
      rw [sub_self]
      exact weak_zero _
  | tap x j =>
    rw [p.b_tap]
    refine ⟨?_,weak_zero s⟩
    change Shadows ((_ - _ * 0)/_) _
    rw [mul_zero,sub_zero]
    exact weak_mul (p.frac_limited ..) t
  | mate a =>
    rw [mate_site]
    exact ⟨weak_zero s,weak_mul (Shadows.natCast _).limited p.hh.small⟩

private theorem mesh_time {x : K} (hx : IntK (x / s.mesh)) : s.OnMesh (x,0) :=
  ⟨hx, by change IntK (0 / _); rw [zero_div]; exact .zero⟩

private theorem mesh_add {x y} (hx : s.OnMesh x) (hy : s.OnMesh y) :
    s.OnMesh (x+y) := by
  simp only [Clk.OnMesh,Prod.fst_add, Prod.snd_add, add_div]
  exact ⟨hx.1.add hy.1,hx.2.add hy.2⟩

private theorem mesh_mul {x y} (hx : IntK x) (hy : s.OnMesh y) : s.OnMesh (x • y) := by
  simp only [Clk.OnMesh,Prod.smul_fst, Prod.smul_snd, smul_eq_mul,mul_div_assoc]
  exact ⟨hx.mul hy.1,hx.mul hy.2⟩

theorem on_mesh (u) : s.OnMesh (p.charge u) := by
  have t := mesh_time p.time_int
  have z (i) : s.OnMesh (p.spatial i) := mesh_add p.mesh (mesh_mul i.val.int t)
  cases u using p.cases with
  | rail i b =>
    cases b
    · exact t
    · exact z i
  | mate a => exact mesh_mul (.natCast _) (z _)
  | tap x j =>
    rw [p.charge_tap]
    change s.OnMesh (_, _ * 0)
    rw [mul_zero]
    exact mesh_time (p.fraction_mesh _ (p.level_ok j))

/-! ## The significant chain -/

abbrev Bin := Seg p.B
abbrev Socket := Option p.Bin

/-- Attach the significant rows at these levels. -/
def rowLevel (j : p.Bin) : p.Level := ⟨j.val,j.property.1,j.property.2.trans p.b_lt⟩

theorem more_rowLevel (j) : p.more (p.rowLevel j) :=
  (step j.property.2).trans_lt p.b_lt

theorem rows_lift : Lifts p.rowLevel := (LiftsOn.val .id).subtype_mk _

theorem rows_inj : Function.Injective p.rowLevel :=
  fun _ _ e => Subtype.ext (congrArg (fun z : p.Level => z.val) e)

/-- Pair addresses include one more level. We put the successor
tap at the socket indexed by the preceding row. -/
def socket : p.Socket → p.Level
  | none => p.top
  | some j => p.next (p.rowLevel j)

theorem socket_some (j) : (p.socket (some j)).val = j.val + 1 :=
  p.next_val (p.more_rowLevel j)

theorem socket_le (k) : (p.socket k).val ≤ p.B := by
  cases k with
  | none => exact p.b_pos.le
  | some j => rw [socket_some]; exact step j.property.2

theorem socket_lifts : Lifts p.socket := opt (feed p.next_lifts p.rows_lift)

theorem socket_inj : Function.Injective p.socket := by
  have h (j) : p.socket none ≠ p.socket (some j) := by
    intro e
    have := p.socket_some j
    rw [← e] at this
    exact (add_pos_of_nonneg_of_pos j.property.1 zero_lt_one).ne this
  rintro (_|j) (_|l) e
  · rfl
  · exact (h l e).elim
  · exact (h j e.symm).elim
  · exact congrArg _ (Subtype.ext (add_right_cancel (by rw [← p.socket_some j,e,p.socket_some l])))

theorem lead_exists :
    ∃ f : p.Bin → p.Socket, Lifts f ∧ ∀ j, p.socket (f j) = p.rowLevel j := by
  obtain ⟨f,h,k⟩ := LiftsOn.skolem_tab
    (P := fun y : p.Bin × p.Socket => p.socket y.2 = p.rowLevel y.1) (U := Set.univ)
    ((feed p.socket_lifts (.snd .id)).eq (feed p.rows_lift (.fst .id)))
  refine ⟨f,h,fun j => k j (Set.mem_univ _) ?_⟩
  rcases j.property.1.eq_or_lt with e|e
  · exact ⟨none,Subtype.ext e⟩
  let i : p.Bin :=
    ⟨j.val-1,le_sub_iff_add_le.mpr (step e),(sub_one_lt _).trans j.property.2⟩
  exact ⟨some i,Subtype.ext ((p.socket_some i).trans (sub_add_cancel _ _))⟩

def lead : p.Bin → p.Socket := p.lead_exists.choose

def link (j : p.Bin) (i : Lane s) :=
  pack (plus (p.lead j)) (plus (p.lead j)) (minus (some j)) 1 none i.val

theorem link_lifts : Lifts p.link :=
  .pi (fun _ =>
    let h := plus_lifts p.lead_exists.choose_spec.1
    pack_lifts h h (minus_lifts (.opt_some .id)) (.const _) (.const _))

abbrev active (x : t.Ex) (k) := p.tap x (p.socket k)
abbrev key (x : t.Ex) (j) := p.tap x (p.rowLevel j)

theorem chain (x j i) :
    p.row (p.key x j) i = (p.link j i).move (p.active x) := by
  have z : p.digit x (p.rowLevel j) = 0 :=
    Zed.ext (p.bit_zero (p.ht.need _) j.property.1 j.property.2)
  change p.half x (p.rowLevel j) i.val = _
  rw [half,ite_eq_left (p.more_rowLevel j),p.bal_zero z,link,pack_move]
  have g : (plus (p.lead j)).move (p.active x) = plus (p.key x j) :=
    congrArg (fun k => plus (p.tap x k)) (p.lead_exists.choose_spec.2 j)
  rw [g]
  rfl

theorem frac_price (x k) : Price (s.fy 0.4) (p.frac x (p.socket k)) :=
  p.fraction_price (p.ht.need _) (p.socket k).property.1 (p.socket_le k)

theorem tiny (x k) :
    (lab s (p.charge (p.active x k))).q = 0 ∧ Price (s.fy 0.2) (lab s (p.charge (p.active x k))).b := by
  rw [active, b_tap]
  refine ⟨rfl,?_⟩
  dsimp only [Coord.b]
  dprice s.weight_pos [p.frac_price x k,p.b_time_price]

theorem tone (x : t.Ex) : p.charge (p.active x none) = (s.sound (t.tone x.1),0) := by
  rw [active,charge_tap]
  have : p.frac x (p.socket none) = p.ratio (t.tone x.1) :=
    p.fraction_zero (p.ht.need _)
  rw [this]
  exact Prod.ext (p.ratio_mul _) (mul_zero _)

theorem tone_eq {x y : t.Ex} (h : t.tone x.1 = t.tone y.1) (k) :
    p.charge (p.active x k) = p.charge (p.active y k) := by
  simp only [active,charge_tap,frac,h]

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Binary
