module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Chimes
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Long words: the packet rank and price wallet

For the price estimate with a long set of marked like-signed legs (ADS,
the estimate on marked fields in the long belt argument). We need to
count costly inversions even in a word with wrong-sign legs. This file
isolates a short monotonicity argument on packet momenta by which such
costs are amortized.

A mixed momentum may have either sign of axial frequency `q`, or even
zero. On adding a pure momentum, passage through zero or change of
sign can only be upwards. While staying in a fixed nonzero sign class,
we use subadditivity of the quadratic-over-linear `height`; in the
case of characteristic tangency, we *gain an alignment* with a marked
leg, so tangency errors cannot accumulate either. The nine values
of `rank` suffice.

Here and throughout this argument, comparisons and alignments of
momenta are at residue (modulo strictly positive price). We phrase
them directly in K. Packet momenta have already been normalized and
signed to the orientation of the positive markings.

The main rules here are `Cone.advance` (rank argument),
`Paid.merge` (amortization), `Window.Wallet.mul` (application with
actual packets) and `Window.Wallet.convolution` (slow-tone summation).
The currency is measured in price and *required* valuation thresholds;
positive savings mean a stronger estimate.

We also derive the geometry giving the marking schemes (see
`Place`, `Marking`), tax on cells (`Award.Levy`), and near inversion
rule (`Expense.transit`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prim

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith
section

open ZoomCalc

variable [Zoom]

/-- Strict residue positivity (meaningful also for large numbers). -/
structure Up (a : K) : Prop where
  low : Low 0 a
  pos : 0 < a

namespace Up

variable {a b : K}

theorem tri (a : K) : Up a ∨ High 0 a ∨ Up (-a) := by
  by_cases h : Low 0 a
  · rcases h.ne_zero.lt_or_gt with e|e
    · exact .inr (.inr ⟨h.neg, neg_pos.mpr e⟩)
    · exact .inl ⟨h, e⟩
  · exact .inr (.inl (not_low_iff.mp h))

theorem not_neg (ha : Up a) (ha' : Up (-a)) : False :=
  ha.pos.asymm (neg_pos.mp ha'.pos)

theorem mono (ha : Up a) (hab : a ≤ b) : Up b :=
  ⟨ha.low.of_abs_le
    ((abs_of_pos ha.pos).le.trans (hab.trans (le_abs_self b))),
   ha.pos.trans_le hab⟩

theorem add (ha : Up a) (hb : Up b) : Up (a + b) :=
  ha.mono (le_add_of_nonneg_right hb.pos.le)

theorem add_high (ha : Up a) (hb : High 0 b) : Up (a + b) := by
  have h := hb.abs_lt ha.low
  rw [abs_of_pos ha.pos] at h
  exact ⟨ha.low.add hb, neg_lt_iff_pos_add'.mp (abs_lt.mp h).1⟩

theorem move (ha : Up a) (h : High 0 (b-a)) : Up b := by
  simpa only [add_sub_cancel] using ha.add_high h

theorem congr (h : High 0 (a-b)) : Up a ↔ Up b :=
  ⟨(·.move h.sub_symm), (·.move h)⟩

end Up

/-- Residue nonpositive. -/
def Down (a : K) : Prop := ¬ Up a

namespace Down

variable {a b : K}

theorem of_high (h : High 0 a) : Down a := fun e => e.low h

theorem of_neg (h : Up (-a)) : Down a := fun e => e.not_neg h

theorem of_nonpos (h : a ≤ 0) : Down a := fun e => e.pos.not_ge h

theorem cases (ha : Down a) : High 0 a ∨ Up (-a) := (Up.tri a).resolve_left ha

theorem high (ha : Down a) (ha' : Down (-a)) : High 0 a := ha.cases.resolve_right ha'

theorem add (ha : Down a) (hb : Down b) : Down (a+b) := by
  rcases hb.cases with g|g
  · exact mt (Up.congr (show High 0 (a+b-a) by rwa [add_sub_cancel_left])).mp ha
  · exact fun h => ha (by simpa only [←sub_eq_add_neg, add_sub_cancel_right] using h.add g)

theorem split (ha : Down a) (hb : Down b) (h : High 0 (a+b)) :
    High 0 a ∧ High 0 b := by
  have hna := hb.add (.of_high h.neg)
  rw [←sub_eq_add_neg, sub_add_eq_sub_sub_swap, sub_self, zero_sub] at hna
  exact ⟨ha.high hna, by simpa only [add_sub_cancel_left] using h.sub (ha.high hna)⟩

end Down

/-- Values of the relevant plane coefficients at one position:
`w` the weight 1/A², `b` the cross coefficient (with factor 2),
`c` the UU coefficient of inverse metric. -/
structure Cone where
  w : K
  b : K
  c : K

namespace Cone

abbrev Good (C : Cone) : Prop := Up C.w

def height (C : Cone) (k : X4) : K :=
  C.w * (k 0 ^ 2 / k 1) + k 2 ^ 2 / k 1 +
    (C.b * k 0 + C.c * k 1 + 2 * k 3)

def pitch (k : X4) : K := k 0 / k 1

variable {C : Cone} {k l : X4}

def weight (k l : X4) : K := k 1 * l 1 / (k 1 + l 1)

def gap (C : Cone) (k l : X4) : K :=
  weight k l * (C.w * (pitch k - pitch l)^2 + (k 2 / k 1 - l 2 / l 1)^2)

private theorem variance (a b x y : K) (ha : a ≠ 0) (hb : b ≠ 0) (hs : a+b ≠ 0) :
    (x+y)^2 / (a+b) = x^2/a + y^2/b - a*b/(a+b) * (x/a - y/b)^2 := by
  field_simp
  ring

theorem height_add (C : Cone) (ha : k 1 ≠ 0) (hb : l 1 ≠ 0)
    (hs : (k+l) 1 ≠ 0) :
    C.height (k+l) = C.height k + C.height l + - C.gap k l := by
  simp only [height, gap, pitch, weight, Pi.add_apply,
    variance _ _ _ _ ha hb hs]
  ring

theorem gap_nonneg (hC : C.Good) (hw : Up (weight k l)) :
    0 ≤ C.gap k l :=
  mul_nonneg hw.pos.le (add_nonneg (mul_nonneg hC.pos.le (sq_nonneg _))
    (sq_nonneg _))

theorem eq_pitch (hC : C.Good) (hw : Up (weight k l)) (hg : High 0 (C.gap k l)) :
    High 0 (pitch k - pitch l) := by
  by_contra h
  have low : Low 0 ((pitch k - pitch l)^2) := by
    simpa only [mul_zero] using Low.pow h 2
  have hwlow : Low 0 (C.w * (pitch k - pitch l)^2) := by
    simpa only [add_zero] using hC.low.mul low
  have pos : Up (C.w * (pitch k - pitch l)^2) := ⟨hwlow,
    lt_of_le_of_ne (mul_nonneg hC.pos.le (sq_nonneg _)) hwlow.ne_zero.symm⟩
  have lg := hw.low.mul
    (pos.mono (le_add_of_nonneg_right (sq_nonneg (k 2 / k 1 - l 2 / l 1)))).low
  rw [add_zero] at lg
  exact lg hg

theorem pitch_add (ha : k 1 ≠ 0) (hb : l 1 ≠ 0) (hs : (k+l) 1 ≠ 0) :
    pitch (k+l) - pitch l = (k 1 / (k+l) 1) * (pitch k - pitch l) := by
  simp only [pitch, Pi.add_apply] at *
  field_simp
  ring

/-- In the range of the variance argument, stay in a common sign class. -/
structure Same (k l : X4) : Prop where
  pk : Price 0 (k 1)
  pl : Price 0 (l 1)
  up : Up (l 1)
  sign : Up (k 1) ∨ Up (- (k+l) 1)

namespace Same

theorem signs (h : Same k l) :
    (Up (k 1) ∧ Up ((k+l) 1)) ∨ (Up (- k 1) ∧ Up (- (k+l) 1)) := by
  rcases h.sign with e|e
  · exact .inl ⟨e, e.add h.up⟩
  · exact .inr ⟨by simpa [neg_add] using e.add h.up, e⟩

theorem low (h : Same k l) : Low 0 (k 1) :=
  h.signs.elim (·.1.low) (low_neg_iff.mp <| ·.1.low)

theorem low_add (h : Same k l) : Low 0 ((k+l) 1) :=
  h.signs.elim (·.2.low) (low_neg_iff.mp <| ·.2.low)

theorem weight_up (h : Same k l) : Up (weight k l) := by
  constructor
  · simpa only [weight, add_zero, sub_zero] using
      (h.low.mul h.up.low).div (h.pk.add h.pl) h.low_add.ne_zero
  · rcases h.signs with s|s
    · exact div_pos (mul_pos s.1.pos h.up.pos) s.2.pos
    · exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
        (neg_pos.mp s.1.pos) h.up.pos) (neg_pos.mp s.2.pos)

theorem cone (h : Same k l) (g : C.Good)
    (hk : Down (C.height k)) (hl : Down (C.height l)) :
    Down (C.height (k+l)) := by
  rw [C.height_add h.low.ne_zero h.up.low.ne_zero h.low_add.ne_zero]
  exact (hk.add hl).add (.of_nonpos (neg_nonpos.mpr (gap_nonneg g h.weight_up)))

theorem tie (h : Same k l) (g : C.Good)
    (hk : Down (C.height k)) (hl : Down (C.height l))
    (ht : High 0 (C.height (k+l))) :
    High 0 (C.height k) ∧ High 0 (C.height l) ∧
      High 0 (pitch k - pitch l) ∧ High 0 (pitch (k+l) - pitch l) := by
  rw [C.height_add h.low.ne_zero h.up.low.ne_zero h.low_add.ne_zero] at ht
  obtain ⟨hs, hg⟩ := (hk.add hl).split
    (.of_nonpos (neg_nonpos.mpr (gap_nonneg g h.weight_up))) ht
  obtain ⟨h₁, h₂⟩ := hk.split hl hs
  have hp := eq_pitch g h.weight_up (high_neg_iff.mp hg)
  refine ⟨h₁, h₂, hp, ?_⟩
  rw [pitch_add h.low.ne_zero h.up.low.ne_zero h.low_add.ne_zero]
  simpa only [sub_zero, add_zero] using (h.pk.div h.low_add).mul_high hp

end Same

/-! ## Pure packets and marking -/

variable {P Q : Set K}

def Sep (P Q : Set K) : Prop := ∀ a ∈ P, ∀ b ∈ Q, Low 0 (a-b)

theorem Sep.symm (h : Sep P Q) : Sep Q P :=
  fun a ha b hb g => h b hb a ha g.sub_symm

def Aligned (P : Set K) (k : X4) : Prop := ∃ a ∈ P, High 0 (pitch k - a)

theorem Aligned.mono (h : Aligned P k) (hp : High 0 (pitch l - pitch k))
    (hsub : P ⊆ Q) : Aligned Q l :=
  let ⟨a, ha, hpa⟩ := h
  ⟨a, hsub ha, hp.sub_trans hpa⟩

theorem Sep.not_both (h : Sep P Q) (hp : High 0 (pitch k - pitch l))
    (hl : Aligned Q l) (hk : Aligned P k) : False :=
  let ⟨a, ha, hpa⟩ := hk
  let ⟨b, hb, hpb⟩ := hl
  h a ha b hb (hpa.sub_symm.sub_trans (hp.sub_trans hpb))

structure Charged (C : Cone) (P : Set K) (k : X4) : Prop where
  up : Up (k 1)
  height : Down (C.height k)
  align : High 0 (C.height k) → Aligned P k

/-- Potentially costly inversion. Include all zero axial residue. -/
def Costly (C : Cone) (k : X4) : Prop := High 0 (k 1) ∨ High 0 (C.height k)

theorem Charged.merge (hk : C.Charged P k) (hl : C.Charged Q l)
    (pk : Price 0 (k 1)) (pl : Price 0 (l 1))
    (g : C.Good) (sep : Sep P Q) :
    C.Charged (P ∪ Q) (k+l) ∧ ¬ C.Costly (k+l) := by
  have h : Same k l := ⟨pk, pl, hl.up, .inl hk.up⟩
  have nn (ht : High 0 (C.height (k+l))) : False :=
    let ⟨hk', hl', hp, _⟩ := h.tie g hk.height hl.height ht
    sep.not_both hp (hl.align hl') (hk.align hk')
  exact ⟨⟨hk.up.add hl.up, h.cone g hk.height hl.height, (nn · |>.elim)⟩,
    (·.elim h.low_add nn)⟩

/-! ## Amortizing mixed packets -/

open Classical

/-- Rank in a nonzero sign class. -/
def level (C : Cone) (P : Set K) (k : X4) : ℕ :=
  if High 0 (C.height k) then if Aligned P k then 2 else 1
  else if Down (C.height k) then 3 else 0

def rank (C : Cone) (P : Set K) (k : X4) : ℕ :=
  if High 0 (k 1) then 4
  else if Up (k 1) then 5 + C.level P k else C.level P k

theorem level_le (C : Cone) (P : Set K) (k : X4) : C.level P k ≤ 3 := by
  unfold level; split_ifs <;> decide

theorem rank_le (C : Cone) (P : Set K) (k : X4) : C.rank P k ≤ 8 := by
  have := C.level_le P k
  unfold rank; split_ifs <;> omega

theorem rank_zero (C : Cone) (P : Set K) (h : High 0 (k 1)) :
    C.rank P k = 4 := ite_eq_left h

theorem rank_pos (C : Cone) (P : Set K) (h : Up (k 1)) :
    C.rank P k = 5 + C.level P k := by
  rw [rank, ite_eq_right h.low, ite_eq_left h]

theorem rank_neg (C : Cone) (P : Set K) (h : Up (- k 1)) :
    C.rank P k = C.level P k := by
  rw [rank, ite_eq_right (low_neg_iff.mp h.low), ite_eq_right (Down.of_neg h)]

theorem Same.advance (h : Same k l) (g : C.Good)
    (sep : Sep P Q) (hl : C.Charged Q l) :
    C.rank P k + (if C.Costly (k+l) then 1 else 0)
      ≤ C.rank (P ∪ Q) (k+l) := by
  suffices C.level P k + (if C.Costly (k+l) then 1 else 0)
      ≤ C.level (P ∪ Q) (k+l) by
    rcases h.signs with s|s
    · rw [C.rank_pos _ s.1, C.rank_pos _ s.2, add_assoc]
      exact Nat.add_le_add_left this 5
    · rwa [C.rank_neg _ s.1, C.rank_neg _ s.2]
  by_cases hd : Down (C.height k)
  · split
    · rename_i hc
      have ht := hc.resolve_left h.low_add
      obtain ⟨hk, hl', hp, ha⟩ := h.tie g hd hl.height ht
      have ha' := hl.align hl'
      rw [level, ite_eq_left hk, ite_eq_right (sep.not_both hp ha'),
        level, ite_eq_left ht, ite_eq_left (ha'.mono ha Set.subset_union_right)]
    · rename_i hc
      have ht : ¬ High 0 (C.height (k+l)) := fun e => hc (.inr e)
      rw [level.eq_def C _ (k+l), ite_eq_right ht, ite_eq_left (h.cone g hd hl.height), add_zero]
      exact C.level_le _ _
  · have hn : ¬ High 0 (C.height k) := mt Down.of_high hd
    rw [level, ite_eq_right hn, ite_eq_right hd, zero_add]
    split
    · rename_i hc
      rw [level, ite_eq_left (hc.resolve_left h.low_add)]
      split <;> decide
    · exact Nat.zero_le _

theorem advance (g : C.Good) (sep : Sep P Q)
    (pk : Price 0 (k 1)) (pl : Price 0 (l 1)) (hl : C.Charged Q l) :
    C.rank P k + (if C.Costly (k+l) then 1 else 0)
      ≤ C.rank (P ∪ Q) (k+l) := by
  rcases Up.tri (k 1) with s|s|s
  · exact Same.advance ⟨pk, pl, hl.up, .inl s⟩ g sep hl
  · have us : Up ((k+l) 1) := by
      rw [add_comm]
      exact hl.up.add_high s
    rw [C.rank_zero _ s, C.rank_pos _ us]
    split <;> omega
  · have := C.level_le P k
    rcases Up.tri ((k+l) 1) with e|e|e
    · rw [C.rank_neg _ s, C.rank_pos _ e]
      split <;> omega
    · rw [C.rank_neg _ s, C.rank_zero _ e]
      split <;> omega
    · exact Same.advance ⟨pk, pl, hl.up, .inr e⟩ g sep hl

/-- A costly inversion may transport through different positions.
At nonzero axial residue and characteristic packets, preservation
of toric momentum suffices. -/
theorem transport {C' : Cone} (P : Set K)
    (qk : Low 0 (k 1)) (ql : Low 0 (l 1))
    (hk : C.Costly k) (hl : C'.Costly l)
    (hq : High 0 (k 1 - l 1)) (hp : High 0 (pitch k - pitch l)) :
    C.rank P k = C'.rank P l := by
  have ha : Aligned P k ↔ Aligned P l :=
    ⟨(·.mono hp.sub_symm (subset_refl _)), (·.mono hp (subset_refl _))⟩
  simp only [rank, ite_eq_right qk, ite_eq_right ql, Up.congr hq, level,
    ite_eq_left (hk.resolve_left qk), ite_eq_left (hl.resolve_left ql), ha]

end Cone

/-! ## The packet payment law

`pot` is the price after deducting a fixed amount (400 units) **per
unmarked letter**. Pure words may get no further loss except one unit
on turns. Mixed words still enjoy savings—a number decreasing as the
rank ascends.

The `pre` invariant is stronger on Costly packets: it rules them out
on pure words, and requires an extra 12 units of savings on mixed
words. Two positive-degree factors satisfying the regular invariant
already give the pre invariant on their product.

At any one point there is at most one turning leg, so multiplication
itself need not pay extra turn fees. Transport in a costly inversion
can change turn status; the 12 units spent there cover this too.
-/

/-- Data of a marking; used only in **positive** degree. -/
structure Ticket where
  Pure : Prop
  pitches : Set K
  Turn : X4 → Prop

open Classical

def unit (P : Prop) : ℝ := if P then 1 else 0

omit [Zoom] in
theorem unit_lo (P : Prop) : 0 ≤ unit P := by unfold unit; split <;> simp
omit [Zoom] in
theorem unit_hi (P : Prop) : unit P ≤ 1 := by unfold unit; split <;> simp

omit [Zoom] in
theorem unit_mono {P Q : Prop} (h : P → Q) : unit P ≤ unit Q := by
  by_cases hp : P
  · rw [unit, ite_eq_left hp, unit, ite_eq_left (h hp)]
  · rw [unit, ite_eq_right hp]; exact unit_lo Q

structure Merge (s t u : Ticket) : Prop where
  pure : u.Pure ↔ s.Pure ∧ t.Pure
  pitches : u.pitches = s.pitches ∪ t.pitches
  sep : Cone.Sep s.pitches t.pitches
  turn (X : X4) : unit (u.Turn X) = unit (s.Turn X) + unit (t.Turn X)

variable {s t u : Ticket}

theorem Merge.swap (h : Merge s t u) : Merge t s u :=
  ⟨h.pure.trans and_comm, h.pitches.trans (Set.union_comm ..),
    h.sep.symm, fun X => (h.turn X).trans (add_comm ..)⟩

def saved (T : Ticket) (pre : Prop) (C : Cone) (k : X4) : ℝ :=
  if T.Pure then 0
  else 360 - 12 * C.rank T.pitches k + 12 * unit (pre ∧ C.Costly k)

/-- Packet rule at price `p` (typically, observed price strictly below `p`). -/
structure Paid (w : ℝ) (T : Ticket) (pre : Prop) (pot : ℝ)
    (C : Cone) (X k : X4) (p : ℝ) : Prop where
  bound : pot + w * (saved T pre C k - unit (T.Turn X)) ≤ p
  charge : T.Pure → C.Charged T.pitches k
  avoid : T.Pure → pre → ¬ C.Costly k

variable {C : Cone} {X k l : X4} {pre pre' : Prop} {w a b p q : ℝ}

theorem saved_pure (ht : t.Pure) : saved t pre C k = 0 := ite_eq_left ht

theorem saved_mixed (ht : ¬ t.Pure) : 264 ≤ saved t pre C k := by
  have hr : (C.rank t.pitches k : ℝ) ≤ 8 := by exact_mod_cast C.rank_le _ _
  rw [saved, ite_eq_right ht]
  rarith [hr, unit_lo (pre ∧ C.Costly k)]

theorem saved_lo (t : Ticket) (pre : Prop) (C : Cone) (k : X4) :
    0 ≤ saved t pre C k := by
  by_cases ht : t.Pure
  · rw [saved_pure ht]
  · exact le_trans (by norm_num) (saved_mixed ht)

theorem saved_hi (t : Ticket) (pre : Prop) (C : Cone) (k : X4) :
    saved t pre C k ≤ 372 := by
  unfold saved
  split
  · norm_num
  · have hr : 0 ≤ (C.rank t.pitches k : ℝ) := Nat.cast_nonneg _
    rarith [hr, unit_hi (pre ∧ C.Costly k)]

theorem Paid.coarse (h : Paid w t pre a C X k p) (hw : 0 ≤ w) : a - w ≤ p := by
  rarith [h.bound, hw * saved_lo t pre C k, hw * unit_hi (t.Turn X)]

theorem Paid.easy (hw : 0 ≤ w) (ht : ¬ t.Pure) (hp : a + 372*w ≤ p) :
    Paid w t pre a C X k p := by
  refine ⟨?_, fun e => (ht e).elim, fun e => (ht e).elim⟩
  rarith [hp, hw * saved_hi t pre C k, hw * unit_lo (t.Turn X)]

theorem Paid.pre_mono (h : Paid w t pre a C X k p) (hw : 0 ≤ w) (hpre : pre' → pre) :
    Paid w t pre' a C X k p := by
  have hs : saved t pre' C k ≤ saved t pre C k := by
    unfold saved
    split
    · exact le_rfl
    · rarith [unit_mono (show pre' ∧ C.Costly k → pre ∧ C.Costly k from
        And.imp hpre id)]
  exact ⟨by rarith [hw * hs, h.bound], h.charge, fun ht hp => h.avoid ht (hpre hp)⟩

theorem Paid.scale (h : Paid w t pre a C X k p) (hd : p - a ≤ q - b) :
    Paid w t pre b C X k q :=
  ⟨by rarith [hd, h.bound], h.charge, h.avoid⟩

private theorem saved_special (pre : Prop) (m : Merge s t u)
    (g : C.Good) (pk : Price 0 (k 1)) (pl : Price 0 (l 1))
    (hs : ¬ s.Pure) (hl : C.Charged t.pitches l) :
    saved u True C (k+l) ≤ saved s pre C k := by
  have hn : ¬ u.Pure := fun e => hs (m.pure.mp e).1
  have ha : (C.rank s.pitches k : ℝ) + unit (C.Costly (k+l)) ≤
      C.rank u.pitches (k+l) := by
    simpa only [unit, m.pitches, Nat.cast_add, apply_ite (Nat.cast (R := ℝ)),
      Nat.cast_one, Nat.cast_zero] using
        Nat.cast_le (α := ℝ) |>.mpr (Cone.advance g m.sep pk pl hl)
  rw [saved, ite_eq_right hn, true_and, saved, ite_eq_right hs]
  rarith [ha, unit_lo (pre ∧ C.Costly k)]

theorem Paid.merge (h : Paid w s pre a C X k p) (h' : Paid w t pre' b C X l q)
    (hw : 0 ≤ w) (g : C.Good) (pk : Price 0 (k 1)) (pl : Price 0 (l 1))
    (m : Merge s t u) :
    Paid w u True (a+b) C X (k+l) (p+q) := by
  have charge (hu : u.Pure) : C.Charged u.pitches (k+l) ∧ ¬ C.Costly (k+l) := by
    rw [m.pitches]
    obtain ⟨hs, ht⟩ := m.pure.mp hu
    exact (h.charge hs).merge (h'.charge ht) pk pl g m.sep
  refine ⟨?_, fun hu => (charge hu).1, fun hu _ => (charge hu).2⟩
  rw [m.turn]
  suffices saved u True C (k+l) ≤ saved s pre C k + saved t pre' C l by
    rarith [hw * this, h.bound, h'.bound]
  by_cases hs : s.Pure <;> by_cases ht : t.Pure
  · rw [saved_pure (m.pure.mpr ⟨hs, ht⟩), saved_pure hs, saved_pure ht, add_zero]
  · rw [add_comm k, saved_pure hs, zero_add]
    exact saved_special pre' m.swap g pl pk ht (h.charge hs)
  · rw [saved_pure ht, add_zero]
    exact saved_special pre m g pk pl hs (h'.charge ht)
  · exact le_trans (saved_hi ..)
      (le_trans (by norm_num) (add_le_add (saved_mixed hs) (saved_mixed ht)))

/-! ## Spending

Two kinds of costly moves suffice. On characteristic packets we may
transport through any new position and momentum of the same rank,
at cost up to 11 units. On rank 4 (zero axial residue) we can convert
to unconditional payments `soft` and spend separately on rough
field, gauge and derivative estimates.
-/

theorem Paid.spend {C' : Cone} {Y : X4} (h : Paid w t True a C X k p)
    (hw : 0 ≤ w) (hc : C.Costly k)
    (hr : C.rank t.pitches k = C'.rank t.pitches l)
    (hq : p ≤ q + 11*w) :
    Paid w t False a C' Y l q := by
  have ht : ¬ t.Pure := fun e => h.avoid e trivial hc
  have hd : saved t True C k = saved t False C' l + 12 := by
    simp only [saved, ite_eq_right ht, hr, true_and, false_and, unit,
      ite_eq_left hc, ite_false, mul_zero, add_zero, mul_one]
  refine ⟨?_, fun e => (ht e).elim, fun e => (ht e).elim⟩
  have hb := h.bound
  rw [hd] at hb
  rarith [hb, hq, hw * unit_lo (t.Turn Y), hw * unit_hi (t.Turn X)]

private theorem soft_info (C : Cone) (t : Ticket) (hk : High 0 (k 1)) (ht : ¬ t.Pure) :
    saved t pre C k = 312 + 12 * unit pre := by
  have hc : C.Costly k := .inl hk
  rw [saved, ite_eq_right ht, C.rank_zero _ hk, and_iff_left hc]
  norm_num

theorem Paid.soft_out (h : Paid w t True a C X k p) (hw : 0 ≤ w) (hk : High 0 (k 1)) :
    ¬ t.Pure ∧ a + 323*w ≤ p := by
  have ht : ¬ t.Pure := fun e => h.avoid e trivial (.inl hk)
  refine ⟨ht, ?_⟩
  have hb := h.bound
  rw [soft_info C t hk ht, show unit True = 1 from ite_eq_left trivial] at hb
  rarith [hb, hw * unit_hi (t.Turn X)]

theorem Paid.soft_in (hw : 0 ≤ w) (hk : High 0 (k 1)) (ht : ¬ t.Pure)
    (hp : a + 312*w ≤ p) :
    Paid w t False a C X k p := by
  refine ⟨?_, fun e => (ht e).elim, fun e => (ht e).elim⟩
  rw [soft_info C t hk ht, show unit False = 0 from ite_eq_right id]
  rarith [hp, hw * unit_lo (t.Turn X)]

theorem Paid.singleton (ht : t.Pure)
    (hq : Up (k 1)) (hh : High 0 (C.height k)) (ha : Cone.Aligned t.pitches k)
    (hp : a - w * unit (t.Turn X) ≤ p) :
    Paid w t False a C X k p := by
  refine ⟨?_, fun _ => ⟨hq, .of_high hh, fun _ => ha⟩, fun _ => False.elim⟩
  rw [saved_pure ht]
  rarith [hp]

/-! ## Scalar wallet at one window

The remainder of this file lifts the payment rule to actual local
packets. We'll use a wallet in the site and one to control the far
region. The latter can be purely scalar— feed constant functions to
the packet calculus.
-/

open WF

structure Window where
  X : X4
  cone : Cone
  ε : K
  N : ℝ
  fee : ℝ

namespace Window

structure Ok (W : Window) : Prop where
  good : W.cone.Good
  sign : W.ε = 1 ∨ W.ε = -1
  pos : 0 < W.N
  fee : 0 ≤ W.fee

/-- Positive-degree predicate. -/
structure Wallet (W : Window) (T : Ticket) (pre : Prop)
    (a : ℝ) (f : X4 → KC) : Prop where
  screen : Screen W.N f W.X
  pay {k : X4} {p : ℝ} : Grab W.N f W.X k p →
    Paid W.fee T pre a W.cone W.X (W.ε • k) p

/-- Background predicate. -/
structure Slow (W : Window) (a : ℝ) (f : X4 → KC) : Prop where
  reg : ∃ M < W.N, Screen M f W.X
  price (Y) : Y ∈ disc 0 W.X → Price a (f Y)

variable {W : Window} {f g : X4 → KC}

theorem Ok.price (hW : W.Ok) : Price 0 W.ε := by
  rcases hW.sign with e|e <;> rw [e]
  · exact .one
  · exact .neg .one

theorem Ok.freq (hW : W.Ok) (hk : Price 0 k) (i : Fin 4) :
    Price 0 ((W.ε • k) i) := by
  simpa only [add_zero, Pi.smul_apply, smul_eq_mul] using hW.price.mul (hk.apply i)

theorem Slow.screen (hf : W.Slow a f) : Screen W.N f W.X :=
  let ⟨_, hm, h⟩ := hf.reg
  h.mono hm.le

theorem Slow.mono (hf : W.Slow a f) (hab : b ≤ a) : W.Slow b f :=
  ⟨hf.reg, fun Y hY => (hf.price Y hY).mono hab⟩

theorem Wallet.mono (hf : W.Wallet t pre a f) (hab : b ≤ a) :
    W.Wallet t pre b f :=
  ⟨hf.screen, fun h => (hf.pay h).scale (by rarith [hab])⟩

theorem Wallet.weaken (hf : W.Wallet t True a f) (hW : W.Ok) :
    W.Wallet t pre a f :=
  ⟨hf.screen, fun h => (hf.pay h).pre_mono hW.fee (fun _ => trivial)⟩

variable [PacketTheory]

theorem Slow.const {c : KC} (hc : Price a c) : W.Slow a (fun _ => c) :=
  ⟨⟨_, sub_one_lt _, .const ..⟩, fun _ _ => hc⟩

theorem Slow.add (hf : W.Slow a f) (hg : W.Slow a g) :
    W.Slow a (f+g) :=
  let ⟨_, hm, sf⟩ := hf.reg
  let ⟨_, hn, sg⟩ := hg.reg
  ⟨⟨_, max_lt hm hn,
     (sf.mono (le_max_left ..)).add (sg.mono (le_max_right ..))⟩,
   fun Y hY => (hf.price Y hY).add (hg.price Y hY)⟩

theorem Slow.mul (hf : W.Slow a f) (hg : W.Slow b g) :
    W.Slow (a+b) (f*g) :=
  let ⟨_, hm, sf⟩ := hf.reg
  let ⟨_, hn, sg⟩ := hg.reg
  ⟨⟨_, max_lt hm hn,
     (sf.mono (le_max_left ..)).mul (sg.mono (le_max_right ..))⟩,
   fun Y hY => (hf.price Y hY).mul (hg.price Y hY)⟩

theorem Wallet.zero : W.Wallet t pre a 0 := ⟨.const .., fun h => h.zero.elim⟩

theorem Wallet.add (hf : W.Wallet t pre a f) (hg : W.Wallet t pre a g) :
    W.Wallet t pre a (f+g) :=
  ⟨hf.screen.add hg.screen, fun h => h.add.elim hf.pay hg.pay⟩

theorem Wallet.sum {ι : Type*} {S : Finset ι} {F : ι → X4 → KC}
    (h : ∀ i ∈ S, W.Wallet t pre a (F i)) :
    W.Wallet t pre a (∑ i ∈ S, F i) :=
  Finset.sum_induction _ _ (fun _ _ => Wallet.add) Wallet.zero h

theorem Slow.wallet (hf : W.Slow a f) (hg : W.Wallet t pre b g) :
    W.Wallet t pre (a+b) (f*g) := by
  refine ⟨hf.screen.mul hg.screen, ?_⟩
  obtain ⟨_, hm, sf⟩ := hf.reg
  intro l r h
  exact (hg.pay (h.by_mul hg.screen sf hm hf.price)).scale (by rarith)

theorem Wallet.mul (hf : W.Wallet s pre a f) (hg : W.Wallet t pre' b g)
    (hW : W.Ok) (m : Merge s t u) :
    W.Wallet u True (a+b) (f*g) := by
  refine ⟨hf.screen.mul hg.screen, ?_⟩
  intro l r h
  obtain ⟨_, _, _, _, rfl, rfl, hf', hg'⟩ := h.mul hf.screen hg.screen
  rw [smul_add]
  exact (hf.pay hf').merge (hg.pay hg') hW.fee hW.good
    (hW.freq (hf'.freq hf.screen) _) (hW.freq (hg'.freq hg.screen) _) m

theorem Wallet.der (hf : W.Wallet t pre a f) (hW : W.Ok) {v : X4} (hv : Price 0 v) :
    W.Wallet t pre (a-W.N) (fun x => difZ f x v) :=
  ⟨hf.screen.der hW.pos.le v, fun h => (hf.pay (h.der hf.screen hv)).scale (by rarith)⟩

theorem price_of_see (hW : W.Ok) (sf : Screen W.N f W.X)
    (h : ∀ k p, Grab W.N f W.X k p → a ≤ p) : Price a (f W.X) := by
  apply Price.close
  intro p hp
  by_contra e
  obtain ⟨k, hk⟩ := sf.see hW.pos e
  exact hp.not_ge (h k p hk)

theorem Wallet.coarse (hf : W.Wallet t pre a f) (hW : W.Ok) :
    Price (a-W.fee) (f W.X) :=
  price_of_see hW hf.screen (fun _ _ h => (hf.pay h).coarse hW.fee)

/-! ### Coarse conversions at zero axial residue -/

def Quiet (W : Window) (f : X4 → KC) : Prop :=
  ∀ {k p}, Grab W.N f W.X k p → High 0 (k 1)

theorem Quiet.const (W : Window) (c : KC) : W.Quiet (fun _ => c) :=
  fun h => (h.slow (.const ..) (sub_one_lt _)).apply _

omit [PacketTheory] in
theorem Quiet.signed (hq : W.Quiet f) (hW : W.Ok) (h : Grab W.N f W.X k p) :
    High 0 ((W.ε • k) 1) := by
  simpa only [add_zero, Pi.smul_apply, smul_eq_mul] using hW.price.mul_high (hq h)

theorem Wallet.soft_out (hf : W.Wallet t True a f) (hW : W.Ok) (hq : W.Quiet f)
    (hp : ¬ t.Pure → p ≤ a + 323 * W.fee) :
    Price p (f W.X) :=
  price_of_see hW hf.screen fun _ _ h =>
    let ⟨ht, bound⟩ := (hf.pay h).soft_out hW.fee (hq.signed hW h)
    (hp ht).trans bound

theorem Wallet.soft_in (hW : W.Ok) (hq : W.Quiet f)
    (sf : Screen W.N f W.X)
    (hp : ∀ Y ∈ disc 0 W.X, ∀ p, (¬ t.Pure → p ≤ a + 312 * W.fee) → Price p (f Y)) :
    W.Wallet t False a f := by
  refine ⟨sf, ?_⟩
  intro l r h
  obtain ⟨Y, hY, c⟩ := h.point sf
  have g := mt (hp Y hY r) c
  obtain ⟨ht, bound⟩ := Classical.not_imp.mp g
  exact Paid.soft_in hW.fee (hq.signed hW h) ht (le_of_not_ge bound)

theorem Wallet.easy (hW : W.Ok) (ht : ¬ t.Pure)
    (sf : Screen W.N f W.X)
    (hp : ∀ Y ∈ disc 0 W.X, Price (a + 372 * W.fee) (f Y)) :
    W.Wallet t pre a f := by
  refine ⟨sf, ?_⟩
  intro l r h
  obtain ⟨Y, hY, c⟩ := h.point sf
  exact Paid.easy hW.fee ht (le_of_not_ge (fun e => c ((hp Y hY).mono e)))

end Window

/-! ## Characteristic packets

The plane symbol is `height * q`. Only equality in residue is
needed from characteristic transport; in particular, we need no
estimate on travel distance.
-/

def coneAt (g : Plane) (X : X4) : Cone :=
  let x := X 2
  let s := X 3
  let w := 1 / g.A s ^ 2
  ⟨w, -2 * w * g.B s * x,
    w * (g.B s * x) ^ 2 - g.C s * x ^ 2⟩

variable {g : Plane} {ε B Q : K}

theorem coneAt_good (h : ExactPrice 0 (g.A (X 3))) : (coneAt g X).Good := by
  constructor
  · have := (ExactPrice.one.div (h.pow 2)).low
    rw [mul_zero, sub_zero] at this
    exact this
  · exact div_pos one_pos (sq_pos_of_ne_zero h.ne_zero)

theorem height_plane (h : k 1 ≠ 0) :
    (coneAt g X).height k = WF.char g X k / k 1 := by
  rw [eq_div_iff h]
  simp only [Cone.height, coneAt, WF.char, add_mul,
    mul_assoc, div_mul_cancel₀ _ h]
  ring

/-- A characteristic packet with toric traces known (rescaled by
the nominal packet wavelength). B, Q here are *before* signing. -/
structure Ray (ε B Q : K) (g : Plane) (X k : X4) : Prop where
  sign : ε = 1 ∨ ε = -1
  b : Price 0 B
  q : Low 0 Q
  toric_b : High 0 (k 0 - B)
  toric_q : High 0 (k 1 - Q)
  char : High 0 (WF.char g X k)

namespace Ray

theorem low₀ (h : Ray ε B Q g X k) : Low 0 (k 1) := by
  simpa using h.q.add h.toric_q

theorem low (h : Ray ε B Q g X k) : Low 0 ((ε • k) 1) := by
  rcases h.sign with rfl|rfl
  · rw [one_smul]; exact h.low₀
  · rw [neg_smul, one_smul]; exact h.low₀.neg

theorem trace (h : Ray ε B Q g X k) :
    High 0 ((ε • k) 1 - ε * Q) := by
  rcases h.sign with rfl|rfl
  · rw [one_smul, one_mul]; exact h.toric_q
  · rw [neg_smul, one_smul, neg_mul, one_mul, Pi.neg_apply, neg_sub_neg]
    exact h.toric_q.sub_symm

theorem height (h : Ray ε B Q g X k) :
    High 0 ((coneAt g X).height (ε • k)) := by
  have e : WF.char g X (ε • k) = WF.char g X k := by
    rcases h.sign with rfl|rfl
    · rw [one_smul]
    · simp only [WF.char, neg_smul, one_smul, Pi.neg_apply]
      ring
  rw [height_plane h.low.ne_zero, e]
  simpa only [sub_zero] using h.char.div h.low

theorem pitch (h : Ray ε B Q g X k) :
    High 0 (Cone.pitch (ε • k) - B / Q) := by
  have e : Cone.pitch (ε • k) = k 0 / k 1 := by
    rcases h.sign with rfl|rfl <;> simp [Cone.pitch]
  have high : High 0 ((B/Q)*(k 1-Q)) := by
    simpa only [sub_zero, add_zero] using (h.b.div h.q).mul_high h.toric_q
  have e' : k 0 / k 1 - B / Q = ((k 0-B) - (B/Q)*(k 1-Q)) / k 1 := by
    field_simp [h.low₀.ne_zero, h.q.ne_zero]
    ring
  rw [e, e']
  simpa only [sub_zero] using (h.toric_b.sub high).div h.low₀

theorem costly (h : Ray ε B Q g X k) : (coneAt g X).Costly (ε • k) :=
  .inr h.height

end Ray

theorem Paid.transit {Y : X4} (h : Paid w t True a (coneAt g X) X (ε • k) p)
    (hw : 0 ≤ w)
    (hk : Ray ε B Q g X k) (hl : Ray ε B Q g Y l)
    (hp : p - a ≤ q - b + 11*w) :
    Paid w t False b (coneAt g Y) Y (ε • l) q :=
  (h.spend hw hk.costly
    (Cone.transport _ hk.low hl.low hk.costly hl.costly
      (hk.trace.sub_trans hl.trace.sub_symm)
      (hk.pitch.sub_trans hl.pitch.sub_symm))
    (q := p-11*w) (by rarith)).scale (by rarith [hp])

theorem Ray.singleton (h : Ray ε B Q g X k)
    (ht : t.Pure) (hq : 0 < ε * Q)
    {d : K} (hd : d ∈ t.pitches) (hd' : High 0 (B/Q - d))
    (hp : a - w * unit (t.Turn X) ≤ p) :
    Paid w t False a (coneAt g X) X (ε • k) p := by
  refine .singleton ht (Up.move ⟨?_, hq⟩ h.trace) h.height
    ⟨d, hd, h.pitch.sub_trans hd'⟩ hp
  rcases h.sign with rfl|rfl
  · rw [one_mul]; exact h.q
  · rw [neg_mul, one_mul]; exact h.q.neg

/-! ## Summation and the two-exception trick

In the raw algebra there is also a convolution summing over a large
set of slow tone shifts. We budget an extra precision (bonus) on
non-neutral shifts. In each multiplication the extra precision of
one factor pays for summation; terms with a neutral shift on either
side only give two exceptional summands, each paid exactly. Thus the
argument works *without* requiring constant amplitudes.
-/

namespace Window

variable {A R : Type} [Reps A R] {μ : MeasureZ A}

/-- Unit atoms that can be removed while preserving lifting. -/
structure Atoms (μ : MeasureZ A) : Prop where
  lift (j : A) : j ∈ μ.set →
    LiftsOn (fun i => if i = j then (1:K) else 0) μ.set
  mass (j : A) : j ∈ μ.set →
    (∫ᶻ i, (if i = j then (1:K) else 0) ∂μ) = 1

variable [IntegrationTheory] [GenericAPI.FubiniTheory] [PacketTheory]
variable [μ.Finite] {W : Window} {F : A → X4 → KC}

theorem Wallet.integral (hW : W.Ok)
    (hf : ∀ i ∈ μ.set, W.Wallet t pre (a - b) (F i))
    (lift : LiftsOn (Function.uncurry F) (μ.set ×ˢ disc 0 W.X))
    (mass : Price b μ.mass) :
    W.Wallet t pre a (fun x => ∫ᶻ i, F i x ∂μ) := by
  constructor
  · constructor
    · apply LiftsOn.integralZ_finite
      exact lift.comp (LiftsOn.id.snd.pair LiftsOn.id.fst)
        (fun _ h => ⟨h.2, h.1⟩)
    · intro Y hY r hr hmap
      apply arc_integralZ_finite
      · exact fun i hi => (hf i hi).screen.hol Y hY hr hmap
      · intro z hz
        have h : r z ∈ disc 0 W.X :=
          ((mem_disc.mp (hmap hz)).mono hW.pos.le).sub_trans hY
        exact lift.comp (LiftsOn.id.pair (.const (r z))) (fun _ hi => ⟨hi, h⟩)
  · intro _ _ h
    obtain ⟨i, hi, hg⟩ := h.integral lift mass
    exact ((hf i hi).pay hg).scale (by rarith)

theorem Wallet.atoms (hW : W.Ok) (atoms : Atoms μ)
    (S : Finset A)
    (hall : ∀ i ∈ μ.set, W.Wallet t pre a (F i))
    (hf : ∀ i ∈ μ.set, i ∉ S → W.Wallet t pre (a - b) (F i))
    (lift : LiftsOn (Function.uncurry F) (μ.set ×ˢ disc 0 W.X))
    (mass : Price b μ.mass) :
    W.Wallet t pre a (fun x => ∫ᶻ i, F i x ∂μ) := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    exact Wallet.integral hW (fun i hi => hf i hi (Finset.notMem_empty _)) lift mass
  | insert j S _ ih =>
    have strong (i : A) (hi : i ∈ μ.set) (hne : i ≠ j) (hS : i ∉ S) :
        W.Wallet t pre (a - b) (F i) :=
      hf i hi (by simpa [hne])
    by_cases hj : j ∈ μ.set
    · -- Subtract the contribution at j
      let d (i : A) := if i = j then (1:K) else 0
      let G (i : A) := F i - d i • F j
      have go (i : A) (p : ℝ) (h : i ≠ j → W.Wallet t pre p (F i)) :
          W.Wallet t pre p (G i) := by
        by_cases e : i = j
        · rw [e, show G j = 0 by simp [G, d]]
          exact .zero
        · simpa [G, d, e] using h e
      have decomp : (fun x => ∫ᶻ i, F i x ∂μ) =
          (fun x => ∫ᶻ i, G i x ∂μ) + F j := by
        have hd : integralZ μ d = 1 := atoms.mass j hj
        funext x
        simp only [G, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, integralZ_sub,
          integralZ_smul_const, hd, one_smul, sub_add_cancel]
      rw [decomp]
      refine Wallet.add (ih (fun i hi => go i a (fun _ => hall i hi))
        (fun i hi hS => go i _ (fun e => strong i hi e hS)) ?_) (hall j hj)
      exact lift.sub
        (((atoms.lift j hj).comp LiftsOn.id.fst (fun _ h => h.1)).smul
         (lift.comp ((LiftsOn.const j).pair LiftsOn.id.snd)
           (fun _ h => ⟨hj, h.2⟩)))
    · exact ih hall (fun i hi => strong i hi (by rintro rfl; exact hj hi)) lift

variable [AddCommGroup A]

def bonus (v : ℝ) (j : A) : ℝ := if j = 0 then 0 else v

theorem Wallet.convolution (hW : W.Ok) (atoms : Atoms μ)
    (j : A) {G : A → X4 → KC} {v : ℝ}
    (hf : ∀ i, W.Wallet s pre (a + bonus v i) (F i))
    (hg : ∀ i, W.Wallet t pre' (b + bonus v i) (G i))
    (m : Merge s t u)
    (lift : LiftsOn (fun ix : A × X4 => F ix.1 ix.2 * G (j-ix.1) ix.2)
      (μ.set ×ˢ disc 0 W.X))
    (hv : 0 ≤ v) (mass : Price (-v) μ.mass) :
    W.Wallet u True (a + b + bonus v j)
      (fun x => ∫ᶻ i, F i x * G (j-i) x ∂μ) := by
  have h0 : bonus v (0 : A) = 0 := ite_eq_left rfl
  have hmax : bonus v j ≤ v := by unfold bonus; split; exact hv; exact le_rfl
  have both (i : A) (hn : i ∉ ({0, j} : Finset A)) :
      a + b + bonus v j - -v ≤
      a + bonus v i + (b + bonus v (j-i)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [show bonus v i = v from ite_eq_right hn.1,
      show bonus v (j-i) = v from ite_eq_right (sub_ne_zero.mpr (Ne.symm hn.2))]
    rarith [hmax]
  apply Wallet.atoms (F := fun i => F i * G (j-i)) hW atoms {0, j} _ _ lift mass
  · intro i _
    apply ((hf i).mul (hg _) hW m).mono
    by_cases hn : i ∈ ({0, j} : Finset A)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl|rfl
      · rw [h0, sub_zero]; rarith
      · rw [sub_self, h0]; rarith
    · rarith [hv, both i hn]
  · exact fun i _ hn => ((hf i).mul (hg _) hW m).mono (both i hn)

end Window

/-! ## Constructing the tickets

Choose an eligible set of markings with separated pitches and turns.
Apply the price test *for every eligible subset* of a given word. Thus
even repeated occurrences are no problem—mark at most one occurrence,
and pay unmarked fees for the others. Always split a marking between
factors, but no liftability of such choices is needed.
-/

structure Scheme (A : Type) where
  Eligible : A → Prop
  pitch : A → K
  turn : A → X4 → Prop

namespace Scheme

variable {A : Type}

structure Good (d : Scheme A) : Prop where
  pitch {i j : A} : d.Eligible i → d.Eligible j → i ≠ j →
    Low 0 (d.pitch i - d.pitch j)
  turn {i j : A} : d.Eligible i → d.Eligible j → i ≠ j →
    ∀ X, d.turn i X → ¬ d.turn j X

structure Marks (d : Scheme A) (m : Multiset A) (S : Finset A) : Prop where
  eligible : ∀ i ∈ S, d.Eligible i
  mem : ∀ i ∈ S, i ∈ m

/-- `n` counts **all** letters (which can also include
other, never eligible letters not recorded in the multiset). -/
def ticket (d : Scheme A) (n : ℕ) (S : Finset A) : Ticket where
  Pure := S.card = n
  pitches := d.pitch '' S
  Turn X := ∃ i ∈ S, d.turn i X

variable {d : Scheme A} {m m' : Multiset A} {S S' : Finset A}

theorem Marks.empty : d.Marks m ∅ :=
  ⟨by simp, by simp⟩

theorem Marks.le (h : d.Marks m S) : S.val ≤ m :=
  Multiset.le_iff_subset S.nodup |>.mpr fun i => h.mem i

theorem Marks.card (h : d.Marks m S) : S.card ≤ m.card := Multiset.card_le_card h.le

theorem Marks.singleton_cases {i : A} (h : d.Marks {i} S) :
    S = ∅ ∨ S = {i} ∧ d.Eligible i := by
  by_cases e : i ∈ S
  · right
    refine ⟨Finset.ext fun j => ?_, h.eligible i e⟩
    rw [Finset.mem_singleton]
    constructor
    · exact fun g => Multiset.mem_singleton.mp (h.mem j g)
    · rintro rfl; exact e
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have := Multiset.mem_singleton.mp (h.mem j hj)
    exact e (this ▸ hj)

section
variable [DecidableEq A]

theorem Marks.split (h : d.Marks (m+m') S) :
    ∃ t u, d.Marks m t ∧ d.Marks m' u ∧ Disjoint t u ∧ S = t ∪ u := by
  refine ⟨_, _, ?_, ?_, Finset.disjoint_filter_filter_not S S (· ∈ m),
    (Finset.filter_union_filter_not_eq _ _).symm⟩
  · exact ⟨fun i hi => h.eligible i (Finset.mem_filter.mp hi).1,
      fun _ hi => (Finset.mem_filter.mp hi).2⟩
  · refine ⟨fun i hi => h.eligible i (Finset.mem_filter.mp hi).1, fun i hi => ?_⟩
    obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hi
    exact (Multiset.mem_add.mp (h.mem i hm)).resolve_left hf

omit [Zoom] in
private theorem unit_or {U V : Prop} (h : U → ¬ V) :
    unit (U ∨ V) = unit U + unit V := by
  by_cases e : U
  · simp [unit, e, h e]
  · simp [unit, e]

theorem Good.merge {n n' : ℕ} (g : d.Good)
    (h : d.Marks m S) (h' : d.Marks m' S') (hd : Disjoint S S')
    (hn : m.card ≤ n) (hn' : m'.card ≤ n') :
    Merge (d.ticket n S) (d.ticket n' S')
      (d.ticket (n+n') (S ∪ S')) := by
  have ne (i) (hi : i ∈ S) (j) (hj : j ∈ S') : i ≠ j := by
    rintro rfl; exact Finset.disjoint_left.mp hd hi hj
  constructor
  · simp only [ticket, Finset.card_union_of_disjoint hd]
    have := h.card
    have := h'.card
    omega
  · simp only [ticket, Finset.coe_union, Set.image_union]
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    exact g.pitch (h.eligible i hi) (h'.eligible j hj) (ne i hi j hj)
  · intro X
    simp only [ticket, Finset.mem_union, or_and_right, exists_or]
    apply unit_or
    rintro ⟨i, hi, ti⟩ ⟨j, hj, tj⟩
    exact g.turn (h.eligible i hi) (h'.eligible j hj) (ne i hi j hj) X ti tj

end

end Scheme

end

/-!
## Long words: markings

ADS, "The primary slots and the cost of a long word".

Work at one marked probe. Use a site pitch relative to which the
marked pitches are of price zero or better. The marking scheme from
`Cone` asks for pitch-separation in residue and disjoint turns. We
derive these just by standard part: good templates have *strict*
nesting in the ordinary model.

`Place` specifies a site pitch, orientation and set of eligible
marks. For this purpose the turns may use actual pitches and levels;
we only need separation within a truth assignment for the raw slot
recursion. Site coordinates keep all regular marked singleton
experiments in a common near regime.

We also record the bookkeeping usage of marks: building a scalar tax
predicate for the coefficient algebra. It is important that this
predicate can test *all* submarkings, not just a chosen one. Thus we
can split over arbitrary MI convolutions without unique-mark
hypotheses.
-/

open ZoomCalc Det

variable [Zoom]

/-! ## Price lemmas at a plane -/

namespace Marking

private theorem st0 {u : K → K} {v : ℝ → ℝ} (hm : Plane.ModelsSix u v)
    {x : K} {t : ℝ} (hx : Shadows x t) :
    Shadows (u x) (v t) := by
  simpa only [iterZ_zero, iteratedDeriv_zero] using hm 0 (Nat.zero_le _) x t hx

private theorem angle (x : K) :
    ∃ z : K, IntK z ∧ Limited (x + z * (2*K.pi)) := by
  let d := 2*K.pi
  have hd : Shadows d (2*Real.pi) := (Shadows.ofNat 2).mul .pi_const
  have dp : 0 < d := hd.pos (mul_pos (by norm_num) Real.pi_pos)
  obtain ⟨z, hz, lo, hi⟩ := IntK.exists_floor (x/d)
  rw [le_div_iff₀ dp] at lo
  rw [div_lt_iff₀ dp] at hi
  refine ⟨-z, hz.neg, hd.limited.of_le ?_ ?_⟩
  · rw [neg_mul, ←sub_eq_add_neg]; exact sub_nonneg.mpr lo
  · rw [neg_mul, ←sub_eq_add_neg, sub_le_iff_le_add]
    simpa only [add_mul, one_mul, add_comm (_*d)] using hi.le

theorem plane {p : Plane} {w : ℝ} (hp : p.Valid w) (x : K) :
    ExactPrice 0 (p.A x) ∧ ExactPrice 0 (p.ρ x) ∧
    ∃ t : ℝ, Shadows (p.d x) (p.model.d t) := by
  obtain ⟨z, hz, t, ht⟩ := angle x
  have hA := st0 hp.models.A ht
  have hρ := st0 hp.models.ρ ht
  have hξ := st0 hp.models.ξ ht
  rw [hp.A_reg.periodic _ _ hz] at hA
  rw [hp.ρ_reg.periodic _ _ hz] at hρ
  rw [hp.ξ_reg.periodic _ _ hz] at hξ
  have hn := (hp.model_jcond.ρ_pos t).ne'
  exact ⟨hA.exactPrice (hp.model_jcond.A_pos t).ne', hρ.exactPrice hn,
    t, hξ.div hρ hn⟩

end Marking

section Place
variable [Request] [Design] [Forecast]

abbrev fee (s : Stage) : ℝ := s.fy (s.v 190) / 10000

theorem fee_nonneg (s : Stage) : 0 ≤ fee s := by eprice [s.weight_pos]

namespace Marking

theorem n_pos (s : Stage) : 0 < s.bandN := by eprice [s.weight_pos]

theorem pitch_nonneg (s : Stage) : 0 ≤ s.pitchR := by eprice [s.weight_pos]

theorem n_price (s : Stage) : ExactPrice (-s.bandN) s.n := by
  unfold Params.n
  ezprice []

end Marking

/-! ## The marking place -/

structure Place (A : Type) where
  y : K
  ε : K
  Eligible : A → Prop

namespace Place

variable {A : Type}

def turn (s : Stage) (y : K) (n : Note) (X : X4) : K :=
  (2 * n.level + 1) / |n.q| -
    ((X 2 - (n.pitch-y)*s.ξ (X 3)) / s.ρ (X 3))^2

def scheme (P : Place A) (s : Stage) (note : A → Note) : Scheme A where
  Eligible := P.Eligible
  pitch i := (note i).pitch - P.y
  turn i X := High 0 (turn s P.y (note i) X)

structure Fit (P : Place A) (s : Stage) (note : A → Note) : Prop where
  y : Price (-s.pitchR) P.y
  sign : P.ε = 1 ∨ P.ε = -1
  pitch (i) : P.Eligible i → Price 0 ((note i).pitch - P.y)
  q (i) : P.Eligible i → ExactPrice (-s.bandN) (note i).q
  level (i) : P.Eligible i → ExactPrice (-s.bandN) (note i).level
  pos (i) : P.Eligible i → 0 < P.ε * (note i).q
  good : (P.scheme s note).Good

end Place
namespace Marking

/-- Macroscopic information needed on *actual* notes. Orientation
may be flipped when marking a reversed probe. Thus we use absolute
charge here. -/
structure Macroscopic (s : Stage) (y : K) (n : Note) (w : Leg ℝ) : Prop where
  q : Shadows |n.q / s.n| |w.q|
  pitch : Shadows (n.pitch-y) w.y
  act : Shadows ((n.level + 1/2) / |n.q|) w.I

variable {s : Stage} {y : K} {n : Note} {w : Leg ℝ}

namespace Macroscopic

theorem opp (h : Macroscopic s y n w) : Macroscopic s y n.opp w := by
  have eq : n.opp.q = -n.q := rfl
  have ep : n.opp.pitch = n.pitch := neg_div_neg_eq _ _
  constructor
  · rw [eq, neg_div, abs_neg]; exact h.q
  · rw [ep]; exact h.pitch
  · rw [eq, abs_neg]; exact h.act

theorem of_score {r : Reed} (h : Shadows (asLeg s r) w)
    (hq : n.q = r.q) (hl : n.level = r.level)
    (hp : High 0 (n.pitch-y - r.B/r.q)) :
    Macroscopic s y n w := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hq]; exact h.fst.fst.abs
  · have hh : Shadows (r.B/r.q) w.y := h.fst.snd.fst
    simpa only [sub_add_cancel, zero_add] using hp.shadows.add hh
  · rw [hl, hq]; exact h.snd

theorem price_q (h : Macroscopic s y n w) (hw : w.q ≠ 0) :
    ExactPrice (-s.bandN) n.q := by
  have h₁ := h.q.exactPrice (abs_ne_zero.mpr hw)
  ezprice [h₁, n_price s]

theorem price_level (h : Macroscopic s y n w) (hw : w.q ≠ 0) (hI : 0 < w.I) :
    ExactPrice (-s.bandN) n.level := by
  ezprice [h.act.exactPrice hI.ne', h.price_q hw, n_pos s]

variable {X : X4}

omit [Request] [Design] [Forecast] in
private theorem of_sq {a : K} (h : Limited (a^2)) : Limited a := by
  obtain ⟨_, h⟩ := h
  have := h.sqrt.limited
  rw [K.sqrt_sq_eq_abs] at this
  exact this.of_abs_le (le_abs_self _)

private theorem turn_eq (s : Stage) (y : K) (n : Note) (X : X4) :
    Place.turn s y n X = 2 * ((n.level + 1/2) / |n.q|) -
      (X 2 / s.ρ (X 3) - s.d (X 3) * (n.pitch-y))^2 := by
  unfold Place.turn Plane.d
  ring

theorem limited (h : Macroscopic s y n w)
    (hd : Limited (s.d (X 3))) (ht : High 0 (Place.turn s y n X)) :
    Limited (X 2 / s.ρ (X 3)) := by
  have hs := ((Shadows.ofNat 2).mul h.act).limited.sub ht.shadows.limited
  rw [turn_eq, sub_sub_cancel] at hs
  simpa only [sub_add_cancel] using (of_sq hs).add (hd.mul h.pitch.limited)

theorem oval {t x : ℝ} (h : Macroscopic s y n w)
    (hd : Shadows (s.d (X 3)) (s.model.d t))
    (hx : Shadows (X 2 / s.ρ (X 3)) x)
    (ht : High 0 (Place.turn s y n X)) :
    s.model.dome.rad w x t = 0 := by
  rw [turn_eq] at ht
  exact (((Shadows.ofNat 2).mul h.act).sub ((hx.sub (hd.mul h.pitch)).pow 2)).uniq ht.shadows

end Macroscopic

variable {A : Type} {N : ℕ}

def place (y ε : K) (f : Quire N → A) : Place A where
  y := y
  ε := ε
  Eligible a := ∃ i, f (.inr i) = a

variable {note : A → Note} {f : Quire N → A} {ε : K}

-- For a legitimate word at a probe (or flipped probe).

structure ProbeFit (s : Stage) (note : A → Note)
    (y ε : K) (f : Quire N → A) : Prop where
  pitch (i) : Price (-s.pitchR) (note (f i)).pitch
  sign : ε = 1 ∨ ε = -1
  pos (i) : 0 < ε * (note (f (.inr i))).q
  model : ∃ w, Arranged s.model w ∧ ∀ i, Macroscopic s y (note (f i)) (w i)

theorem ProbeFit.near (h : ProbeFit s note y ε f) (i : Quire N) :
    Price 0 ((note (f i)).pitch - y) :=
  let ⟨_, _, g⟩ := h.model
  (g i).pitch.price

theorem ProbeFit.fit (h : ProbeFit s note y ε f) (hs : s.Valid) :
    (place y ε f).Fit s note := by
  obtain ⟨w, hw, g⟩ := h.model
  constructor
  · let i : Quire N := .inl 0
    have := (h.pitch i).sub ((h.near i).mono (neg_nonpos.mpr (pitch_nonneg _)))
    rw [sub_sub_cancel] at this
    exact this
  · exact h.sign
  · rintro _ ⟨i, rfl⟩; exact h.near _
  · rintro _ ⟨i, rfl⟩; exact (g _).price_q (hw.charge _)
  · rintro _ ⟨i, rfl⟩; exact (g _).price_level (hw.charge _) (hw.action _)
  · rintro _ ⟨i, rfl⟩; exact h.pos _
  constructor
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hne
    exact ((g _).pitch.sub (g _).pitch).low (sub_ne_zero.mpr (hw.pitch.ne (ne_of_apply_ne f hne)))
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hne X hi hj
    obtain ⟨_, _, t, hd⟩ := plane hs.frame.plane (X 3)
    obtain ⟨x, hx⟩ := (g _).limited hd.limited hi
    have ei := (g _).oval hd hx hi
    have ej := (g _).oval hd hx hj
    have pos {i j : Fin N} (h : i < j) : Quire.pos (.inr i) < Quire.pos (.inr j) :=
      Nat.add_lt_add_left h _
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (hw.nest (pos lt) x t ei.ge).ne' ej
    · exact hne rfl
    · exact (hw.nest (pos gt) x t ej.ge).ne' ei

end Marking

end Place

/-! ## Scalar tax

Work at one window. In positive degree assess the tax using the
ticket rule for each marking of the given cell. The base "wage" `a`
in `Levy` is intended to be

* the sum of the wages of input tags (including wages on the actual
  leaf content, not just type),
* plus a bonus for a nonzero tone index,
* less any costs, such as the number of derivatives times `N`.

The marking correction `Award.pot` gives extra credit per *marked*
letter (track normalization of each of the many high modes, exactly)
and subtracts 400 fees per unmarked letter.

We keep degree `n` (number of input tags) separate from multiset size,
as there are also non-leaf tags. The degree in this file can be a
natural number, not a multi-index. The pre-inversion version of the
tax is indicated by the `pre` flag; multiplying two positive degree
cells pays it automatically.

For the large tone convolution see `Levy.convolution` (positive
degrees): the bonus for nonzero tone is needed exactly here. Degree
zero is the single cell at tone zero; thus multiplication involving
it is pointwise, not the large convolution.
-/

structure Award (A : Type) where
  scheme : Scheme A
  gain : ℝ
  fee : ℝ

namespace Award

variable {A : Type}

def pot (R : Award A) (n : ℕ) (S : Finset A) (a : ℝ) :=
  a + S.card * R.gain - (n - (S.card : ℝ)) * (400 * R.fee)

abbrev Marks (R : Award A) := R.scheme.Marks

abbrev ticket (R : Award A) := R.scheme.ticket

open Prim.Window WF

def Levy (R : Award A) (W : Window) (pre : Prop)
    (n : ℕ) (m : Multiset A) (a : ℝ) (f : X4 → KC) : Prop :=
  if n = 0 then W.Slow a f else
    ∀ S, R.Marks m S → W.Wallet (R.ticket n S) pre (R.pot n S a) f

variable {R : Award A} {W : Window} {pre pre₁ pre₂ : Prop}
  {n n' : ℕ} {m m' : Multiset A} {a b : ℝ} {f g : X4 → KC}

theorem levy_pos (hn : n ≠ 0) :
    R.Levy W pre n m a f ↔
      ∀ S, R.Marks m S → W.Wallet (R.ticket n S) pre (R.pot n S a) f := by
  rw [Levy, ite_eq_right hn]

theorem levy_zero : R.Levy W pre 0 m a f ↔ W.Slow a f := by
  rw [Levy, ite_eq_left rfl]

theorem Levy.at_marks (hf : R.Levy W pre n m a f) (hn : n ≠ 0)
    {S} (hS : R.Marks m S) :
    W.Wallet (R.ticket n S) pre (R.pot n S a) f :=
  (levy_pos hn).mp hf S hS

theorem pot_merge [DecidableEq A] (R : Award A) {S S' : Finset A} (h : Disjoint S S') :
    R.pot (n+n') (S ∪ S') (a+b) = R.pot n S a + R.pot n' S' b := by
  simp only [pot, Finset.card_union_of_disjoint h, Nat.cast_add]
  ring

theorem pot_add (R : Award A) (n) (S) (a b) :
    R.pot n S (a+b) = R.pot n S a + b := by unfold pot; ring

theorem pot_empty (R : Award A) (a : ℝ) :
    R.pot 1 ∅ a = a - 400 * R.fee := by simp [pot]

theorem pot_singleton (R : Award A) (i : A) (a : ℝ) :
    R.pot 1 {i} a = a + R.gain := by simp [pot]

/-- Inserting a positive tag with the same marks. -/
theorem pot_step (R : Award A) (n n') (S) (a b) :
    R.pot (n+n') S (a+b) = R.pot n S a + b - n' * (400 * R.fee) := by
  simp only [pot, Nat.cast_add]
  ring

namespace Levy

theorem mono (hf : R.Levy W pre n m a f) (h : b ≤ a) :
    R.Levy W pre n m b f := by
  unfold Levy at *
  split at hf <;> rename_i e
  · rw [ite_eq_left e]
    exact hf.mono h
  · rw [ite_eq_right e]
    exact fun S hS => (hf S hS).mono (by unfold pot; rarith [h])

theorem weaken (hf : R.Levy W True n m a f) (hW : W.Ok) :
    R.Levy W pre n m a f := by
  by_cases e : n = 0
  · rwa [e, levy_zero] at hf ⊢
  · exact (levy_pos e).mpr (fun _ hS => (hf.at_marks e hS).weaken hW)

variable [PacketTheory]

theorem zero : R.Levy W pre n m a 0 := by
  unfold Levy
  split
  · exact Slow.const .zero
  · exact fun _ _ => .zero

theorem add (hf : R.Levy W pre n m a f) (hg : R.Levy W pre n m a g) :
    R.Levy W pre n m a (f+g) := by
  unfold Levy at *
  split_ifs at *
  · exact hf.add hg
  · exact fun S hS => (hf S hS).add (hg S hS)

theorem sum {ι : Type*} {S : Finset ι} {F : ι → X4 → KC}
    (h : ∀ i ∈ S, R.Levy W pre n m a (F i)) :
    R.Levy W pre n m a (∑ i ∈ S, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

/-- Multiplication by a degree zero factor. -/
theorem slow (hf : R.Levy W pre n m a f) (hg : W.Slow b g) :
    R.Levy W pre n m (b+a) (g*f) := by
  by_cases e : n = 0
  · rw [e, levy_zero] at hf ⊢
    exact hg.mul hf
  · rw [levy_pos e]
    intro S hS
    rw [add_comm, pot_add, add_comm]
    exact hg.wallet (hf.at_marks e hS)

/-- Multiplying two positive degrees. Use also `weaken` to pay
the tax with any flag. -/
theorem mul (hf : R.Levy W pre₁ n m a f) (hg : R.Levy W pre₂ n' m' b g)
    (hn : n ≠ 0) (hn' : n' ≠ 0)
    (hm : m.card ≤ n) (hm' : m'.card ≤ n') (hR : R.scheme.Good) (hW : W.Ok) :
    R.Levy W True (n+n') (m+m') (a+b) (f*g) := by
  classical
  rw [levy_pos (by omega)]
  intro S hS
  obtain ⟨S₁, S₂, h₁, h₂, hd, rfl⟩ := Scheme.Marks.split hS
  rw [pot_merge R hd]
  exact (hf.at_marks hn h₁).mul (hg.at_marks hn' h₂) hW (hR.merge h₁ h₂ hd hm hm')

theorem convolution [IntegrationTheory] [GenericAPI.FubiniTheory]
    {B B₀ : Type} [Reps B B₀] [AddCommGroup B] {μ : MeasureZ B} [μ.Finite]
    {f g : B → X4 → KC} {v : ℝ} (j : B)
    (hf : ∀ i, R.Levy W pre₁ n m (a + bonus v i) (f i))
    (hg : ∀ i, R.Levy W pre₂ n' m' (b + bonus v i) (g i))
    (hn : n ≠ 0) (hn' : n' ≠ 0)
    (hm : m.card ≤ n) (hm' : m'.card ≤ n') (hR : R.scheme.Good) (hW : W.Ok)
    (atoms : Atoms μ) (hv : 0 ≤ v) (mass : Price (-v) μ.mass)
    (lift : LiftsOn (fun ix : B × X4 => f ix.1 ix.2 * g (j-ix.1) ix.2)
      (μ.set ×ˢ disc 0 W.X)) :
    R.Levy W True (n+n') (m+m') (a+b + bonus v j)
      (fun x => ∫ᶻ i, f i x * g (j-i) x ∂μ) := by
  classical
  rw [levy_pos (by omega)]
  intro S hS
  obtain ⟨S₁, S₂, h₁, h₂, hd, rfl⟩ := Scheme.Marks.split hS
  rw [pot_add, pot_merge R hd]
  refine Wallet.convolution (pre := pre₁) (pre' := pre₂) hW atoms j ?_ ?_
    (hR.merge h₁ h₂ hd hm hm') lift hv mass
  · intro i; rw [← pot_add]; exact (hf i).at_marks hn h₁
  · intro i; rw [← pot_add]; exact (hg i).at_marks hn' h₂

end Levy

end Award

variable [Request] [Design] [Forecast] {A : Type} {s : Stage}

namespace Place

def award (P : Place A) (s : Stage) (note : A → Note) (gain : ℝ) : Award A :=
  ⟨P.scheme s note, gain, fee s⟩

def window (P : Place A) (s : Stage) (X : X4) : Window :=
  ⟨X, coneAt s.toPlane X, P.ε, s.bandN, fee s⟩

theorem Fit.ok {P : Place A} {note} (h : P.Fit s note) (hs : s.Valid) (X : X4) :
    (P.window s X).Ok :=
  ⟨coneAt_good (Marking.plane hs.frame.plane _).1,
   h.sign, Marking.n_pos s, fee_nonneg s⟩

end Place

namespace Marking

/-- If marking an arbitrary subset of probe letters,
we need drop at most five (principals). -/
theorem marks {N : ℕ} (s : Stage) (y ε : K) (f : Quire N → A)
    (note : A → Note)
    {m : Multiset A} {S : Finset A} (hm : ∀ i ∈ S, i ∈ m)
    (hf : ∀ i ∈ S, i ∈ Finset.univ.val.map f) :
    ∃ S' : Finset A, S.card ≤ S'.card + 5 ∧ S' ⊆ S ∧
      ((place y ε f).scheme s note).Marks m S' := by
  classical
  let bad := Finset.univ.image (fun i => f (.inl i))
  have hb : bad.card ≤ 5 :=
    Finset.card_image_le.trans (by simp)
  have hsub : S \ bad ⊆ S := Finset.sdiff_subset
  refine ⟨_, ?_, hsub, ?_, fun i hi => hm i (hsub hi)⟩
  · exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hb _)
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp (hf i (hsub hi))
    cases j with
    | inl j =>
      exact ((Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)).elim
    | inr j => exact ⟨j, rfl⟩

/-- Cash out after losing up to five marks and paying a one-time
output loss. -/
theorem cash (P : Place A) (note : A → Note)
    (n : ℕ) (S S' : Finset A) (a : ℝ) {gain : ℝ}
    (hg : gain ≤ fee s) (h : S.card ≤ S'.card + 5)
    (hsub : S' ⊆ S) (hc : S.card ≤ n) :
    a + S.card * gain - (1 + n - (S.card : ℝ)) * s.fy (s.v 190) ≤
      (P.award s note gain).pot n S' a - 100 * fee s := by
  have hf := fee_nonneg s
  have d : 0 ≤ (S.card : ℝ) - S'.card :=
    sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card hsub)
  have h₁ : (S.card : ℝ) ≤ S'.card + 5 := by exact_mod_cast h
  have h₂ : 0 ≤ (n : ℝ) - S.card := sub_nonneg.mpr (by exact_mod_cast hc)
  have h₃ : 10000 * fee s ≤ s.fy (s.v 190) := by eprice [s.weight_pos]
  simp only [Award.pot, Place.award]
  rarith [d * hg, h₁ * hf, h₂ * h₃, h₂ * hf, h₃, hf]

end Marking

/-! ## Sharp inversion rule

Here is the exact packet accounting used at the near, high charge
hard slots. Work directly on the near site, after pullback.
Source expense is measured for the density, field expense for the
metric. Apart from slow modulations (to compare an effective and a
literal carrier) these are the same expenses imposed in the scalar
algebra.

Of the inversion facts we use

* local band control `Seen`;
* toric momentum of every grab, `Momentum`;
* packet transfer (below as hypothesis `inv`).

The marked singletons, not treated by this transfer rule, use their
own packet estimate. We also record rough casing rules, e.g., to
recover a price for soft solves without knowing that the ticket is
mixed.
-/

namespace Place

open WF Prim.Window

def Expense (P : Place A) (s : Stage) (T : Ticket) (pre : Prop) (a : ℝ)
    (u : MF) : Prop :=
  ∀ X, Price 0 (X 2) → ∀ i j,
    (P.window s X).Wallet T pre a (fun Y => u Y i j)

def Seen (s : Stage) (u : MF) : Prop :=
  ∀ X, Price 0 (X 2) → ∀ i j,
    Screen s.bandN (fun Y => u Y i j) X

def Momentum (s : Stage) (u : MF) (b q : K) : Prop :=
  ∀ ⦃X⦄, Price 0 (X 2) → ∀ ⦃k p⦄, GrabM s.bandN u X k p →
    High 0 (k 0 - b / s.n) ∧ High 0 (k 1 - q / s.n)

variable {P : Place A} {note : A → Note} {T : Ticket} {pre : Prop} {a c p : ℝ}
  {u v : MF} {b q : K} {X k : X4}

theorem Expense.mono (hu : P.Expense s T pre a u) (h : c ≤ a) :
    P.Expense s T pre c u :=
  fun X hX i j => (hu X hX i j).mono h

theorem Expense.pay (hu : P.Expense s T pre a u) (hX : Price 0 (X 2))
    (h : GrabM s.bandN u X k p) :
    Paid (fee s) T pre a (coneAt s.toPlane X) X (P.ε • k) p :=
  let ⟨i, j, g⟩ := h
  (hu _ hX i j).pay g

theorem Momentum.ray
    (hm : Momentum s u b q) (hp : P.Fit s note)
    (hb : Price (-s.bandN) b) (hq : ExactPrice (-s.bandN) q)
    (hX : Price 0 (X 2)) (h : GrabM s.bandN u X k p)
    (hc : High 0 (char s.toPlane X k)) :
    Ray P.ε (b / s.n) (q / s.n) s.toPlane X k := by
  refine ⟨hp.sign, ?_, ?_, (hm hX h).1, (hm hX h).2, hc⟩
  · simpa only [sub_self] using hb.div (Marking.n_price s).low
  · simpa only [sub_self] using (hq.div (Marking.n_price s)).low

theorem Expense.transit
    (hp : P.Fit s note) (hb : Price (-s.bandN) b) (hq : ExactPrice (-s.bandN) q)
    (hu : P.Expense s T True (a - 2*s.bandN) u)
    (hv : Seen s v)
    (mu : Momentum s u b q) (mv : Momentum s v b q)
    (inv : ∀ X, Price 0 (X 2) → ∀ k p, GrabM s.bandN v X k p →
      GrabM s.bandN u X k (p - 2*s.bandN) ∨
      (High 0 (char s.toPlane X k) ∧
        ∃ Y l, Price 0 (Y 2) ∧ High 0 (char s.toPlane Y l) ∧
          GrabM s.bandN u Y l (p - 2*s.bandN + 11*fee s))) :
    P.Expense s T False a v := by
  intro X hX i j
  refine ⟨hv X hX i j, ?_⟩
  intro k p h
  have gv : GrabM s.bandN v X k p := ⟨i, j, h⟩
  change Paid (fee s) T False a (coneAt s.toPlane X) X (P.ε • k) p
  rcases inv _ hX _ _ gv with g | ⟨cx, _, _, hy, cy, g⟩
  · exact ((hu.pay hX g).pre_mono (fee_nonneg s) (fun _ => trivial)).scale (by rarith)
  · exact (hu.pay hy g).transit (fee_nonneg s)
      (mu.ray hp hb hq hy g cy)
      (mv.ray hp hb hq hX gv cx) (by rarith)

omit [Request] [Design] [Forecast] in
theorem near_width {Y : X4} (hX : Price 0 (X 2)) (hY : Y ∈ disc 0 X) :
    Price 0 (Y 2) := by
  simpa using ((mem_disc.mp hY).price.apply 2).add hX

theorem Expense.singleton [PacketTheory]
    (hp : P.Fit s note) {i : A} (hi : P.Eligible i)
    (hu : Seen s u)
    (mu : Momentum s u ((note i).b - P.y*(note i).q) (note i).q)
    (coarse : ∀ X, Price 0 (X 2) → Price (a - fee s) (u X))
    (singleton : ∀ X, Price 0 (X 2) → ∀ k p, GrabM s.bandN u X k p →
      High 0 (char s.toPlane X k) ∧
      (High 0 (Place.turn s P.y (note i) X) ∨ a ≤ p)) :
    P.Expense s ((P.scheme s note).ticket 1 {i}) False a u := by
  intro X hX r t
  have su := hu X hX r t
  refine ⟨su, ?_⟩
  intro k p h
  have gu : GrabM s.bandN u X k p := ⟨r, t, h⟩
  obtain ⟨hc, cost⟩ := singleton _ hX _ _ gu
  have hq := hp.q i hi
  have pitch := hp.pitch i hi
  have eq : (note i).b - P.y*(note i).q = ((note i).pitch - P.y) * (note i).q := by
    rw [sub_mul, Note.pitch, div_mul_cancel₀ _ hq.ne_zero]
  have hb : Price (-s.bandN) ((note i).b - P.y*(note i).q) := by
    simpa only [eq, zero_add] using pitch.mul hq.price
  let T := (P.scheme s note).ticket 1 {i}
  have ray := mu.ray hp hb hq hX gu hc
  change Paid (fee s) T False a (coneAt s.toPlane X) X (P.ε • k) p
  refine ray.singleton ?_ ?_ ⟨i, Finset.mem_singleton_self i, rfl⟩ ?_ ?_
  · exact Finset.card_singleton _
  · rw [← mul_div_assoc]
    exact div_pos (hp.pos i hi) (mon_pos _)
  · rw [eq, mul_div_assoc, mul_div_cancel_right₀ _ ray.q.ne_zero]
    change High 0 (((note i).pitch - P.y) - ((note i).pitch - P.y))
    rw [sub_self]
    exact .zero
  · rcases cost with turn|ok
    · have ht : T.Turn X := ⟨i, Finset.mem_singleton_self i, turn⟩
      rw [unit, ite_eq_left ht, mul_one]
      obtain ⟨Y, hY, fail⟩ := h.point su
      apply le_of_not_ge
      intro e
      have hY2 : Price 0 (Y 2) := by
        exact near_width hX hY
      exact fail ((coarse _ hY2).mono e r t)
    · exact (sub_le_self _ (mul_nonneg (fee_nonneg _) (unit_lo _))).trans ok

namespace Expense

variable [PacketTheory]

theorem mul {f : X4 → KC} (hu : P.Expense s T pre a u)
    (hf : ∀ X, Price 0 (X 2) → (P.window s X).Slow c f) :
    P.Expense s T pre (c+a) (fun X => f X • u X) :=
  fun X hX i j => (hf X hX).wallet (hu X hX i j)

theorem scale {z : KC} (hu : P.Expense s T pre a u) (hz : Price c z) :
    P.Expense s T pre (c+a) (z • u) :=
  mul hu (f := fun _ => z) (fun _ _ => .const hz)

theorem coarse (hu : P.Expense s T pre a u) (hp : P.Fit s note) (hs : s.Valid)
    (hX : Price 0 (X 2)) :
    Price (a - fee s) (u X) :=
  fun i j => (hu X hX i j).coarse (hp.ok hs X)

theorem easy (hp : P.Fit s note) (hs : s.Valid) (hm : ¬ T.Pure)
    (hu : Seen s u) (h : ∀ X, Price 0 (X 2) → Price (a + 372 * fee s) (u X)) :
    P.Expense s T pre a u :=
  fun X hX i j => Wallet.easy (hp.ok hs X) hm (hu X hX i j)
    (fun Y hY => h Y (near_width hX hY) i j)

end Expense

end Place

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prim
