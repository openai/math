module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Layout
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# The local dictionary for final splitting

A letter records one axial harmonic. Either the empty letter or
a clause (`Layout`). Short products add axial index, charge and
phase exactly (`Merge`).

We prove the dictionary algebra behind this rule: it works at
a point if available packets are on a common sheet and have the
completion property: if all but one of the old packet and legs
of a transaction are available, so is the last. Separate geometry
will handle that property, and arrangement on a common sheet.

Also interpret pure harmonics (`Stage.Pure`) and the labels on
signed subsets of one transaction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide E.Place
open scoped Matrix

section Charges

variable [Request] [Design]

@[simp] theorem trim_add (k l : Charge) : trim (k+l) = trim k + trim l := by
  ext i
  simp only [trim, Pi.add_apply]
  omega

@[simp] theorem trim_neg (k : Charge) : trim (-k) = -trim k := by
  ext i
  simp only [trim, Pi.neg_apply]
  omega

@[simp] theorem trim_zero : trim 0 = 0 := by ext; simp [trim]

@[simp] theorem trim_mark (k : Charge) : trim k mark = 0 := sub_self _

@[simp] theorem small_zero (n : ℕ) : Small 0 n := by intro i; simp

theorem Small.mono {k : Charge} {m n} (h : Small k m) (a : m ≤ n) :
    Small k n := fun i => (h i).trans a

theorem Small.add {k l : Charge} {m n} (h : Small k m) (g : Small l n) :
    Small (k+l) (m+n) :=
  fun i => (Int.natAbs_add_le ..).trans (Nat.add_le_add (h i) (g i))

@[simp] theorem small_neg {k : Charge} {n} : Small (-k) n ↔ Small k n := by simp [Small]

theorem Small.neg {k : Charge} {n} (h : Small k n) : Small (-k) n := small_neg.mpr h

theorem trim_inj {i} {k l : Charge} (h : k i = l i) (e : trim k = trim l) :
    k = l := by
  ext j
  have a := congrFun e i
  have b := congrFun e j
  unfold trim at a b
  omega

@[simp] theorem trim_single (i) (n : ℤ) : trim (Pi.single i n) = n • note i := by
  ext j
  simp [trim, note, Pi.single_apply, mul_sub]

theorem mark_ne_second : mark ≠ second := Fin.ne_of_val_ne (by simp [mark, second])

theorem rest (i j : Leg) : ∃ l, l ≠ i ∧ l ≠ j := by
  have h : 2 < Fintype.card Leg := by rw [Fintype.card_fin, arity]; eprice []
  by_contra! g
  have e : Finset.univ ⊆ ({i,j} : Finset Leg) := by
    intro l _
    simpa [or_iff_not_imp_left] using g l
  exact h.not_ge (by simpa using
    ((Finset.card_le_card e).trans (Finset.card_insert_le ..)))

theorem note_small (i) (n : ℤ) (m : ℕ) :
    Small (n • note i) m ↔ n.natAbs ≤ m := by
  rw [← trim_single]
  constructor
  · intro h
    by_cases e : mark = i
    · obtain ⟨l,hl,_⟩ := rest i i
      simpa [trim,e,hl] using h l
    · simpa [trim,e] using h i
  · intro h j
    simp only [trim, Pi.single_apply]
    split_ifs <;> simp [h]

theorem note_inj {i j} {n m : ℤ} (hn : n ≠ 0) (e : n • note i = m • note j) :
    i = j ∧ n = m := by
  obtain ⟨l,hi,hj⟩ := rest i j
  rw [← trim_single, ← trim_single] at e
  have a := congrFun (trim_inj (i := l) (by simp [hi,hj]) e) i
  by_cases h : i=j
  · exact ⟨h, by simpa [h] using a⟩
  · exact (hn (by simpa [h] using a)).elim

end Charges

variable [Zoom]

namespace Phase

@[simp] theorem value_zero (l g ξ q) :
    (0:Phase).value l g ξ q = 0 := by
  unfold value base
  change 0 * _ + 0 * _ + MvPolynomial.eval _ 0 + 0 * _ = _
  simp

@[simp] theorem value_add (p p' : Phase) (l g ξ q) :
    (p+p').value l g ξ q = p.value l g ξ q + p'.value l g ξ q := by
  unfold value base
  change (p.energy + p'.energy) * _ + (p.z+p'.z) * _ +
    MvPolynomial.eval _ (p.trans+p'.trans) + (p.k+p'.k)*_ = _
  rw [add_mul, add_mul, map_add, add_mul]
  abel

def valueAdd (l : Lamp) (g : Glass) (ξ : K) (q : KV 4) : Phase →+ K :=
  ⟨⟨fun p => p.value l g ξ q, value_zero ..⟩, fun p p' => value_add p p' ..⟩

@[simp] theorem value_neg (p : Phase) (l g ξ q) :
    (-p).value l g ξ q = -p.value l g ξ q := map_neg (valueAdd ..) p

end Phase

variable [Request] [Design] [Forecast]

namespace Stage

variable {C : Cast} (S : Stage C)

/-- Dictionary hypotheses. -/
structure Book (y : Slip) : Prop where
  closed : C.Closed y
  roster : S.Roster y
  pay (t) : ∑ i, S.wave t i = C.phase (S.pay t)
  pay_ax (t) : ∑ i, S.pitch t i = C.ax (S.pay t)
  pos (t) : 0 < C.ax (S.pay t)
  len (t) : C.len (S.pay t) ≤ 2 * shoot y

variable {S} in
theorem Clear.book {y b mz} (h : S.Clear y b mz) (hc : C.Closed y) :
    S.Book y :=
  ⟨hc, h.roster, h.bank.pay, h.bank.pay_ax,
    fun _ => h.bank.pos _, fun _ => h.bank.len _⟩

/-- A letter is empty or a clause. -/
inductive Letter
  | zero
  | ink (c : S.Clause)

instance : Zero S.Letter := ⟨.zero⟩

namespace Letter

variable {S}

def ax : S.Letter → K
  | .zero => 0
  | .ink c => S.ax c

def key : S.Letter → Charge
  | .zero => 0
  | .ink c => S.key c

def len : S.Letter → K
  | .zero => 0
  | .ink c => S.len c

def theme (y : Slip) : S.Letter → K → K → KV 4 → K
  | .zero => 0
  | .ink c => S.theme y c

def tx : S.Letter → Option S.Tx
  | .zero => none
  | .ink c => S.atTx c

instance : Neg S.Letter where
  neg
  | .zero => 0
  | .ink c => .ink (S.flip c)

/-- The letter is allowed on this sheet. -/
def Here (y : Slip) : S.Letter → K → K → KV 4 → Prop
  | .zero => fun _ _ _ => True
  | .ink c => S.At y c

omit [Forecast] in
@[simp] theorem zero_eq : (.zero : S.Letter) = 0 := rfl

omit [Forecast] in
@[simp] theorem ax_zero : ax (0 : S.Letter) = 0 := rfl

omit [Forecast] in
@[simp] theorem ax_ink (c : S.Clause) : ax (ink c) = S.ax c := rfl

omit [Forecast] in
@[simp] theorem key_zero : key (0 : S.Letter) = 0 := rfl

omit [Forecast] in
@[simp] theorem key_ink (c : S.Clause) : key (ink c) = S.key c := rfl

omit [Forecast] in
@[simp] theorem len_zero : len (0 : S.Letter) = 0 := rfl

omit [Forecast] in
@[simp] theorem len_ink (c : S.Clause) : len (ink c) = S.len c := rfl

@[simp] theorem theme_zero (y : Slip) : theme y (0 : S.Letter) = 0 := rfl

@[simp] theorem theme_ink (y : Slip) (c : S.Clause) : theme y (ink c) = S.theme y c := rfl

omit [Forecast] in
@[simp] theorem tx_zero : tx (0 : S.Letter) = none := rfl

omit [Forecast] in
@[simp] theorem tx_ink (c : S.Clause) : tx (ink c) = S.atTx c := rfl

@[simp] theorem here_zero (y : Slip) (ξ η q) : Here y (0 : S.Letter) ξ η q := trivial

@[simp] theorem here_ink (y : Slip) (c : S.Clause) : Here y (ink c) = S.At y c := rfl

omit [Forecast] in
@[simp] theorem neg_zero : -(0:S.Letter) = 0 := rfl

omit [Forecast] in
@[simp] theorem neg_ink (c : S.Clause) : -(ink c) = ink (S.flip c) := rfl

end Letter

variable {S}

/-- Label in a local catalogue: this ray, and only this transaction if any. -/
def Letter.In (r : C.Ray) (T : Option S.Tx) : S.Letter → Prop
  | .zero => True
  | .ink c => S.ray c = r ∧ (∀ t, S.atTx c = some t → T = some t)

/-- Product in a local catalogue. -/
structure Merge (y : Slip) (a b c : S.Letter) : Prop where
  ax : c.ax = a.ax + b.ax
  key : c.key = a.key + b.key
  theme : c.theme y = a.theme y + b.theme y
  len : c.len ≤ a.len + b.len
  common : ∃ T : Option S.Tx,
    (∀ t, a.tx = some t → T = some t) ∧
    (∀ t, b.tx = some t → T = some t) ∧
    (∀ t, c.tx = some t → T = some t)

/-- Frequency and phase corresponding to leg counts. -/
def bill (S : Stage C) (t : S.Tx) (k : Charge) : K :=
  ∑ i, k i * S.pitch t i

def song (S : Stage C) (t : S.Tx) (k : Charge) : Phase :=
  ∑ i, k i • S.wave t i

namespace Book

variable {y : Slip} (B : S.Book y)
include B

theorem bare (a : S.Letter) : a.tx = none ↔ a.key = 0 := by
  cases a
  · exact iff_of_true rfl rfl
  · exact B.roster.bare _

theorem zero {a : S.Letter} : a.ax = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  cases a
  · rfl
  · exact (B.roster.ne _ h).elim

theorem unique {r T T'} {a b : S.Letter}
    (ha : a.In r T) (hb : b.In r T') (e : a.ax = b.ax) :
    a = b := by
  cases a
  · exact (B.zero.mp e.symm).symm
  cases b
  · exact B.zero.mp e
  exact congrArg Letter.ink (B.roster.unique (ha.1.trans hb.1.symm) e)

theorem length (a : S.Letter) : 0 ≤ a.len := by
  cases a
  · exact le_rfl
  · exact B.closed.len_nonneg _

theorem key_mark (a : S.Letter) : a.key mark = 0 := by
  cases a
  · rfl
  · exact B.roster.zero _

end Book

omit [Forecast] in
theorem Letter.In.tx {r T} {a : S.Letter} (h : a.In r T) (t) (e : a.tx = some t) :
    T = some t := by
  cases a
  · contradiction
  · exact h.2 t e

section
omit [Forecast]
variable (S) (t : S.Tx)

@[simp] theorem bill_add (k l) :
    S.bill t (k+l) = S.bill t k + S.bill t l := by
  simp [bill, add_mul, Finset.sum_add_distrib]

@[simp] theorem bill_zero : S.bill t 0 = 0 := by simp [bill]

@[simp] theorem bill_single (i) (m : ℤ) :
    S.bill t (Pi.single i m) = m * S.pitch t i := by
  rw [bill, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro _ _ e
    simp [e])]
  simp

@[simp] theorem song_add (k l) :
    S.song t (k+l) = S.song t k + S.song t l := by
  simp [song, add_smul, Finset.sum_add_distrib]

@[simp] theorem song_zero : S.song t 0 = 0 := by simp [song]

@[simp] theorem song_single (i) (m : ℤ) :
    S.song t (Pi.single i m) = m • S.wave t i := by
  rw [song, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro _ _ e
    simp [e])]
  simp

end

namespace Book

variable {y : Slip} (B : S.Book y)
variable {r : C.Ray} {T : Option S.Tx}

include B

theorem label_zero {a : C.Label} (h : C.ax a = 0) :
    C.len a = 0 ∧ C.phase a = 0 := by
  obtain ⟨i,e,z,p⟩ := B.closed.zero (C.ray a)
  exact B.closed.unique e (z.trans h.symm) ▸ p

private def Tail (a : C.Label) : S.Letter → Prop
  | .zero => C.ax a = 0
  | .ink c => S.part c = a

private theorem exists_tail {a : S.Letter} (h : a.In r T) :
    ∃ i, C.ray i = r ∧ Tail i a := by
  cases a
  · obtain ⟨i,e,z,-⟩ := B.closed.zero r
    exact ⟨i,e,z⟩
  · exact ⟨_, h.1, rfl⟩

private theorem tail_len {a : S.Letter} {i} (w : Tail i a) : a.len = C.len i := by
  cases a
  · exact (B.label_zero w).1.symm
  · exact congrArg C.len w

private theorem issue_bare (T : Option S.Tx) (i : C.Label) (h : C.len i ≤ long y) :
    ∃ a : S.Letter, a.In (C.ray i) T ∧ Tail i a ∧ a.key = 0 := by
  by_cases z : C.ax i = 0
  · exact ⟨0,trivial,z,rfl⟩
  obtain ⟨c,tc,e⟩ := B.roster.old_cover i z h
  refine ⟨.ink c, ⟨congrArg C.ray e, ?_⟩, e, (B.roster.bare c).mp tc⟩
  simp [tc]

private theorem issue (t : S.Tx) (i : C.Label) (ray : C.ray i = S.onRay t)
    (h : C.len i ≤ long y) {k} (small : Small k (long y)) (mark0 : k mark = 0) :
    ∃ a : S.Letter, a.In (S.onRay t) (some t) ∧ Tail i a ∧ a.key = k := by
  by_cases e : k = 0
  · rw [e, ← ray]
    exact B.issue_bare _ i h
  obtain ⟨c,tc,f,g⟩ := B.roster.new_cover t i k h ray small mark0 e
  exact ⟨.ink c, ⟨(B.roster.new tc).1, fun _ eq => tc.symm.trans eq⟩, f, g⟩

private def main (C : Cast) (r : C.Ray) (p : Phase) (ξ _η : K) (q : KV 4) : K :=
  p.value C.lamp (C.pane r) ξ q

private theorem old {a : S.Letter} (h : a.In r T) (z : a.key = 0)
    {i} (w : Tail i a) :
    a.ax = C.ax i ∧ a.theme y = main C r (C.phase i) := by
  cases a with
  | zero =>
    refine ⟨Eq.symm w, ?_⟩
    rw [(B.label_zero w).2]
    funext _ _ _
    exact (Phase.value_zero ..).symm
  | ink c =>
    change S.part c = i at w
    subst i
    have tc := (B.roster.bare c).mpr z
    obtain ⟨a,b⟩ := B.roster.old tc
    refine ⟨a, ?_⟩
    funext _ _ _
    simp [theme, main, h.1, b, secondary, tc]

/-- Phase with secondary part for this transaction. -/
def around (S : Stage C) (y : Slip) (r : C.Ray) (t : S.Tx) (k : Charge)
    (p : Phase) (ξ η : K) (q : KV 4) : K :=
  p.value C.lamp (C.pane r) ξ q +
    k second * S.keyFreq y t η * S.offset t second ((C.pane r).back q)

theorem hosted {t} {a : S.Letter} (h : a.In r (some t)) (z : a.key ≠ 0) :
    a.tx = some t := by
  cases e : a.tx
  · exact (z ((B.bare _).mp e)).elim
  · exact (h.tx _ e).symm

private theorem here {t} {a : S.Letter} (h : a.In r (some t))
    {i} (w : Tail i a) :
    a.ax = C.ax i + S.bill t a.key ∧
      a.theme y = around S y r t a.key (C.phase i + S.song t a.key) := by
  by_cases z : a.key = 0
  · obtain ⟨e,d⟩ := B.old h z w
    rw [z, bill_zero, song_zero, add_zero, add_zero, d]
    refine ⟨e, ?_⟩
    funext _ _ _
    simp [around, main]
  have tc := B.hosted h z
  cases a with
  | zero => contradiction
  | ink c =>
    change S.atTx c = _ at tc
    change S.part c = i at w
    subst i
    obtain ⟨-,a,b⟩ := B.roster.new tc
    refine ⟨a, ?_⟩
    funext _ _ _
    rw [Letter.theme_ink, theme, h.1, b, secondary, tc]
    rfl

theorem unhosted {a : S.Letter} (h : a.In r none) : a.key = 0 := by
  rw [← B.bare]
  cases e : a.tx
  · rfl
  · cases h.tx _ e

theorem merge {a b : S.Letter} (ha : a.In r T) (hb : b.In r T)
    (ray : ∀ t, T = some t → r = S.onRay t)
    (small : Small (a.key + b.key) (long y)) (h : a.len + b.len ≤ long y) :
    ∃ c, c.In r T ∧ Merge y a b c := by
  obtain ⟨i,ei,u⟩ := B.exists_tail ha
  obtain ⟨j,ej,v⟩ := B.exists_tail hb
  rw [B.tail_len u, B.tail_len v] at h
  have g : long y ≤ tests y := by unfold long tests; eprice []
  obtain ⟨k,ek,ax,len,phase⟩ := B.closed.add (ei.trans ej.symm)
    (h.trans (by exact_mod_cast g))
  rw [ei] at ek
  obtain ⟨c,hc,w,key⟩ : ∃ c : S.Letter, c.In r T ∧ Tail k c ∧ c.key = a.key + b.key := by
    cases T with
    | none =>
      rw [B.unhosted ha, B.unhosted hb, add_zero, ← ek]
      exact B.issue_bare _ _ (len.trans h)
    | some t =>
      rw [ray t rfl]
      exact B.issue t k (ek.trans (ray t rfl)) (len.trans h) small (by simp [B.key_mark])
  have lenc : c.len ≤ a.len + b.len := by
    rwa [B.tail_len u, B.tail_len v, B.tail_len w]
  refine ⟨c, hc, ?_⟩
  suffices h : c.ax = _ ∧ c.theme y = _ from
    ⟨h.1,key,h.2,lenc,T,ha.tx,hb.tx,hc.tx⟩
  cases T with
  | none =>
    obtain ⟨a1,a2⟩ := B.old ha (B.unhosted ha) u
    obtain ⟨b1,b2⟩ := B.old hb (B.unhosted hb) v
    obtain ⟨c1,c2⟩ := B.old hc (B.unhosted hc) w
    rw [a1,a2,b1,b2,c1,c2,phase]
    exact ⟨ax, funext fun _ => funext fun _ => funext fun _ => Phase.value_add ..⟩
  | some t =>
    obtain ⟨a1,a2⟩ := B.here ha u
    obtain ⟨b1,b2⟩ := B.here hb v
    obtain ⟨c1,c2⟩ := B.here hc w
    rw [a1,a2,b1,b2,c1,c2,phase,ax,key,bill_add,song_add]
    rw [add_add_add_comm (C.phase i)]
    refine ⟨add_add_add_comm .., ?_⟩
    funext _ _ _
    simp only [Pi.add_apply, around]
    rw [Phase.value_add, Int.cast_add, add_mul, add_mul, add_add_add_comm]

/-! ## Harmonics -/

variable {c : S.Clause} {t : S.Tx} {i : Leg} {n : ℤ}

theorem along_ne (h : S.Along c t i n) : n ≠ 0 := fun e => by
  have a := (B.roster.bare c).mpr (by rw [h.2,e,zero_smul])
  rw [h.1] at a
  contradiction

theorem along_unique {t' i' n'} (h : S.Along c t i n) (g : S.Along c t' i' n') :
    t = t' ∧ i = i' ∧ n = n' :=
  ⟨Option.some.inj (h.1.symm.trans g.1),
    note_inj (B.along_ne h) (h.2.symm.trans g.2)⟩

theorem bill_trim (t : S.Tx) (k) :
    S.bill t k = S.bill t (trim k) + k mark * C.ax (S.pay t) := by
  rw [← B.pay_ax, Finset.mul_sum, bill, bill, ← Finset.sum_add_distrib]
  simp only [← add_mul, ← Int.cast_add, trim, sub_add_cancel]

theorem song_trim (t : S.Tx) (k) :
    S.song t k = S.song t (trim k) + k mark • C.phase (S.pay t) := by
  rw [← B.pay, Finset.smul_sum, song, song, ← Finset.sum_add_distrib]
  simp only [← add_smul, trim, sub_add_cancel]

end Book

omit [Forecast] in
theorem Along.bound {c : S.Clause} {t i n m} (h : S.Along c t i n) (sm : Small (S.key c) m) :
    n.natAbs ≤ m := (note_small i ..).mp (by rwa [← h.2])

end Stage

namespace Cast.Closed

variable {C : Cast} {y : Slip}

theorem times_nat (h : C.Closed y) (a : C.Label) (n : ℕ)
    (hn : n * C.len a ≤ tests y) :
    ∃ b, C.ray b = C.ray a ∧ C.ax b = n * C.ax a ∧ C.phase b = n • C.phase a ∧
      C.len b ≤ n * C.len a := by
  induction n with
  | zero =>
    obtain ⟨b,e,z,l,p⟩ := h.zero (C.ray a)
    exact ⟨b,e,by simp [z,l,p]⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul] at hn
    obtain ⟨b,e,z,p,l⟩ := ih ((le_add_of_nonneg_right (h.len_nonneg a)).trans hn)
    have g := add_le_add_left l (C.len a)
    obtain ⟨c,r,v,k,q⟩ := h.add e (g.trans hn)
    rw [Nat.cast_succ, add_one_mul, add_one_mul, succ_nsmul]
    exact ⟨c,r.trans e,by rw [v,z],by rw [q,p],k.trans g⟩

theorem times (h : C.Closed y) (a : C.Label) (n : ℤ)
    (hn : n.natAbs * C.len a ≤ tests y) :
    ∃ b, C.ray b = C.ray a ∧ C.ax b = n * C.ax a ∧ C.phase b = n • C.phase a ∧
      C.len b ≤ n.natAbs * C.len a := by
  obtain ⟨b,e,z,p,l⟩ := h.times_nat a _ hn
  rcases show n = n.natAbs ∨ n = -(n.natAbs : ℤ) by omega with r|r
  · exact ⟨b,e,by rw [r,Int.cast_natCast,z],by rw [r,natCast_zsmul,p],l⟩
  obtain ⟨c,w,u,v,q⟩ := h.neg b
  exact ⟨c,w.trans e,by rw [r,Int.cast_neg,Int.cast_natCast,neg_mul,u,z],
    by rw [r,neg_smul,natCast_zsmul,q,p],v.le.trans l⟩

end Cast.Closed

namespace Stage

variable {C : Cast} {S : Stage C}

namespace Book

variable {y : Slip} (B : S.Book y) {c : S.Clause} {t : S.Tx} {i : Leg} {n : ℤ}
include B

/-- Resolution after subtracting the aligned leg harmonic. -/
theorem peel (h : S.Along c t i n) :
    ∃ b, C.ray b = S.onRay t ∧ S.ax c = n * S.pitch t i + C.ax b ∧
      S.phase c = n • S.wave t i + C.phase b := by
  obtain ⟨ray,ax,ph⟩ := B.roster.new h.1
  let k : Charge := Pi.single i n
  have ek : S.key c = trim k := h.2.trans (trim_single ..).symm
  let m := -(k mark)
  have sm : m.natAbs ≤ long y := by
    have := h.bound (B.roster.small _)
    by_cases e : mark = i <;> simp [m,k,e,this]
  have s : (2 * long y : K) + long y * (2 * shoot y) ≤ tests y := by
    exact_mod_cast show 2 * long y + long y * (2 * shoot y) ≤ tests y by
      unfold long shoot tests
      eprice []
  have s' := mul_le_mul (show (m.natAbs : K) ≤ long y by exact_mod_cast sm)
    (B.len t) (B.closed.len_nonneg _) (by positivity)
  obtain ⟨b,e,z,p,l⟩ := B.closed.times _ _ (s'.trans ((le_add_of_nonneg_left (by positivity)).trans s))
  change C.ray (S.part c) = _ at ray
  obtain ⟨a,r,u,-,q⟩ := B.closed.add (ray.trans e.symm)
    ((add_le_add (B.roster.len c) (l.trans s')).trans s)
  rw [ek] at ax ph
  refine ⟨a,r.trans ray,?_,?_⟩
  · rw [u,z,← bill_single,B.bill_trim]
    rw [show (Pi.single i n : Charge) = k from rfl, show m = -(k mark) from rfl,
      Int.cast_neg, neg_mul, ax, bill]
    abel
  · rw [q,p,← song_single,B.song_trim]
    rw [show (Pi.single i n : Charge) = k from rfl, show m = -(k mark) from rfl,
      neg_smul, ph, song]
    abel

theorem pure_phase (h : S.Pure c t i n) :
    S.phase c = n • S.wave t i := by
  obtain ⟨b,-,z,p⟩ := B.peel h.1
  rw [h.2] at z
  rw [p, (B.label_zero ((add_eq_left.mp z.symm))).2, add_zero]

theorem off_phase (h : S.Along c t i n) (g : ¬ S.Pure c t i n) :
    ∃ b, C.ray b = S.onRay t ∧ C.ax b ≠ 0 ∧ S.phase c = n • S.wave t i + C.phase b :=
  let ⟨b,r,z,p⟩ := B.peel h
  ⟨b,r, fun e => g ⟨h,by rw [z,e,add_zero]⟩,p⟩

/-! ## Short leg lists and their labels -/

/-- Letter for a signed list of distinct legs, length controlled by
the mark contribution. -/
theorem list (t : S.Tx) (k) (h : Small k 1) :
    ∃ a : S.Letter, a.In (S.onRay t) (some t) ∧ a.key = trim k ∧
      a.ax = S.bill t k ∧ a.len ≤ (k mark).natAbs * C.len (S.pay t) ∧
      a.theme y = around S y (S.onRay t) t (trim k) (S.song t k) ∧
      (∀ c, a = .ink c → S.atTx c = some t → S.phase c = S.song t k) := by
  have s : 2 * shoot y ≤ long y := by unfold shoot long; eprice []
  have g : long y ≤ tests y := by unfold long tests; eprice []
  have l : ((k mark).natAbs : K) * C.len (S.pay t) ≤ long y :=
    calc _ ≤ 1 * (2 * (shoot y : K)) := mul_le_mul (by exact_mod_cast h mark)
            (B.len t) (B.closed.len_nonneg _) zero_le_one
         _ ≤ _ := by rw [one_mul]; exact_mod_cast s
  have b : Small (trim k) (long y) := by
    intro i
    exact (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (h i) (h mark)).trans
      (by unfold long; eprice []))
  obtain ⟨i,r,z,p,w⟩ := B.closed.times _ _ (l.trans (by exact_mod_cast g))
  obtain ⟨a,ha,f,e⟩ := B.issue t i r (w.trans l) b (trim_mark k)
  obtain ⟨u,v⟩ := B.here ha f
  refine ⟨a,ha,e,by rw [u,z,e,B.bill_trim t k,add_comm], by rwa [B.tail_len f],
    by rw [v,p,e,B.song_trim t k,add_comm], ?_⟩
  rintro c rfl hc
  change S.part c = i at f
  change S.key c = _ at e
  rw [(B.roster.new hc).2.2, e, f, p, B.song_trim t k, add_comm]
  rfl

theorem find (t : S.Tx) (k) (h : Small k 1) (ne : trim k ≠ 0) :
    ∃ c, S.atTx c = some t ∧ S.key c = trim k ∧ S.ax c = S.bill t k ∧
      S.phase c = S.song t k ∧ S.len c ≤ (k mark).natAbs * C.len (S.pay t) := by
  obtain ⟨a,ha,e,z,l,-,p⟩ := B.list t k h
  have u := B.hosted ha (fun n => ne (e.symm.trans n))
  cases a
  · contradiction
  · exact ⟨_,u,e,z,p _ rfl u,l⟩

theorem bill_inj (t : S.Tx) {k l} (h : Small k 1) (g : Small l 1)
    (e : S.bill t k = S.bill t l) : k = l := by
  obtain ⟨a,ha,u,v,-⟩ := B.list t k h
  obtain ⟨b,hb,w,z,-⟩ := B.list t l g
  have d := B.unique ha hb (by rw [v,e,z])
  subst b
  have tr := u.symm.trans w
  rw [B.bill_trim t k, B.bill_trim t l, tr] at e
  exact trim_inj (Int.cast_injective (mul_right_cancel₀ (B.pos t).ne' (add_left_cancel e))) tr

theorem first (t : S.Tx) (i : Leg) :
    ∃ c, S.Pure c t i 1 ∧
      S.len c ≤ if i = mark then C.len (S.pay t) else 0 := by
  let k : Charge := Pi.single i 1
  have ne : trim k ≠ 0 := by
    intro h
    obtain ⟨l,hl,_⟩ := rest i i
    exact absurd (congrFun (trim_inj (i := l) (by simp [k,hl])
      (h.trans trim_zero.symm)) i) (by simp [k])
  obtain ⟨c,r,e,z,-,l⟩ := B.find t k (by intro j; by_cases h : j=i <;> simp [k,h]) ne
  exact ⟨c,⟨⟨r,e.trans (trim_single ..)⟩,z.trans (bill_single ..)⟩,
    by
      by_cases h : mark = i
      · simpa [k,h] using l
      · simpa [k,h,Ne.symm h] using l⟩

end Book

/-! ## Incidence rule

Suppose the availability of the old and new packets satisfies
completion (for one transaction). We use only that rule to compute
the span of available generators.
-/

/-- Slots marked as available. -/
structure Allowed where
  old : Prop
  leg : Leg → Prop

/-- All-but-one implies all. -/
structure Complete (M : Allowed) : Prop where
  old : (∀ i, M.leg i) → M.old
  leg {i} : M.old → (∀ j, j ≠ i → M.leg j) → M.leg i

/-- Belongs to span (in our frequency-charge coordinates). -/
def Allowed.Allows (M : Allowed) (t : S.Tx) (a : S.Letter) : Prop :=
  ∃ k : Charge, trim k = a.key ∧ (a.ax ≠ S.bill t k → M.old) ∧
    ∀ i, k i ≠ 0 → M.leg i

namespace Allowed

variable {M : Allowed} {t : S.Tx}

theorem add {a b c : S.Letter} (ha : M.Allows t a) (hb : M.Allows t b)
    {y} (hc : Merge y a b c) : M.Allows t c := by
  obtain ⟨k,e,z,p⟩ := ha
  obtain ⟨k',e',z',p'⟩ := hb
  refine ⟨k+k', by rw [trim_add,e,e',hc.key], ?_, ?_⟩
  · intro n
    by_cases h : a.ax = S.bill t k
    · exact z' fun g => n (by rw [hc.ax,h,g,bill_add])
    exact z h
  · intro i hi
    by_cases h : k i = 0
    · exact p' i (by simpa [h] using hi)
    exact p i h

omit [Forecast] in
theorem old_iff {a : S.Letter} (e : a.key = 0) (g : Complete M) :
    M.Allows t a ↔ (a.ax ≠ 0 → M.old) := by
  constructor
  · rintro ⟨k,u,z,p⟩ n
    by_cases h : k = 0
    · exact z (by simpa [h])
    exact g.old fun i => p i fun v =>
      h (trim_inj (i := i) v (by rw [u,e,trim_zero]))
  · intro h
    exact ⟨0,by rw [trim_zero,e],fun v => h (by simpa using v),fun _ n => (n rfl).elim⟩

end Allowed

namespace Book

variable {y : Slip} (B : S.Book y) {t : S.Tx} {i : Leg} {n : ℤ} {M : Allowed}
include B

private theorem fixed {k l} (tr : trim k = trim l) (h : S.bill t k = S.bill t l) : k = l := by
  rw [B.bill_trim t k, B.bill_trim t l, tr] at h
  exact trim_inj (Int.cast_injective (mul_right_cancel₀ (B.pos t).ne' (add_left_cancel h))) tr

theorem leg_iff {c} (h : S.Pure c t i n) (g : Complete M) :
    M.Allows t (.ink c) ↔ M.leg i := by
  let k : Charge := Pi.single i n
  have e : trim k = S.key c := (trim_single ..).trans h.1.2.symm
  have z : S.ax c = S.bill t k := h.2.trans (S.bill_single ..).symm
  constructor
  · rintro ⟨l,u,v,p⟩
    have tr := u.trans e.symm
    by_cases d : l = k
    · exact p i (by simp [d,k,B.along_ne h.1])
    exact g.leg (v fun h => d (B.fixed tr (h.symm.trans z))) fun j hj =>
      p j fun w => d (trim_inj (i := j) (by simp [w,k,hj]) tr)
  · intro p
    refine ⟨k,e,fun n => (n z).elim,?_⟩
    intro j hj
    by_cases d : j=i
    · exact d.symm ▸ p
    exact (hj (by simp [k,d])).elim

theorem leg_some {a : S.Letter} (h : M.Allows t a) (e : a.tx = some t) :
    ∃ i, M.leg i := by
  obtain ⟨l,u,_,p⟩ := h
  have ne : l ≠ 0 := by
    intro v
    rw [(B.bare a).mpr (by rw [← u,v,trim_zero])] at e
    contradiction
  obtain ⟨i,n⟩ := Function.ne_iff.mp ne
  exact ⟨i,p i n⟩

omit [Forecast] B in
theorem leg_alone {c} (h : M.Allows t (.ink c))
    (e : S.atTx c = some t) (ho : ¬ M.old) (g : ∀ j, M.leg j → j = i) :
    ∃ n, S.Pure c t i n := by
  obtain ⟨l,u,v,p⟩ := h
  have eq : l = Pi.single i (l i) := by
    ext j
    by_cases d : j=i
    · simp [d]
    rw [Pi.single_eq_of_ne d]
    exact by_contra fun n => d (g j (p j n))
  have z : S.ax c = S.bill t l := by_contra fun n => ho (v n)
  rw [eq,bill_single] at z
  rw [eq,trim_single] at u
  exact ⟨_,⟨e,u.symm⟩,z⟩

end Book

def pool (S : Stage C) (y : Slip) (t : S.Tx) (ξ η : K) (p : KV 4) : Allowed where
  old := S.Old y (S.onRay t) ξ p
  leg i := S.Fresh y t i ξ η p

namespace Book

variable {y : Slip} (B : S.Book y) {t : S.Tx} {c : S.Clause}
include B

theorem from_pool {ξ η p} (e : S.atTx c = some t) :
    S.Live y c ξ η p ↔ (S.pool y t ξ η p).Allows t (.ink c) := by
  obtain ⟨r,z,_⟩ := B.roster.new e
  have mark0 := B.roster.zero c
  change S.ax c = _ + S.bill t (S.key c) at z
  constructor
  · intro h
    obtain ⟨k,u,v⟩ := h.span t e
    let l : Charge := fun i => S.key c i + k
    have tr : trim l = S.key c := by ext i; simp [trim,l,mark0]
    rw [r] at u
    refine ⟨l,tr,?_,v⟩
    intro n
    refine u (fun w => n ?_)
    rw [Letter.ax_ink,z,B.bill_trim t l,tr,w,show l mark = k by simp [l,mark0],add_comm]
  · rintro ⟨l,tr,u,v⟩
    constructor
    · simp [e]
    intro s d
    have a : t = s := Option.some.inj (e.symm.trans d)
    subst s
    change trim l = S.key c at tr
    refine ⟨l mark,?_,fun i n => v i (by simpa [← tr,trim] using n)⟩
    rw [r]
    intro n
    refine u ?_
    rw [Letter.ax_ink,z,B.bill_trim t l,tr]
    exact fun e => n (add_right_cancel (e.trans (add_comm ..)))

theorem some_fresh {ξ η p} (h : S.Live y c ξ η p) (e : S.atTx c = some t) :
    ∃ i, S.Fresh y t i ξ η p := B.leg_some ((B.from_pool e).mp h) e

theorem live_pure {i n ξ η p} (h : S.Pure c t i n)
    (g : Complete (S.pool y t ξ η p)) :
    S.Live y c ξ η p ↔ S.Fresh y t i ξ η p :=
  (B.from_pool h.1.1).trans (B.leg_iff h g)

end Book

def room (S : Stage C) (y : Slip) (t : S.Tx) (ξ η : K) (q : KV 4) :=
  S.pool y t ξ η ((C.pane (S.onRay t)).back q)

namespace Book

variable {y : Slip} (B : S.Book y)
include B
variable {ξ η : K} {q : KV 4}

private theorem here_old {a : S.Letter} {r T} (h : a.In r T)
    (w : q ∈ Glass.window (d y) (C.eye r)) (e : a.tx = none) :
    a.Here y ξ η q ↔ (a.ax ≠ 0 → S.Old y r ξ ((C.pane r).back q)) := by
  cases a with
  | zero => simp
  | ink c =>
    have hr := h.1
    subst r
    change S.atTx c = none at e
    constructor
    · intro f _
      exact f.live.old e
    · exact fun g => ⟨w, fun _ => g (B.roster.ne _), by simp [e]⟩

theorem here_room {a : S.Letter} {t}
    (h : a.In (S.onRay t) (some t))
    (w : q ∈ Glass.window (d y) (C.eye (S.onRay t)))
    (g : Complete (S.room y t ξ η q)) :
    a.Here y ξ η q ↔ (S.room y t ξ η q).Allows t a := by
  by_cases e : a.key = 0
  · rw [B.here_old h w ((B.bare a).mpr e), Allowed.old_iff e g]
    rfl
  have d := B.hosted h e
  cases a with
  | zero => contradiction
  | ink c =>
    unfold room
    rw [← B.from_pool d]
    rw [← h.1] at w ⊢
    exact ⟨(·.live), fun u => ⟨w,u⟩⟩

theorem merge_here {r T} {a b : S.Letter} (ha : a.In r T) (hb : b.In r T)
    (ray : ∀ t, T = some t → r = S.onRay t)
    (small : Small (a.key + b.key) (long y)) (h : a.len + b.len ≤ long y)
    (w : q ∈ Glass.window (d y) (C.eye r))
    (g : ∀ t, T = some t → Complete (S.room y t ξ η q))
    (u : a.Here y ξ η q) (v : b.Here y ξ η q) :
    ∃ c, c.In r T ∧ c.Here y ξ η q ∧ Merge y a b c := by
  obtain ⟨c,hc,m⟩ := B.merge ha hb ray small h
  refine ⟨c,hc,?_,m⟩
  cases T with
  | none =>
    have eq {a : S.Letter} (ha : a.In r none) := B.here_old (ξ := ξ) (η := η) ha w
      ((B.bare a).mpr (B.unhosted ha))
    refine (eq hc).mpr fun n => ?_
    by_cases e : a.ax = 0
    · exact (eq hb).mp v (by simpa [m.ax,e] using n)
    exact (eq ha).mp u e
  | some t =>
    specialize ray t rfl
    subst r
    specialize g t rfl
    exact (B.here_room hc w g).mpr (Allowed.add ((B.here_room ha w g).mp u)
      ((B.here_room hb w g).mp v) m)

/-! ## Flip -/

theorem ax_neg (a : S.Letter) : (-a).ax = -a.ax := by
  cases a
  · simp
  · exact B.roster.flip_ax _

theorem key_neg (a : S.Letter) : (-a).key = -a.key := by
  cases a
  · simp
  · exact B.roster.flip_key _

theorem len_neg (a : S.Letter) : (-a).len = a.len := by
  cases a
  · rfl
  · exact B.roster.flip_len _

theorem tx_neg (a : S.Letter) : (-a).tx = a.tx := by
  cases a
  · rfl
  · exact B.roster.flip_atTx _

theorem theme_neg (a : S.Letter) : (-a).theme y = -(a.theme y) := by
  cases a
  · simp
  case ink c =>
    funext _ _ _
    cases e : S.atTx c <;>
      simp [theme, secondary, B.roster.flip_atTx, B.roster.flip_ray, B.roster.flip_key,
        B.roster.flip_phase, e, add_comm]

theorem flip_flip (c : S.Clause) : S.flip (S.flip c) = c :=
  B.roster.unique (by simp [B.roster.flip_ray]) (by simp [B.roster.flip_ax])

theorem neg_neg (a : S.Letter) : - -a = a := by
  cases a
  · rfl
  · simp [B.flip_flip]

theorem live_flip {c} {p : KV 4} (h : S.Live y c ξ η p) : S.Live y (S.flip c) ξ η p := by
  cases e : S.atTx c with
  | none =>
    constructor
    · rw [B.roster.flip_ray]; exact fun _ => h.old e
    · simp [B.roster.flip_atTx,e]
  | some t =>
    obtain ⟨l,u,v,w⟩ := (B.from_pool e).mp h
    refine (B.from_pool ((B.roster.flip_atTx _).trans e)).mpr ?_
    have b : S.bill t (-l) = -S.bill t l := by simp [bill]
    refine ⟨-l,?_,?_,?_⟩
    · rw [trim_neg,u,Letter.key_ink,Letter.key_ink,B.roster.flip_key]
    · rw [Letter.ax_ink,B.roster.flip_ax,b]
      exact fun h => v (fun e => h (congrArg Neg.neg e))
    · exact fun i n => w i (by simpa using n)

theorem at_flip {c} (h : S.At y c ξ η q) : S.At y (S.flip c) ξ η q := by
  constructor <;> rw [B.roster.flip_ray]
  · exact h.window
  · exact B.live_flip h.live

theorem here_neg {a : S.Letter} (h : a.Here y ξ η q) :
    (-a).Here y ξ η q := by
  cases a
  · exact trivial
  · exact B.at_flip h

end Book

/-! ## At a site on a common sheet -/

structure Site (S : Stage C) (y : Slip) (ξ η : K) (q : KV 4) : Prop where
  region {r} : q ∈ Glass.window (d y) (C.eye r) →
    ∀ t, S.onRay t = r → Complete (S.room y t ξ η q)
  ray {c c'} : S.At y c ξ η q → S.At y c' ξ η q → S.ray c = S.ray c'
  tx {c c' t t'} : S.At y c ξ η q → S.At y c' ξ η q →
    S.atTx c = some t → S.atTx c' = some t' → t = t'

namespace Site

variable {y : Slip} {ξ η : K} {q : KV 4}
variable (h : S.Site y ξ η q) (B : S.Book y)
include h B

theorem host {c} (g : S.At y c ξ η q) :
    ∃ T, (∀ t, T = some t → S.ray c = S.onRay t) ∧
      ∀ a : S.Letter, a.Here y ξ η q → a.In (S.ray c) T := by
  by_cases e : ∃ c' t, S.At y c' ξ η q ∧ S.atTx c' = some t
  · obtain ⟨c',t,g',e⟩ := e
    refine ⟨some t,?_,?_⟩
    · rintro _ ⟨⟩
      exact (h.ray g g').trans (B.roster.new e).1
    · rintro (_|a) u
      · trivial
      exact ⟨h.ray u g,fun _ eq => congrArg some (h.tx g' u e eq)⟩
  refine ⟨none,by simp,?_⟩
  rintro (_|a) u
  · trivial
  exact ⟨h.ray u g,fun t eq => (e ⟨a,t,u,eq⟩).elim⟩

theorem unique {a b : S.Letter} (ha : a.Here y ξ η q) (hb : b.Here y ξ η q)
    (e : a.ax = b.ax) : a = b := by
  cases a
  · exact (B.zero.mp e.symm).symm
  obtain ⟨T,-,g⟩ := h.host B ha
  exact B.unique (g _ ha) (g _ hb) e

theorem merge {a b : S.Letter} (ha : a.Here y ξ η q) (hb : b.Here y ξ η q)
    (small : Small (a.key + b.key) (long y)) (len : a.len + b.len ≤ long y) :
    ∃ c : S.Letter, c.Here y ξ η q ∧ Merge y a b c := by
  cases a with
  | zero =>
    exact ⟨b,hb,by simp,by simp,by simp,by simp,b.tx,by simp⟩
  | ink a =>
    have a' : S.At y a ξ η q := ha
    obtain ⟨T,r,i⟩ := h.host B a'
    obtain ⟨c,-,g⟩ := B.merge_here (i _ ha) (i _ hb) r small len a'.window
      (fun t e => h.region a'.window t (r t e).symm) ha hb
    exact ⟨c,g⟩

end Site
end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
