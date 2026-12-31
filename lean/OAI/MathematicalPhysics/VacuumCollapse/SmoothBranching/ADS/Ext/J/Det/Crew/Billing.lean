module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMACubic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetAMABlocks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Substitution estimate for the nonlinear action and force

Main tool for the pole-compression arguments (ADS jfabric “Bond
interaction” and jbelt “Reserve sampling”; cf. F E4). Compare two
sets of profiles (both with marks) at one coefficient of the
action, or Euler density. The estimate is weighted so that a profile
discrepancy need only be small when the **complementary** subcluster
is potentially large. We prove it directly on the actual nonlinear
expressions by induction on the invoice.

We also account for supports, liftability, and background costs.
The estimate is loose enough to use for long probes without changing
the argument or enumerating interaction trees.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Crew

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped DPrice

open ZoomCalc

/-! ## Invoice criterion -/

/-- Bounds on the pair and a bound on the discrepancy. Neither
bound need dominate the other. -/
structure Both {A : Type} [Prices A] [Sub A] (q r : ℝ) (x y : A) : Prop where
  left : Price q x
  right : Price q y
  diff : Price r (x-y)

namespace Both

variable {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
  {x y z w : A} {q r q' r' : ℝ}

omit [PriceGroup A] in
theorem mono (h : Both q r x y) (u : q' ≤ q) (v : r' ≤ r) :
    Both q' r' x y :=
  ⟨h.left.mono u, h.right.mono u, h.diff.mono v⟩

theorem same (h : Price q x) : Both q r x x :=
  ⟨h, h, sub_self x ▸ Price.zero⟩

theorem zero : Both q r (0 : A) 0 := same .zero

theorem left_only (hq : Price q x) (hr : Price r x) : Both q r x 0 :=
  ⟨hq, .zero, by rwa [sub_zero]⟩

theorem loose (hx : Price q x) (hy : Price q y) (hr : r ≤ q) : Both q r x y :=
  ⟨hx, hy, (hx.sub hy).mono hr⟩

theorem neg (h : Both q r x y) : Both q r (-x) (-y) :=
  ⟨h.left.neg, h.right.neg, by rw [neg_sub_neg]; exact h.diff.sub_symm⟩

theorem add (h : Both q r x y) (h' : Both q r z w) : Both q r (x+z) (y+w) :=
  ⟨h.left.add h'.left, h.right.add h'.right, by
    rw [add_sub_add_comm]; exact h.diff.add h'.diff⟩

omit [PriceGroup A] in
theorem fst {x y : A × A} (h : Both q r x y) : Both q r x.1 y.1 :=
  ⟨h.left.1, h.right.1, h.diff.1⟩

omit [PriceGroup A] in
theorem snd {x y : A × A} (h : Both q r x y) : Both q r x.2 y.2 :=
  ⟨h.left.2, h.right.2, h.diff.2⟩

end Both

variable {ι : Type}

/-- Forget mark. -/
def plain (n : Code ι) : Code ι
  | none => 0
  | some i => n (some i)

theorem plain_add (n m : Code ι) : plain (n+m) = plain n + plain m := by
  apply funext; rintro (_|i) <;> rfl

theorem plain_zero : plain 0 = (0 : Code ι) := by
  apply funext; rintro (_|i) <;> rfl

theorem plain_mark : plain mark = (0 : Code ι) := by
  apply funext
  rintro (_|i)
  · rfl
  exact MI.basis_ne (by simp)

theorem plain_eq {I : Code ι} (h : I ≤ war) : plain I = I := by
  apply funext
  rintro (_|i)
  · exact (Code.none_eq_zero h).symm
  rfl

theorem plain_marked {I : Code ι} (h : I ≤ war) : plain (I+mark) = I := by
  rw [plain_add, plain_mark, add_zero, plain_eq h]

variable {I n : Code ι}

theorem plain_le (h : n ≤ I+mark) : plain n ≤ I := by
  classical
  rintro (_|i)
  · exact Nat.zero_le _
  simpa [plain, mark, MI.basis_apply] using h (some i)

theorem two_parts (hi : I ≤ war) (h : n ≤ I+mark) :
    ∃ J, J ≤ I ∧ (n = J ∨ n = J + mark) := by
  refine ⟨plain n, plain_le h, ?_⟩
  have b : n none ≤ 1 := by
    simpa [Code.none_eq_zero hi, mark] using h none
  by_cases z : n none = 0
  · left; exact funext (by rintro (_|i) <;> [exact z; rfl])
  · classical
    right
    apply funext
    rintro (_|i)
    · have : n none = 1 := by omega
      simp [this, plain, mark]
    · simp [plain, mark, MI.basis_apply]

/-- Subadditive profile weight. -/
structure Rate (q : Code ι → ℝ) : Prop where
  zero : q 0 = 0
  split {J K} : J+K ≤ war → q (J+K) ≤ q J + q K

theorem Rate.other {q : Code ι → ℝ} (r : Rate q) (hi : I ≤ war)
    {J K} (h : J+K ≤ I) :
    q (I-J) ≤ q (I-(J+K)) + q K := by
  have e : I-(J+K)+K = I-J := by
    apply add_right_cancel (b := J)
    rw [add_assoc, add_comm K, tsub_add_cancel_of_le h, tsub_add_cancel_of_le (le_self_add.trans h)]
  exact e ▸ r.split (e.symm ▸ tsub_le_self.trans hi)

variable [Zoom] {p C : ℝ}

theorem Both.mul {x y z w : KC} {q r q' r' a b : ℝ}
    (h : Both q r x y) (k : Both q' r' z w)
    (hq : a ≤ q+q') (hl : b ≤ r+q') (hr : b ≤ q+r') :
    Both a b (x*z) (y*w) := by
  refine ⟨(h.left.mul k.left).mono hq, (h.right.mul k.right).mono hq, ?_⟩
  rw [show x*z-y*w = (x-y)*z + y*(z-w) by ring]
  exact ((h.diff.mul k.left).mono hl).add ((h.right.mul k.diff).mono hr)

open Invoice (Recipe File Port)

theorem estimate {q : Code ι → ℝ} (r : Rate q) (hi : I ≤ war) (hc : 0 ≤ C)
    {u v : File (Option ι) KC}
    (hv : ∀ n, n ≤ I+mark → ∀ a,
      Both (q (plain n)-C) (p-q (I-plain n)-C) (u a n) (v a n))
    {d k : ℕ} {x : File (Option ι) KC → KC}
    (e : Recipe n d k x) (hn : n ≤ I+mark) :
    Both (q (plain n)-k*C) (p-q (I-plain n)-k*C) (x u) (x v) := by
  induction e with
  | atom n a => simpa only [Nat.cast_one, one_mul] using hv n hn a
  | zero => exact .zero
  | one =>
    apply Both.same
    simp [plain_zero, r.zero]
    exact .one
  | half =>
    apply Both.same
    simp only [plain_zero, r.zero, Nat.cast_zero, zero_mul, sub_zero]
    simp [EE.half]
    dprice []
  | add _ _ l s => exact (l hn).add (s hn)
  | neg _ l => exact (l hn).neg
  | mono _ h l =>
    have h' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) hc
    exact (l hn).mono (by gcongr) (by gcongr)
  | @mul n _ _ m _ _ _ _ _ _ l s =>
    have h := plain_le hn
    rw [plain_add] at h
    rw [plain_add, Nat.cast_add, add_mul]
    apply (l (le_self_add.trans hn)).mul (s (le_add_self.trans hn))
    · linarith only [r.split (h.trans hi)]
    · linarith only [r.other hi h]
    · rw [add_comm (plain n)] at h ⊢
      linarith only [r.other hi h]

/-! ## Storage

We only compare one coefficient, but assume good support and
regularity on the entire profile series. All nonempty-leaf profiles
(both marked and unmarked) are compact.
-/

section

variable [Request] [Design] [Forecast] {s : Stage}

/-- Shorthand for the menu costs. -/
abbrev fee (s : Stage) (q : ℚ) : ℝ := s.ny (s.v q)

/-- Compact and regular at the common widths. -/
structure SmallBox (s : Stage) (z : MF) : Prop where
  reg : Reg z
  off (X : K4) : X 2 ∉ rink s → z X = 0
  hol (X : K4) : Hol z (disc (8*s.pitchR) X)

namespace SmallBox

variable {z w : MF}

theorem zero : SmallBox s 0 :=
  ⟨.zero, fun _ _ => rfl, fun _ => Hol.const _⟩

theorem sub (u : SmallBox s z) (v : SmallBox s w) : SmallBox s (z-w) where
  reg := u.reg.sub v.reg
  off X h := by simp [u.off X h, v.off X h]
  hol X := (u.hol X).sub (v.hol X)

theorem hard [ProfileTheory] (hs : s.Valid)
    {l} (hl : s.Audible l) (hz : s.hard l z) :
    SmallBox s z where
  reg := hz.reg
  off X hx := by
    by_contra h
    exact hx ((hs.fieldStage.support hl hz X h).mono (by eprice [s.weight_pos]))
  hol := (hs.fieldStage.uniform hl hz).hol

theorem jet_off (h : SmallBox s z) (X : K4) (hx : X 2 ∉ rink s) :
    jet4 z X = 0 := by
  refine (jet4_congr (g := 0) ?_).trans (congrFun jet4_zero X)
  filter_upwards [disc_mem_nhdsZ (-s.bandR)] with Y hY
  apply h.off
  intro hy
  apply hx
  rw [← sub_sub_cancel (Y 2) (X 2)]
  change High (-s.bandR) (Y-X) at hY
  exact Price.sub hy (hY.price.apply 2)

theorem jet_price [ArcTheory] (h : SmallBox s z) (X : K4) (hp : Price p z) :
    Price (p - fee s 230.41) (jet4 z X) :=
  (price_jet4 (by eprice [s.weight_pos]) (h.hol X) fun Y _ => hp.apply Y).mono
    (by eprice [s.weight_pos])

end SmallBox

def Tidy (s : Stage) (Z : Slip) : Prop :=
  SmallBox s Z.1 ∧ SmallBox s Z.2

theorem Tidy.zero : Tidy s 0 := ⟨.zero, .zero⟩

/-- Pair of slots at one unmarked index. -/
def pack {A : Type} (u : Series (Option ι) A) (I : Code ι) : A × A :=
  (u I, u (I+mark))

/-- Series with compact profiles, over a given background and mark. -/
structure Stowed (s : Stage) (G : Rest) (H : MF) (u : Duel ι) : Prop where
  head : u 0 = G.gc
  test : u mark = H
  stored (n : Code ι) : n ≠ 0 → n ≠ mark → SmallBox s (u n)

omit [Request] [Design] [Forecast] [Zoom] in
theorem unmarked (hi : I ≤ war) : I ≠ mark :=
  by rintro rfl; simpa [mark] using Code.none_eq_zero hi

variable {G : Rest} {H : MF} {u v : Duel ι}

theorem Stowed.tidy (h : Stowed s G H u) (hi : I ≤ war) (hz : I ≠ 0) :
    Tidy s (pack u I) :=
  ⟨h.stored I hz (unmarked hi),
    h.stored (I+mark) (by simp [hz]) (by simp [hz])⟩

theorem Stowed.reg [ProfileTheory] (h : Stowed s G H u) (g : G.Valid)
    (hh : Reg H) (n : Code ι) :
    Reg (u n) := by
  by_cases hz : n = 0
  · rw [hz, h.head]; exact g.fieldLive.reg_gc
  by_cases hm : n = mark
  · rwa [hm, h.test]
  exact (h.stored n hz hm).reg

variable [Finite ι] {d k : ℕ} {x : File (Option ι) KC → KC}

omit [Request] [Design] [Forecast] in
/-- If no positive-leaf jet contributes, a coefficient with leaf
content must vanish. -/
theorem source_free (G : Rest) (u : Duel ι) (X : K4)
    (hs : ∀ m, m ≠ 0 → m ≠ mark → jet4 (u m) X = 0)
    (r : Recipe n d k x)
    (hi : I ≤ war) (hz : I ≠ 0) (hn : I ≤ n) :
    x (G.post G.rate u X) = 0 := by
  obtain ⟨i, j⟩ := Code.exists_leg_le hi hz
  refine r.vanish _ _ ?_ (MI.basis_le_iff.mp (j.trans hn))
  intro m _ h a
  have hz : m ≠ 0 := by rintro rfl; simp at h
  classical
  have hm : m ≠ mark := by rintro rfl; simp [mark, MI.basis_apply] at h
  rw [G.post_pos _ _ hz, hs m hz hm]
  cases a <;> rfl

theorem Stowed.off (h : Stowed s G H u) (X : K4) (hx : X 2 ∉ rink s)
    (r : Recipe n d k x)
    (hi : I ≤ war) (hz : I ≠ 0) (hn : I ≤ n) :
    x (G.post G.rate u X) = 0 :=
  source_free G u X (fun m h₁ h₂ => (h.stored m h₁ h₂).jet_off X hx) r hi hz hn

theorem Stowed.off_bill (h : Stowed s G H u) (hi : I ≤ war) (hz : I ≠ 0)
    (hn : I ≤ n) (X : K4) (hx : X 2 ∉ rink s) :
    G.bill u n X = 0 :=
  h.off X hx (Invoice.lagr n) hi hz hn

section

variable [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem Stowed.recipe_reg (h : Stowed s G H u) (g : G.Valid) (hh : Reg H)
    (r : Recipe n d k x) :
    Reg (fun X => x (G.post G.rate u X)) := by
  induction r with
  | atom n a =>
    by_cases hz : n = 0
    · subst n
      simp only [G.post_head h.head]
      exact g.fieldLive.reg_base a
    simp only [G.post_pos _ _ hz]
    cases a
    · exact (h.reg g hh n).jet4.apply _
    all_goals exact Reg.const _
  | zero => exact Reg.const _
  | one => exact Reg.const _
  | half => exact Reg.const _
  | mono _ _ l => exact l
  | add _ _ l k => exact l.add k
  | neg _ l => exact l.neg
  | mul _ _ l k => exact l.mul k

theorem Stowed.hit_reg (h : Stowed s G H u) (g : G.Valid) (hh : Reg H)
    (n : Code ι) : Reg (G.hit u n) :=
  Reg.matrix fun i j => h.recipe_reg g hh (Invoice.density n i j)

theorem Stowed.bill_reg (h : Stowed s G H u) (g : G.Valid) (hh : Reg H)
    (n : Code ι) : Reg (G.bill u n) :=
  h.recipe_reg g hh (Invoice.lagr n)

end

/-- Price conditions on the background and mark. -/
structure Sheet (s : Stage) (G : Rest) (H : MF) : Prop where
  valid : G.Valid
  base (X : K4) : X 2 ∈ rink s → Price (-fee s 230.41) (G.base X)
  reg : Reg H
  jet (X : K4) : X 2 ∈ rink s → Price (-fee s 230.41) (jet4 H X)

/-- Criterion at one slot. -/
def Clause (q : Code ι → ℝ) (p : ℝ) (u v : Duel ι) (I J : Code ι) : Prop :=
  Both (q J) (p - q (I-J)) (pack u J) (pack v J)

variable [ArcTheory] {q : Code ι → ℝ}

structure Comparison (s : Stage) (G : Rest) (H : MF)
    (q : Code ι → ℝ) (p : ℝ) (u v : Duel ι) (I : Code ι) : Prop where
  left : Stowed s G H u
  right : Stowed s G H v
  le : I ≤ war
  ne : I ≠ 0
  rate : Rate q
  clause {J} : J ≠ 0 → J ≤ I → Clause q p u v I J

namespace Comparison

variable (c : Comparison s G H q p u v I) (t : Sheet s G H)
include c

omit [Finite ι] [ArcTheory] in
theorem slot (hn : n ≤ I+mark) (hz : n ≠ 0) (hm : n ≠ mark) :
    Both (q (plain n)) (p-q (I-plain n)) (u n) (v n) := by
  obtain ⟨J, h, rfl|rfl⟩ := two_parts c.le hn
  · rw [plain_eq (h.trans c.le)]
    exact Both.fst (c.clause hz h)
  · rw [plain_marked (h.trans c.le)]
    exact Both.snd (c.clause (by rintro rfl; simp at hm) h)

include t

theorem atom (X : K4) (hx : X 2 ∈ rink s) (n : Code ι) (hn : n ≤ I+mark) (a : Port) :
    Both (q (plain n) - fee s 230.41) (p-q (I-plain n) - fee s 230.41)
      (G.post G.rate u X a n) (G.post G.rate v X a n) := by
  by_cases hz : n = 0
  · subst n
    rw [G.post_head c.left.head, G.post_head c.right.head, plain_zero, c.rate.zero, zero_sub]
    exact .same ((t.base X hx).apply a)
  rw [G.post_pos _ _ hz, G.post_pos _ _ hz]
  cases a
  case metric a =>
    simp only [Invoice.base]
    by_cases hm : n = mark
    · rw [hm, c.left.test, c.right.test, plain_mark, c.rate.zero, zero_sub]
      exact .same ((t.jet X hx).apply a)
    have l := c.left.stored n hz hm
    have r := c.right.stored n hz hm
    have b := c.slot hn hz hm
    have d := (l.sub r).jet_price X b.diff
    rw [jet4_sub (l.reg.holAt X) (r.reg.holAt X)] at d
    exact ⟨(l.jet_price X b.left).apply a, (r.jet_price X b.right).apply a, d.apply a⟩
  all_goals exact Both.zero

end Comparison

def Length (s : Stage) (ι : Type) : Prop := (Nat.card ι : ℝ) ≤ s.v 230.1

omit [ArcTheory] in
theorem length_fin (s : Stage) {n : ℕ} (h : n ≤ 10) : Length s (Fin n) := by
  rw [Length, Nat.card_fin]
  exact le_trans (show (n : ℝ) ≤ 10 by exact_mod_cast h) (by eprice [])

omit [ArcTheory] in
theorem Length.cost (l : Length s ι) (hn : n ≤ bout) (hk : k ≤ 29+5*n.size) :
    k * fee s 230.41 ≤ fee s 230.42 := by
  have hn' := MI.size_mono hn
  rw [bout, MI.size_add, Code.size_war, mark, MI.size_basis] at hn'
  have he : (k : ℝ) ≤ 29+5*((Nat.card ι : ℝ)+1) := by
    exact_mod_cast (by omega : k ≤ 29+5*(Nat.card ι+1))
  unfold Length at l
  have he' : (k : ℝ) ≤ 29+5*(s.v 230.1+1) := by linarith only [he, l]
  exact le_trans (mul_le_mul_of_nonneg_right he' (by eprice [s.weight_pos])) (by eprice [s.weight_pos])

abbrev Dot := KC × KC

/-- Marked integrated action. -/
def action (G : Rest) (u : Duel ι) (I : Code ι) : Dot :=
  (pave (G.bill u I), pave (G.bill u (I+mark)))

namespace Comparison

variable (c : Comparison s G H q p u v I) (t : Sheet s G H) (l : Length s ι)
include c t l

theorem diff (hn : n = I ∨ n = I+mark) (hk : k ≤ 29+5*n.size)
    (r : Recipe n d k x) (X : K4) :
    Price (p-fee s 230.42) (x (G.post G.rate u X) - x (G.post G.rate v X)) := by
  have h1 : I ≤ n := by rcases hn with rfl|rfl; exact le_rfl; exact le_self_add
  have h2 : n ≤ I+mark := by rcases hn with rfl|rfl; exact le_self_add; exact le_rfl
  by_cases hx : X 2 ∈ rink s
  · have pn : plain n = I := by
      rcases hn with rfl|rfl
      · exact plain_eq c.le
      · exact plain_marked c.le
    have e := estimate c.rate c.le (by eprice [s.weight_pos]) (c.atom t X hx) r h2
    rw [pn, tsub_self, c.rate.zero, sub_zero] at e
    exact e.diff.mono (sub_le_sub_left (l.cost (h2.trans (add_le_add_left c.le _)) hk) _)
  · rw [c.left.off X hx r c.le c.ne h1, c.right.off X hx r c.le c.ne h1, sub_self]
    exact .zero

theorem hit :
    Price (p-fee s 230.42) (pack (G.hit u) I - pack (G.hit v) I) :=
  ⟨fun X i j => c.diff t l (.inl rfl) le_rfl (Invoice.density I i j) X,
    fun X i j => c.diff t l (.inr rfl) le_rfl (Invoice.density (I+mark) i j) X⟩

theorem action_diff [ProfileTheory] [TransferTheory] [FilterTheory]
    [GenericTheory] [IntegrationTheory] :
    Price (p-fee s 230.43) (action G u I - action G v I) := by
  have comp (n) (hn : n = I ∨ n = I + mark) (h : I ≤ n) :
      Price (p-fee s 230.43) (pave (G.bill u n) - pave (G.bill v n)) := by
    rw [← pave_sub]
    have rg := (c.left.bill_reg t.valid t.reg n).sub (c.right.bill_reg t.valid t.reg n)
    exact (price_pave (r := -s.bandR) rg.lifts
      (fun X => c.diff t l hn (by omega) (Invoice.lagr n) X)
      (fun X ne => by
        by_contra hx
        exact ne (sub_eq_zero.mpr ((c.left.off_bill c.le c.ne h X hx).trans
          (c.right.off_bill c.le c.ne h X hx).symm)))).mono (by eprice [s.weight_pos])
  exact ⟨comp I (.inl rfl) le_rfl, comp _ (.inr rfl) le_self_add⟩

end Comparison

end

/-! ## Lower forcing and the marked operator -/

variable {G : Rest} {H : MF} {u v : Duel ι}

open Classical in
def erase (u : Duel ι) (I : Code ι) : Duel ι :=
  ⟨fun n => if n = I ∨ n = I+mark then 0 else u n⟩

theorem erase_top (u : Duel ι) (I) : erase u I I = 0 := ite_eq_left (.inl rfl)
theorem erase_mark (u : Duel ι) (I) : erase u I (I+mark) = 0 := ite_eq_left (.inr rfl)

theorem erase_low (u : Duel ι) (hn : ¬ I ≤ n) : erase u I n = u n :=
  ite_eq_right (by rintro (rfl|rfl); exact hn le_rfl; exact hn le_self_add)

theorem pack_erase (u : Duel ι) (I) : pack (erase u I) I = 0 :=
  Prod.ext (erase_top ..) (erase_mark ..)

theorem pack_erase_low (u : Duel ι) (hi : I ≤ war) {J} (h : J < I) :
    pack (erase u I) J = pack u J :=
  Prod.ext (erase_low u h.not_ge)
    (erase_low u fun e => h.not_ge (by rw [← plain_eq hi]; exact plain_le e))

theorem erase_self (h : pack u I = 0) : erase u I = u := by
  ext n : 1
  unfold erase
  dsimp only
  split
  · rename_i hn
    rcases hn with rfl|rfl
    · exact (congrArg Prod.fst h).symm
    · exact (congrArg Prod.snd h).symm
  · rfl

section

variable [Request] [Design] [Forecast] {s : Stage}

theorem Stowed.erase_stowed (k : Stowed s G H u) (hi : I ≤ war) (hz : I ≠ 0) :
    Stowed s G H (erase u I) := by
  have e := pack_erase_low u hi (pos_of_ne_zero hz)
  have em := congrArg Prod.snd e
  simp only [pack, zero_add] at em
  refine ⟨(congrArg Prod.fst e).trans k.head, em.trans k.test, fun n h1 h2 => ?_⟩
  unfold erase
  dsimp only
  split
  · exact .zero
  · exact k.stored n h1 h2

end

/-- Lower-profile contribution to the Euler equations. -/
def force [Finite ι] (G : Rest) (u : Duel ι) (I : Code ι) : Slip :=
  pack (G.hit (erase u I)) I

/-- Operator on one profile (marked pair). -/
def op (G : Rest) (H : MF) (z : Slip) : Slip :=
  (G.L z.1, G.L z.2 + G.D2 H z.1)

section

variable [Finite ι]

theorem force_empty (G : Rest) (h : pack u I = 0) :
    force G u I = pack (G.hit u) I := by
  rw [force, erase_self h]

theorem pack_hit_congr (G : Rest) (hi : I ≤ war)
    (h : ∀ J, J ≤ I → pack u J = pack v J) :
    pack (G.hit u) I = pack (G.hit v) I := by
  have m n (hn : n ≤ I+mark) : u n = v n := by
    obtain ⟨J, j, rfl|rfl⟩ := two_parts hi hn
    · exact congrArg Prod.fst (h _ j)
    · exact congrArg Prod.snd (h _ j)
  exact Prod.ext (G.hit_congr fun n hn => m n (hn.trans le_self_add)) (G.hit_congr m)

theorem force_congr (G : Rest) (hi : I ≤ war)
    (h : ∀ J, J < I → pack u J = pack v J) :
    force G u I = force G v I := by
  apply pack_hit_congr G hi
  intro J j
  rcases lt_or_eq_of_le j with lt|rfl
  · rw [pack_erase_low _ hi lt, pack_erase_low _ hi lt]
    exact h J lt
  · rw [pack_erase, pack_erase]

variable [Request] [Design] [Forecast] {s : Stage}

namespace Stowed

theorem balance [Cal.ZoomTheory] (k : Stowed s G H u) (g : G.Valid)
    (hi : I ≤ war) (hz : I ≠ 0) :
    pack (G.hit u) I = op G H (pack u I) + force G u I := by
  have m n (hn : ¬ I ≤ n) := (erase_low u hn).symm
  have r1 : Reg (u I) := (k.tidy hi hz).1.reg
  have r2 : Reg (erase u I I) := by rw [erase_top]; exact .zero
  have r3 : Reg (erase u I (I+mark)) := by rw [erase_mark]; exact .zero
  rw [← sub_eq_iff_eq_add]
  apply Prod.ext
  · have e := g.hit_sub k.head hz (fun n h => m n h.not_ge) r1 r2
    rw [erase_top, sub_zero] at e
    exact e
  · have e := g.hit_sub_mark k.head hz (Code.none_eq_zero hi) (fun n _ => m n)
      r1 r2 (k.tidy hi hz).2.reg r3
    rw [erase_top, erase_mark, sub_zero, sub_zero, k.test] at e
    exact e

end Stowed

/-- Main force estimate. -/
theorem Sheet.force_diff [ArcTheory] (t : Sheet s G H) (l : Length s ι)
    {q} (r : Rate q) (left : Stowed s G H u) (right : Stowed s G H v)
    (hi : I ≤ war) (hz : I ≠ 0)
    (h : ∀ J, J ≠ 0 → J < I → Clause q p u v I J) :
    Price (p-fee s 230.42) (force G u I - force G v I) := by
  refine Comparison.hit (q := q)
    ⟨left.erase_stowed hi hz, right.erase_stowed hi hz, hi, hz, r, ?_⟩ t l
  intro J j e
  unfold Clause
  rcases lt_or_eq_of_le e with lt|rfl
  · rw [pack_erase_low u hi lt, pack_erase_low v hi lt]
    exact h J j lt
  · rw [pack_erase, pack_erase]
    exact .zero

end

/-! ## Leaf-only profiles and the empty comparison -/

variable {Z : ι → Slip}

theorem pack_flush (G : Rest) (H : MF) (Z : ι → Slip) (i : ι) :
    pack (flush G.gc H Z) (leg i) = Z i := by
  rw [pack, flush_leg, flush_marked]

theorem pack_flush_zero (G : Rest) (H : MF) (Z : ι → Slip)
    (hi : I ≤ war) (hz : I ≠ 0) (hl : ∀ i, I ≠ leg i) :
    pack (flush G.gc H Z) I = 0 := by
  refine Prod.ext (flush_other _ _ _ hz (unmarked hi) hl ?_)
    (flush_other _ _ _ (by simp [hz]) (by simp [hz]) ?_
      (fun i e => hl i (add_right_cancel e)))
  · rintro i rfl
    simpa [mark] using Code.none_eq_zero hi
  · intro i e
    have h := Code.none_eq_zero (Code.leg_le_war i)
    rw [← e] at h
    simp [mark] at h

section

variable (G : Rest) (H : MF)

theorem stowed_flush [Request] [Design] [Forecast] {s : Stage}
    (h : ∀ i, Tidy s (Z i)) : Stowed s G H (flush G.gc H Z) where
  head := flush_zero ..
  test := flush_mark ..
  stored n hz hm := by
    by_cases z : flush G.gc H Z n = 0
    · rw [z]; exact .zero
    rcases ((flush_support _ _ _ z).resolve_left hz).resolve_left hm with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [flush_leg]; exact (h i).1
    · rw [flush_marked]; exact (h i).2

def blank : Duel ι := flush G.gc H (fun _ => 0)

theorem blank_zero (hz : n ≠ 0) (hm : n ≠ mark) : blank G H n = 0 := by
  simp [blank, flush, hz, hm]

theorem pack_blank (hi : I ≤ war) (hz : I ≠ 0) : pack (blank G H) I = 0 :=
  Prod.ext (blank_zero G H hz (unmarked hi))
    (blank_zero G H (by simp [hz]) (by simp [hz]))

variable [Finite ι] (hi : I ≤ war) (hz : I ≠ 0)
include hi hz

theorem blank_recipe {d k} {x : File (Option ι) KC → KC}
    (r : Recipe n d k x) (hn : I ≤ n) (X : K4) :
    x (G.post G.rate (blank G H) X) = 0 := by
  refine source_free _ _ _ (fun m h1 h2 => ?_) r hi hz hn
  rw [blank_zero _ _ h1 h2, jet4_zero, Pi.zero_apply]

theorem blank_hit :
    pack (G.hit (blank G H)) I = 0 := by
  have k n (hn : I ≤ n) : G.hit (blank G H) n = 0 := by
    ext X i j : 2
    exact blank_recipe G H hi hz (Invoice.density n i j) hn X
  exact Prod.ext (k I le_rfl) (k _ le_self_add)

theorem blank_force : force G (blank G H) I = 0 :=
  (force_empty G (pack_blank G H hi hz)).trans (blank_hit G H hi hz)

theorem blank_action : action G (blank G H) I = 0 := by
  have k n (hn : I ≤ n) : pave (G.bill (blank G H) n) = 0 := by
    have b : G.bill (blank G H) n = fun _ => 0 :=
      funext (blank_recipe G H hi hz (Invoice.lagr n) hn)
    rw [b, pave_zero]
  exact Prod.ext (k I le_rfl) (k _ le_self_add)

end

section

variable [Request] [Design] [Forecast] {s : Stage}

theorem stowed_blank (s : Stage) (G : Rest) (H : MF) : Stowed s G H (blank (ι := ι) G H) :=
  stowed_flush G H (fun _ => .zero)

omit [Request] [Design] [Forecast] in
theorem clause_blank {J} {q} (hj : J ≤ war) (hz : J ≠ 0)
    (hp : Price (q J) (pack u J)) (he : p ≤ q J + q (I-J)) :
    Clause q p u (blank G H) I J := by
  rw [Clause, pack_blank G H hj hz]
  exact .left_only hp (hp.mono (sub_le_iff_le_add.mpr he))

theorem comparison_blank {q} (r : Rate q)
    (left : Stowed s G H u) (hi : I ≤ war) (hz : I ≠ 0)
    (h : ∀ J, J ≠ 0 → J ≤ I → Price (q J) (pack u J)) :
    Comparison s G H q (q I) u (blank G H) I where
  left := left
  right := stowed_blank ..
  le := hi
  ne := hz
  rate := r
  clause {J} j hj := by
    refine clause_blank (hj.trans hi) j (h J j hj) ?_
    simpa only [add_tsub_cancel_of_le hj] using
      r.split (show J+(I-J) ≤ war by rwa [add_tsub_cancel_of_le hj])

theorem Sheet.force_bound [Finite ι] [ArcTheory] (t : Sheet s G H) (l : Length s ι)
    {q} (r : Rate q) (left : Stowed s G H u) (hi : I ≤ war) (hz : I ≠ 0)
    (h : ∀ J, J ≠ 0 → J < I → Price (q J) (pack u J))
    (b : ∀ J, J ≠ 0 → J < I → p ≤ q J + q (I-J)) :
    Price (p-fee s 230.42) (force G u I) := by
  have e := t.force_diff l r left (stowed_blank ..) hi hz
    (fun J j hj => clause_blank (hj.le.trans hi) j (h J j hj) (b J j hj))
  rwa [blank_force G H hi hz, sub_zero] at e

section

variable [Finite ι]

omit [Request] [Design] [Forecast] [Zoom] in
theorem rate_flat (p : ℝ) : Rate (fun J : Code ι => J.size * p) where
  zero := by simp
  split _ := by rw [MI.size_add, Nat.cast_add, add_mul]

theorem comparison_flush (G : Rest) (H : MF)
    (hi : I ≤ war) (hz : I ≠ 0) (ht : ∀ i, Tidy s (Z i)) (hp : ∀ i, Price p (Z i)) :
    Comparison s G H (fun J => J.size * p) (I.size * p)
      (flush G.gc H Z) (blank G H) I := by
  apply comparison_blank (rate_flat p) (stowed_flush G H ht) hi hz
  intro J j hj
  by_cases e : ∃ i, J = leg i
  · obtain ⟨i, rfl⟩ := e
    rw [pack_flush, leg, MI.size_basis, Nat.cast_one, one_mul]
    exact hp i
  push Not at e
  rw [pack_flush_zero G H Z (hj.trans hi) j e]
  exact .zero

theorem Sheet.flush_action [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    [GenericTheory] [IntegrationTheory] (t : Sheet s G H) (l : Length s ι)
    (hi : I ≤ war) (hz : I ≠ 0) (ht : ∀ i, Tidy s (Z i)) (hp : ∀ i, Price p (Z i)) :
    Price (I.size * p - fee s 230.43) (action G (flush G.gc H Z) I) := by
  have e := (comparison_flush G H hi hz ht hp).action_diff t l
  rwa [blank_action G H hi hz, sub_zero] at e

end

def needle (G : Rest) (H u : MF) : Duel (Fin 1) :=
  flush G.gc H (fun _ => (u, 0))

omit [Request] [Design] [Forecast] in
theorem needle_hit [ProfileTheory] (g : G.Valid) (H u : MF) :
    G.hit (needle G H u) (leg 0+mark) = G.D2 H u := by
  unfold needle
  rw [add_comm, g.hit_pair (flush_zero ..) (by simp), add_comm mark,
    flush_marked, flush_leg, flush_mark, g.fieldLive.L_zero, zero_add]

theorem Sheet.price_D2 [ProfileTheory] [ArcTheory] (t : Sheet s G H)
    {z : MF} (h : SmallBox s z) (hp : Price p z) :
    Price (p-fee s 230.42) (G.D2 H z) := by
  rw [← needle_hit t.valid]
  have hi := Code.leg_le_war (0 : Fin 1)
  have hz : leg (0 : Fin 1) ≠ 0 := MI.basis_ne_zero _
  have e := (comparison_flush (Z := fun _ => (z, 0)) G H hi hz (fun _ => ⟨h, .zero⟩)
    (fun _ => ⟨hp, .zero⟩)).hit t (length_fin s (by decide))
  rw [blank_hit G H hi hz, sub_zero, leg, MI.size_basis, Nat.cast_one, one_mul] at e
  apply Price.snd (x := pack (G.hit (needle G H z)) (leg 0))
  unfold needle
  exact e

end

/-! ## Liftability of the marked action

For the fixed-mark result we don't need a global uniformity bound
on that field. Phrase the argument in terms of its jet instead. -/

open Set
variable {A R : Type} [Reps A R] {S : Set A}

theorem lifts_pave [IntegrationTheory] [GenericTheory] {f : A → K4 → KC}
    (h : LiftsOn (Function.uncurry f) (S ×ˢ univ))
    (supp : ∀ a ∈ S, ∀ X, f a X ≠ 0 → Price p (X 2)) :
    LiftsOn (fun a => pave (f a)) S := by
  let g (a : A) (t x : K) := f a (section4 x (2*K.pi*t))
  refine LiftsOn.integralZ_finite (μ := unitZ) (f := fun a t => ∫ᶻ x, g a t x) ?_
  refine LiftsOn.integralZ (μ := volumeZ) (f := Function.uncurry g) ?_ ?_
  · exact h.comp (.pair (.fst (.fst .id))
      (liftsOn_section (.snd .id) (.mul (.const (2*K.pi)) (.snd (.fst .id)))))
      (fun _ e => ⟨e.1.1, trivial⟩)
  · obtain ⟨q, hq⟩ := exists_lt p
    refine ⟨_, (boxZ (-(mon q)) (mon q)).compact_set, subset_univ _, fun _ e _ _ hz => ?_⟩
    rw [boxZ_set_k, uIcc_of_le (neg_le_self (mon_pos q).le)]
    exact abs_le.mp ((supp _ e.1 _ hz).high hq).abs_lt_mon.le

abbrev JField (S : Set A) (f : A → MF) : Prop :=
  LiftsOn (Function.uncurry f) (S ×ˢ univ)

abbrev JJet (S : Set A) (f : A → MF) : Prop :=
  LiftsOn (fun z : A × K4 => jet4 (f z.1) z.2) (S ×ˢ univ)

variable {f g : A → MF}

theorem jjet_zero : JJet S (fun _ => 0) := by
  unfold JJet
  simp only [jet4_zero]
  exact .const _

theorem jjet_const [TransferTheory] [FilterTheory] [ArcTheory] (h : Reg H) :
    JJet S (fun _ => H) :=
  (LiftsOn.id.snd.post h.jet4.lifts)

theorem jjet [TransferTheory] [FilterTheory]
    (hf : JField S f) {r} (hu : ∀ a ∈ S, UniformZ r (f a)) :
    JJet S f := by
  have h {n} (v : Fin n → K4) (i j) :
      LiftsOn (fun z : A × K4 => iterZ n (fun X => f z.1 X i j) z.2 v) (S ×ˢ univ) :=
    LiftsOn.iterZ_family (r := r) (f := fun z X => f z.1 X i j)
      ((hf.entry i j).comp (.pair (.fst (.fst .id)) (.snd .id))
        (fun _ e => ⟨e.1.1, trivial⟩))
      (fun z e => ((hu z.1 e.1).entry i j).hol _) (.snd .id) (.const _)
  apply LiftsOn.pi
  intro a
  cases a with
  | v i j => exact hf.entry i j
  | d k i j => exact h ![Pi.single k 1] i j
  | dd k l i j => exact h ![Pi.single k 1, Pi.single l 1] i j

theorem lifts_couple [GenericTheory] [IntegrationTheory]
    (hf : JField S f) (hg : JField S g)
    (supp : ∀ a ∈ S, ∀ X, g a X ≠ 0 → Price p (X 2)) :
    LiftsOn (fun a => couple (f a) (g a)) S := by
  refine lifts_pave (f := fun a X => EE.pair (f a X) (g a X)) (p := p) ?_ ?_
  · exact .sum (s := Finset.univ) fun i _ => .sum (s := Finset.univ) fun j _ =>
      (hf.entry i j).mul (hg.entry i j)
  · exact fun a h X e => supp a h X fun z => e (by simp [z, EE.pair])

/-- Lifts the positive-degree jets of the flush. -/
structure Joint (S : Set A) (f : A → MF) (Z : A → ι → Slip) : Prop where
  test : JJet S f
  left (i) : JJet S (fun a => (Z a i).1)
  right (i) : JJet S (fun a => (Z a i).2)

namespace Joint

variable {P : A → ι → Slip}

theorem slot (h : Joint S f P) (G : Rest) (hn : n ≠ 0) :
    JJet S (fun a => flush G.gc (f a) (P a) n) := by
  by_cases hm : n = mark
  · simp only [hm, flush_mark]; exact h.test
  by_cases hz : ∃ i, n = leg i
  · obtain ⟨i, rfl⟩ := hz
    simp only [flush_leg]
    exact h.left i
  by_cases hw : ∃ i, n = leg i + mark
  · obtain ⟨i, rfl⟩ := hw
    simp only [flush_marked]
    exact h.right i
  push Not at hz hw
  simp only [flush_other _ _ _ hn hm hz hw]
  exact jjet_zero

variable [Finite ι] [ProfileTheory]

theorem recipe (h : Joint S f P) (v : G.Valid)
    {d k} {x : File (Option ι) KC → KC} (r : Recipe n d k x) :
    LiftsOn (fun z : A × K4 =>
      x (G.post G.rate (flush G.gc (f z.1) (P z.1)) z.2)) (S ×ˢ univ) := by
  induction r with
  | atom n a =>
    by_cases hz : n = 0
    · subst n
      simp only [G.post_head (flush_zero ..)]
      exact LiftsOn.id.snd.post (v.fieldLive.reg_base a).lifts
    simp only [G.post_pos _ _ hz]
    cases a
    · exact (h.slot G hz).apply _
    all_goals exact .const _
  | zero => exact .const _
  | one => exact .const _
  | half => exact .const _
  | add _ _ l r => exact l.add r
  | neg _ l => exact l.neg
  | mono _ _ l => exact l
  | mul _ _ l r => exact l.mul r

theorem hit (h : Joint S f P) (v : G.Valid) (n : Code ι) :
    JField S (fun a => G.hit (flush G.gc (f a) (P a)) n) :=
  LiftsOn.matrix fun i j => h.recipe v (Invoice.density n i j)

variable [GenericTheory] [IntegrationTheory]
  [Request] [Design] [Forecast] {s : Stage}

theorem lifts_action (h : Joint S f P) (v : G.Valid)
    (hp : ∀ a ∈ S, ∀ i, Tidy s (P a i)) (hi : I ≤ war) (hz : I ≠ 0) :
    LiftsOn (fun a => action G (flush G.gc (f a) (P a)) I) S := by
  have k n (hn : I ≤ n) : LiftsOn (fun a => pave (G.bill (flush G.gc (f a) (P a)) n)) S := by
    refine lifts_pave (p := -s.bandR) (h.recipe v (Invoice.lagr n)) ?_
    intro a e X ne
    by_contra hx
    exact ne ((stowed_flush G (f a) (hp a e)).off_bill hi hz hn X hx)
  exact (k I le_rfl).pair (k _ le_self_add)

end Joint

theorem jD2 [ProfileTheory] (v : G.Valid) (hf : JJet S f) (hg : JJet S g) :
    JField S (fun a => G.D2 (f a) (g a)) := by
  have h : Joint S f (fun a (_ : Fin 1) => (g a, 0)) :=
    ⟨hf, fun _ => hg, fun _ => jjet_zero⟩
  simp only [← needle_hit v]
  unfold needle
  exact h.hit v _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Crew
