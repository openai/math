module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Flame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Theater
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Ground
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Grading tickets at the final splitting

The common stage for work on the station; and how to charge degrees
and occupancy for the slate calculation of ADS `demit`. This implements
the count/admissible-sector arithmetic, with the following conventions:

* A tag per unmarked leg and (for the mark) a tag per ladder step.
* Static tag and one tag for the incoming insert.
* Use the same tag for both polarities.
* Keep a length budget growing on the ladder to pay for inserting
  controls for old-label defects.
* Besides parity, use a stricter rule if there is no insert tag and
  not even a full cover of the legs: the leg counts alone must explain
  the entire label. In particular for proper leaf subsets we can only
  have signed leg sums; while old-label defects require the insert or
  full cover.
* Reserve enough price not just for the linear solve but also for
  normalizing the seal (defect).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false

set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc Pict T.Glide
open scoped Matrix

open scoped Classical
open Fan.Stage (Letter Merge)

variable [Request] [Design] [Forecast] [Zoom]

/-- Station set-up, after geometric preparation. -/
structure SetUp where
  b : House
  w : K → Wind b.active
  C : Cast
  S : Stage C
  choir : Choir

namespace SetUp
open scoped XPay

variable (p : SetUp)

abbrev t : Theater := ⟨p.b.c, p.C, p.b.h.lam, p.S, p.choir⟩
abbrev scene : Frame := p.b.frame .fan
abbrev s := p.b.active
abbrev input := incoming p.w

structure OK : Prop where
  lawful : p.b.Lawful
  coat : Coat p.b p.w p.C
  ready : p.t.Ready

/-- Step size in price (should be earned by the seal response compared
with the ladder target price). -/
abbrev raise := 0.01 * tilt p.t.y

abbrev goal (k : ℕ) : ℝ := p.t.f*p.t.m.v 233.25 + k*p.raise

abbrev plain : ℝ := p.t.f*p.t.m.v 233.10

abbrev premium (k : ℕ) : ℝ := p.goal k - ((arity : ℝ)-1)*p.plain

def award (k : ℕ) (i : Leg) : ℝ := if i = mark then p.premium k else p.plain

/-- Price haircut on launch tags. -/
abbrev cut : ℝ := p.t.f*p.t.m.v 210

abbrev steps : ℕ := p.t.m.v 241.16

abbrev size : ℕ := p.t.m.v 241.26

/-- Length allowance for launches at step k. -/
def length (k : ℕ) : ℕ := p.size ^ (k+1)

abbrev Step := Fin p.steps

abbrev Other := {i : Leg // i ≠ mark}

/-- User tags on the slate. -/
inductive Stub
  | static
  | incoming
  | other (i : Other)
  | top (k : Step p)
  deriving Fintype

abbrev Var := p.s.Tag p.Stub
abbrev Deg := MI p.Var

def flag : p.Var := .inl .static
def mailed : p.Var := .inl .incoming
def leg (i : Other) : p.Var := .inl (.other i)
def top (k : p.Step) : p.Var := .inl (.top k)

def leaf (k : p.Step) (i : Leg) : p.Var :=
  if h : i = mark then p.top k else p.leg ⟨i,h⟩

/-- Square-free tag. -/
def page (k : p.Step) (U : Finset Leg) : p.Deg :=
  MI.mark (U.image (p.leaf k))

abbrev lowCost : ℝ := p.t.f*p.t.m.v 223

abbrev oldCost : ℝ := p.t.f*p.t.m.v 233.32

def price : p.Var → ℝ
  | .inl .static => p.lowCost
  | .inl .incoming => p.oldCost
  | .inl (.other _) => p.plain - p.cut
  | .inl (.top k) => p.premium k - p.cut
  | .inr _ => p.oldCost

def cost : p.Deg → ℝ := MI.weight p.price

def pages : p.Var → ℕ
  | .inl .incoming => 1
  | .inl (.top k) => p.length k
  | _ => 0

/-- Charge for axial label lengths. -/
def span : p.Deg → ℕ := MI.weight p.pages

def count (d : p.Deg) (i : Leg) : ℕ :=
  if h : i = mark then ∑ k : p.Step, d (p.top k)
  else d (p.leg ⟨i,h⟩)

def Thin (d : p.Deg) : Prop :=
  d p.mailed = 0 ∧ ∃ i, p.count d i = 0

def Before (k : ℕ) (d : p.Deg) : Prop :=
  ∀ i : p.Step, k ≤ i → d (p.top i) = 0

/-! ## Badges -/

abbrev Badge := Set p.S.Letter

/-- Rule for multiplying badges at a site. -/
def Rule (A B D : p.Badge) : Prop :=
  ∀ ⦃ξ η q⦄, p.t.Band q →
    ∀ ⦃a b : p.S.Letter⦄, a ∈ A → b ∈ B → a.Here p.t.y ξ η q → b.Here p.t.y ξ η q →
    ∃ c ∈ D, c.Here p.t.y ξ η q ∧ Merge p.t.y a b c

/-- Short badge. -/
def short (n : ℕ) : p.Badge :=
  {a | a.len ≤ n ∧ Small a.key n}

/-- Grade restriction (cf. the admissible sectors). Have a vector n of
signed leg counts, which must account for the **whole** axial index
when no incoming insert occurred and a leg was omitted. -/
def badge (d : p.Deg) : p.Badge :=
  {a | a.len ≤ p.span d ∧
    ∃ n : Charge,
      (∀ i, (n i).natAbs ≤ p.count d i) ∧
      (∀ i, n i % 2 = (p.count d i : ℤ) % 2) ∧
      a.key = trim n ∧
      (p.Thin d →
        (a.tx = none → a.ax = 0) ∧
        (∀ t, a.tx = some t → a.ax = p.S.bill t n))}

/-! ## Pages -/

@[simp] theorem top_inj {k l} : p.top k = p.top l ↔ k=l := by simp [top]

@[simp] theorem leg_inj {i j} : p.leg i = p.leg j ↔ i=j := by simp [leg]

@[simp] theorem leaf_mark (k) : p.leaf k mark = p.top k := by simp [leaf]

@[simp] theorem leaf_other (k) (i : Other) : p.leaf k i.val = p.leg i := dite_eq_right i.property

@[simp] theorem leaf_top {k j l} : p.leaf k j = p.top l ↔ j = mark ∧ k=l := by
  unfold leaf
  split <;> simp_all [leg, top]

@[simp] theorem leaf_leg {k j} {i : Other} : p.leaf k j = p.leg i ↔ j = i.val := by
  rw [leaf]
  split
  · simp [*, i.property.symm, leg, top]
  · simp [Subtype.ext_iff]

theorem leaf_inj (k) : Function.Injective (p.leaf k) := by
  intro i j
  conv => lhs; rhs; unfold leaf
  split <;> simp [*]

@[simp] theorem not_flag (k i) : p.leaf k i ≠ p.flag := by
  unfold leaf
  split <;> simp [flag, top, leg]

@[simp] theorem not_mailed (k i) : p.leaf k i ≠ p.mailed := by
  unfold leaf
  split <;> simp [mailed, top, leg]

@[simp] theorem left (k i j) : p.leaf k i ≠ .inr j := by
  unfold leaf
  split <;> simp [top, leg]

@[simp] theorem page_empty (k) : p.page k ∅ = 0 := by simp [page]

@[simp] theorem page_singleton (k i) :
    p.page k {i} = MI.basis (p.leaf k i) := by simp [page]

@[simp] theorem size_page (k U) : (p.page k U).size = U.card := by
  rw [page, MI.size_mark, Finset.card_image_of_injective _ (p.leaf_inj k)]

@[simp] theorem page_leaf (k U i) : p.page k U (p.leaf k i) = if i ∈ U then 1 else 0 := by
  simp [page, MI.mark_apply, (p.leaf_inj k).eq_iff]

@[simp] theorem page_mailed (k U) : p.page k U p.mailed = 0 := by simp [page, MI.mark_apply]

@[simp] theorem page_flag (k U) : p.page k U p.flag = 0 := by simp [page, MI.mark_apply]

@[simp] theorem page_leg (k U) (i : Other) :
    p.page k U (p.leg i) = if i.val ∈ U then 1 else 0 := by
  rw [← p.leaf_other k i, page_leaf]

@[simp] theorem page_top (k U j) :
    p.page k U (p.top j) = if k=j ∧ mark ∈ U then 1 else 0 := by
  simp [page, MI.mark_apply,and_comm]

@[simp] theorem count_mark (d) :
    p.count d mark = ∑ k : p.Step, d (p.top k) := by simp [count]

@[simp] theorem count_other (d) (i : Other) : p.count d i = d (p.leg i) := dite_eq_right i.property

omit [Forecast] [Zoom] in
theorem legs (i : Leg) : i = mark ∨ ∃ j : Other, i = j.val :=
  or_iff_not_imp_left.mpr fun h => ⟨⟨i,h⟩,rfl⟩

@[simp] theorem count_page (k U i) :
    p.count (p.page k U) i = if i ∈ U then 1 else 0 := by
  rcases legs i with rfl|⟨j,rfl⟩
  · simp only [count_mark, page_top, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp

@[simp] theorem count_zero (i) : p.count 0 i = 0 := by
  rcases legs i with rfl|⟨j,rfl⟩ <;> simp

@[simp] theorem count_add (d e i) :
    p.count (d+e) i = p.count d i + p.count e i := by
  rcases legs i with rfl|⟨j,rfl⟩ <;> simp [Finset.sum_add_distrib]

@[simp] theorem count_flip (d i) : p.count (p.s.flip d) i = p.count d i := by
  rfl

theorem count_le (d i) : p.count d i ≤ d.size := by
  rcases legs i with rfl|⟨j,rfl⟩
  · rw [count_mark, ← Finset.sum_image (f := d)
      (show Function.Injective p.top from fun _ _ => (top_inj _).mp).injOn]
    exact Finset.sum_le_sum_of_subset (by intro x _; simp)
  rw [count_other]
  exact MI.le_size ..

theorem before_page (k n U) (h : (k.val : ℕ) < n) : p.Before n (p.page k U) := by
  intro j le
  simp [Fin.ne_of_val_ne (h.trans_le le).ne]

theorem weight_page {R : Type*} [AddCommMonoid R] (w : p.Var → R) (k U) :
    MI.weight w (p.page k U) = ∑ i ∈ U, w (p.leaf k i) := by
  rw [page, MI.weight_mark, Finset.sum_image (p.leaf_inj k).injOn]

@[simp] theorem stamps_page (A k U) : p.s.count A (p.page k U) = 0 := by
  rw [Studio.count, weight_page]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold leaf
  split <;> rfl

@[simp] theorem cost_zero : p.cost 0 = 0 := MI.weight_zero _

@[simp] theorem cost_basis (i) : p.cost (MI.basis i) = p.price i := MI.weight_basis ..

@[simp] theorem cost_add (d e) : p.cost (d+e) = p.cost d + p.cost e := MI.weight_add ..

@[simp] theorem span_zero : p.span 0 = 0 := MI.weight_zero _

@[simp] theorem span_basis (i) : p.span (MI.basis i) = p.pages i := MI.weight_basis ..

@[simp] theorem span_add (d e) : p.span (d+e) = p.span d + p.span e := MI.weight_add ..

@[simp] theorem pages_leaf (k i) :
    p.pages (p.leaf k i) = if i = mark then p.length k else 0 := by
  unfold leaf; split_ifs <;> rfl

@[simp] theorem price_leaf (k i) :
    p.price (p.leaf k i) = p.award k i - p.cut := by
  unfold leaf award
  split_ifs <;> rfl

@[simp] theorem sum_award (k) : ∑ i, p.award k i = p.goal k := by
  have e (i) : p.award k i = p.plain + if i=mark then p.premium k - p.plain else 0 := by
    unfold award
    split <;> abel
  simp [e, Finset.sum_add_distrib, Leg, premium]
  ring

theorem cost_full (k) : p.cost (p.page k Finset.univ) = p.goal k - arity*p.cut := by
  simp [cost, weight_page, Finset.sum_sub_distrib, Leg]

theorem thin (k) {U} (h : U ≠ Finset.univ) : p.Thin (p.page k U) := by
  refine ⟨page_mailed .., ?_⟩
  by_contra! g
  exact h (Finset.eq_univ_of_forall fun i => by simpa using g i)

/-! ## Badge algebra -/

theorem rule_left (A) : p.Rule {0} A A := by
  intro ξ η q _ a b h g _ v
  rcases Set.mem_singleton_iff.mp h with rfl
  exact ⟨b,g,v, by simp,by simp,by simp,by simp,b.tx,by simp⟩

theorem rule_right (A) : p.Rule A {0} A := by
  intro ξ η q _ a b h g v _
  rcases Set.mem_singleton_iff.mp g with rfl
  exact ⟨a,h,v, by simp,by simp,by simp,by simp,a.tx,by simp⟩

@[simp] theorem zero_short (n) : 0 ∈ p.short n := ⟨by simp, by simp⟩

theorem short_mono {n m} (h : n ≤ m) : p.short n ⊆ p.short m :=
  fun _ b => ⟨b.1.trans (by exact_mod_cast h),b.2.mono h⟩

variable {p} in
theorem Thin.split {d e} (h : p.Thin (d+e)) : p.Thin d ∧ p.Thin e := by
  obtain ⟨z,i,f⟩ := h
  rw [Pi.add_apply] at z
  rw [count_add] at f
  obtain ⟨x,y⟩ := Nat.add_eq_zero_iff.mp z
  obtain ⟨u,v⟩ := Nat.add_eq_zero_iff.mp f
  exact ⟨⟨x,i,u⟩,y,i,v⟩

private def billed (T : Option p.S.Tx) (n : Charge) : K :=
  match T with
  | none => 0
  | some t => p.S.bill t n

@[simp] private theorem billed_zero (T) : p.billed T 0 = 0 := by
  cases T <;> simp [billed]

private theorem billed_add (T n m) :
    p.billed T (n+m) = p.billed T n + p.billed T m := by
  cases T <;> simp [billed]

variable {p}

namespace OK

abbrev book (h : p.OK) : p.S.Book p.t.y := h.ready.book

variable (h : p.OK)
include h

theorem rule_short {m n} (le : m+n ≤ long p.t.y) :
    p.Rule (p.short m) (p.short n) (p.short (m+n)) := by
  intro ξ η q b a c r s u v
  have z := r.2.add s.2
  have k := add_le_add r.1 s.1
  rw [← Nat.cast_add] at k
  obtain ⟨d,w,f⟩ := (h.ready.separation.site b ξ η).merge h.book u v
    (z.mono le) (k.trans (by exact_mod_cast le))
  exact ⟨d, ⟨f.len.trans k, f.key.symm ▸ z⟩, w, f⟩

theorem neg_short {a : p.S.Letter} {n} (r : a ∈ p.short n) :
    -a ∈ p.short n :=
  ⟨by rw [h.book.len_neg]; exact r.1,
   by rw [h.book.key_neg]; exact r.2.neg⟩

private theorem billed_iff
    {d n} {a : p.S.Letter} {T}
    (g : p.Thin d)
    (l : ∀ i, (n i).natAbs ≤ p.count d i)
    (k : a.key = trim n)
    (e : ∀ t, a.tx = some t → T = some t) :
    ((a.tx = none → a.ax = 0) ∧ (∀ t, a.tx = some t → a.ax = p.S.bill t n)) ↔
      a.ax = p.billed T n := by
  cases v : a.tx with
  | none =>
    obtain ⟨-,i,f⟩ := g
    have z : n = 0 :=
      trim_inj (i := i) (by simpa [f] using l i)
        (by rw [← k,(h.book.bare a).mp v,trim_zero])
    simp [z]
  | some t => simp [e _ v, billed]

theorem badge_add {d e a b c}
    (u : a ∈ p.badge d) (v : b ∈ p.badge e) (w : Merge p.t.y a b c) :
    c ∈ p.badge (d+e) := by
  obtain ⟨ua,n,la,pa,ka,ma⟩ := u
  obtain ⟨ub,m,lb,pb,kb,mb⟩ := v
  have l (i) : ((n+m) i).natAbs ≤ p.count (d+e) i := by
    rw [count_add]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (la i) (lb i))
  have k : c.key = trim (n+m) := by rw [w.key, ka,kb,trim_add]
  refine ⟨?_,n+m,l,?_,k,?_⟩
  · rw [span_add,Nat.cast_add]
    exact w.len.trans (add_le_add ua ub)
  · intro i
    rw [Pi.add_apply,count_add,Int.add_emod,pa,pb,Nat.cast_add,← Int.add_emod]
  · intro thin
    obtain ⟨T,x,y,z⟩ := w.common
    obtain ⟨g,f⟩ := thin.split
    rw [h.billed_iff thin l k z, w.ax, billed_add,
      (h.billed_iff g la ka x).mp (ma g), (h.billed_iff f lb kb y).mp (mb f)]

theorem badge_neg {d a} (u : a ∈ p.badge d) : -a ∈ p.badge d := by
  obtain ⟨ua,n,la,pa,ka,ma⟩ := u
  refine ⟨by rwa [h.book.len_neg], -n, by simpa using la,
    ?_, by rw [trim_neg, h.book.key_neg, ka], fun g => ?_⟩
  · intro i
    rw [Pi.neg_apply, ← pa]
    omega
  obtain ⟨x,y⟩ := ma g
  rw [h.book.tx_neg, h.book.ax_neg]
  refine ⟨fun e => by rw [x e, neg_zero],fun t e => ?_⟩
  rw [y t e]
  simp [Stage.bill]

theorem badge_page {U : Finset Leg} {k a}
    (pos : U.Nonempty) (ne : U ≠ Finset.univ)
    (u : a ∈ p.badge (p.page k U)) :
    ∃ t n, a.tx = some t ∧
      (∀ i, |n i| = if i ∈ U then 1 else 0) ∧
      a.key = trim n ∧ a.ax = p.S.bill t n := by
  obtain ⟨-,n,l,f,e,m⟩ := u
  simp only [count_page] at l f
  have r (i) : |n i| = if i ∈ U then 1 else 0 := by
    specialize l i; specialize f i
    rw [← Int.natCast_natAbs]
    split_ifs at * <;> omega
  cases z : a.tx with
  | some t => exact ⟨t,n,rfl,r,e,(m (p.thin k ne)).2 t z⟩
  | none =>
    obtain ⟨i,hi⟩ := pos
    obtain ⟨j,hj⟩ : ∃ j, j ∉ U := by
      by_contra! g
      exact ne (Finset.eq_univ_of_forall g)
    have un : n = 0 :=
      trim_inj (i := j) (by simpa [hj] using r j)
        (by rw [← e, (h.book.bare a).mp z, trim_zero])
    have := r i
    simp [un,hi] at this

theorem badge_label {d a}
    (z : a.tx = none) (u : a ∈ p.badge d) (g : p.Thin d) : a = 0 := by
  obtain ⟨-,n,-,-,-,f⟩ := u
  exact h.book.zero.mp ((f g).1 z)

theorem badge_launch {c t i} {k : p.Step}
    (g : p.S.Pure c t i 1)
    (len : i = mark → p.C.len (p.S.pay t) ≤ p.length k) :
    .ink c ∈ p.badge (MI.basis (p.leaf k i)) := by
  let n : Charge := Pi.single i 1
  have charge : p.S.key c = trim n := g.1.2.trans (trim_single ..).symm
  have ax : p.S.ax c = p.S.bill t n := g.2.trans (Stage.bill_single ..).symm
  refine ⟨?_, n, ?_,?_,charge, ?_⟩
  · have ne : trim n ≠ 0 := by
      rw [← charge]
      intro z
      have := (h.book.roster.bare _).mpr z
      rw [g.1.1] at this
      contradiction
    obtain ⟨d,e,-,f,-,x⟩ := h.book.find t n (by
      intro j; simp [n,Pi.single_apply]; split <;> simp) ne
    have eq := h.book.roster.unique ((h.book.roster.new g.1.1).1.trans
      (h.book.roster.new e).1.symm) (ax.trans f.symm)
    rw [eq, Letter.len_ink, span_basis,pages_leaf]
    refine x.trans ?_
    by_cases a : i = mark
    · simpa [n,a] using len a
    · simp [n,a,Ne.symm a]
  · intro j
    rw [← page_singleton, count_page]
    simp [n, Pi.single_apply]
    split <;> simp
  · intro j
    rw [← page_singleton, count_page]
    simp [n, Pi.single_apply]
  · simp [g.1.1, ax]

end OK

theorem badge_zero {d} (z : ∀ i, p.count d i = 0) : 0 ∈ p.badge d := by
  refine ⟨by simp,0,by simp,by simp [z],by simp,by simp⟩

variable (p)

theorem zero_badge : 0 ∈ p.badge 0 := badge_zero (by simp)

theorem flag_badge : 0 ∈ p.badge (MI.basis p.flag) :=
  badge_zero fun i => by
    rcases legs i with rfl|⟨j,rfl⟩ <;>
      simp [MI.basis_apply, top, leg, flag]

theorem stamp_badge (i) : 0 ∈ p.badge (MI.basis (.inr i)) :=
  badge_zero fun i => by
    rcases legs i with rfl|⟨j,rfl⟩ <;>
      simp [MI.basis_apply, top, leg]

variable {p}

theorem OK.mailed_badge (h : p.OK) {a : p.S.Letter}
    (z : a.tx = none) (len : a.len ≤ 1) :
    a ∈ p.badge (MI.basis p.mailed) := by
  have e (i) : p.count (MI.basis p.mailed) i = 0 := by
    rcases legs i with rfl|⟨j,rfl⟩ <;>
      simp [MI.basis_apply, top, leg, mailed]
  refine ⟨by simpa [mailed,pages] using len,0,by simp,by simp [e],
    by rw [trim_zero,(h.book.bare a).mp z],fun g => ?_⟩
  have := g.1
  simp at this

/-! ## Length budget -/

variable (p)

theorem size_pos : 0 < p.size := by eprice []

theorem length_toll : p.length p.steps ≤ toll p.t.chance := by
  unfold length
  eprice []

namespace OK

variable {p} (h : p.OK)
include h

theorem pages : p.t.m.Next p.b.z.page := h.lawful.pages

theorem fee : p.b.z.x = p.t.f := h.lawful.fee

theorem cap : p.s.cap = p.b.z.page.v 241.25 := (h.lawful.mint .fan).cap

theorem degrees : arity ≤ p.s.cap := by rw [h.cap,arity]; eprice []

theorem limit : p.s.cap ≤ p.size := by
  rw [h.cap]
  exact (h.pages.small _).trans (by eprice [])

theorem cap_page (k U) : (p.page k U).size ≤ p.s.cap :=
  calc _ = U.card := p.size_page ..
       _ ≤ _ := Finset.card_le_univ _
       _ ≤ _ := by rw [Fintype.card_fin]; exact h.degrees

omit h in
private theorem single {k : ℕ} {i : p.Var} {d}
    (b : p.Before k d) (z : d i ≠ 0) : p.pages i ≤ p.size ^ k := by
  have g : 1 ≤ p.size ^ k := Nat.one_le_pow _ _ p.size_pos
  cases i with
  | inr => simp [SetUp.pages]
  | inl i =>
    cases i
    case top l =>
      exact Nat.pow_le_pow_right p.size_pos
        (Nat.succ_le_iff.mpr (lt_of_not_ge fun e => z (b l e)))
    all_goals simp [SetUp.pages,g]

/-- Even just before a new step, with all cheaper degrees inserted,
the returned seals can be charged for by that step's length. -/
theorem span_bound {k d} (b : p.Before k d) (le : d.size ≤ p.s.cap) :
    p.span d ≤ p.length k := calc
  _ ≤ MI.weight (fun _ => p.size ^ k) d :=
    Finset.sum_le_sum (fun i _ => by
      by_cases z : d i = 0
      · simp [z]
      · exact Nat.mul_le_mul_left _ (single b z))
  _ = d.size * p.size ^ k := MI.weight_const ..
  _ ≤ _ := by rw [length,pow_succ']; exact Nat.mul_le_mul_right _ (le.trans h.limit)

omit h in
theorem shoot_bound {k} (le : k ≤ p.steps) : p.length k ≤ shoot p.t.y :=
  calc
    _ ≤ p.length p.steps := Nat.pow_le_pow_right p.size_pos (Nat.succ_le_succ le)
    _ ≤ _ := p.length_toll
    _ ≤ _ := by eprice []

omit h in
theorem before_all (p : SetUp) (d) : p.Before p.steps d :=
  fun i le => (i.isLt.not_ge le).elim

theorem ticket {d : p.Deg} (le : d.size ≤ p.s.cap) :
    p.badge d ⊆ p.short (toll p.t.chance) := by
  rintro a ⟨l,n,g,-,e,-⟩
  have s := le.trans h.limit
  refine ⟨l.trans (by exact_mod_cast (h.span_bound (before_all p d) le).trans p.length_toll), ?_⟩
  have b (i) := (g i).trans ((p.count_le _ _).trans s)
  rw [e]
  exact fun i => (Int.natAbs_sub_le ..).trans
    ((Nat.add_le_add (b i) (b mark)).trans (by eprice []))

theorem badge_rule {d e : p.Deg} (le : (d+e).size ≤ p.s.cap) :
    p.Rule (p.badge d) (p.badge e) (p.badge (d+e)) := by
  intro ξ η q w a b u v f g
  rw [MI.size_add] at le
  obtain ⟨c,-,i,j⟩ := h.rule_short (by eprice []) w
    (h.ticket ((Nat.le_add_right ..).trans le) u)
    (h.ticket ((Nat.le_add_left ..).trans le) v) f g
  exact ⟨c,h.badge_add u v j,i,j⟩

theorem span_flip (d) : p.span (p.s.flip d) = p.span d := by
  have g : p.s.Specs := (h.lawful.mint .fan).toSpecs
  induction d using MI.induction with
  | zero => rfl
  | step d i ih =>
    rw [Studio.flip_add,g.flip_basis,span_add,span_add,ih,span_basis,span_basis]
    cases i <;> rfl

theorem cost_flip (d) : p.cost (p.s.flip d) = p.cost d := by
  have g : p.s.Specs := (h.lawful.mint .fan).toSpecs
  induction d using MI.induction with
  | zero => rfl
  | step d i ih =>
    rw [Studio.flip_add,g.flip_basis,cost_add,cost_add,ih,cost_basis,cost_basis]
    cases i <;> rfl

theorem badge_flip (d) : p.badge (p.s.flip d) = p.badge d := by
  unfold badge
  rw [h.span_flip]
  rfl

end OK

/-! ## Prices -/

theorem raise_pos : 0 < p.raise := by xpay p.t.y.pos []

theorem goal_mono : Monotone p.goal := by
  intro k l e
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast e) p.raise_pos.le) _

theorem goal_succ (k) : p.goal (k+1) = p.goal k + p.raise := by
  rw [goal, goal, Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]

theorem lowPremium (k) : p.plain ≤ p.premium k :=
  (show _ ≤ p.premium 0 by
    unfold premium arity
    push_cast
    xpay p.t.y.pos []).trans
    (sub_le_sub_right (p.goal_mono (Nat.zero_le _)) _)

/-- Floor on every term putting in fresh work. -/
abbrev floorCost : ℝ := p.t.f*p.t.m.v 233.05

theorem low_price (i) :
    p.lowCost ≤ p.price i ∧ (i ≠ p.flag → p.floorCost ≤ p.price i) := by
  have c₁ : p.lowCost ≤ p.floorCost := by xpay p.t.y.pos []
  have c₂ : p.floorCost ≤ p.plain - p.cut := by xpay p.t.y.pos []
  have c₃ : p.floorCost ≤ p.oldCost := by xpay p.t.y.pos []
  by_cases h : i = p.flag
  · subst i; exact ⟨le_rfl,fun n => (n rfl).elim⟩
  suffices g : p.floorCost ≤ p.price i from ⟨c₁.trans g,fun _ => g⟩
  match i with
  | .inl .static => exact (h rfl).elim
  | .inl .incoming => exact c₃
  | .inl (.other _) => exact c₂
  | .inl (.top _) => exact c₂.trans (sub_le_sub_right (p.lowPremium _) _)
  | .inr _ => exact c₃

theorem low_pos : 0 < p.lowCost := by xpay p.t.y.pos []

theorem cost_mono : Monotone p.cost := fun _ _ le =>
  Finset.sum_le_sum fun i _ =>
    nsmul_le_nsmul_left (p.low_pos.le.trans (p.low_price i).1) (le _)

theorem cost_one {d i} (h : 0 < d i) : p.price i ≤ p.cost d :=
  (p.cost_basis i) ▸ p.cost_mono (MI.basis_le_iff.mpr h)

theorem cost_gt {d e} (h : d < e) : p.cost d + p.lowCost ≤ p.cost e := by
  have n : e-d ≠ 0 := mt tsub_eq_zero_iff_le.mp h.not_ge
  obtain ⟨i,g⟩ := MI.exists_basis_le n
  have k := (p.low_price i).1.trans (p.cost_one (MI.basis_le_iff.mp g))
  exact (add_le_add_right k _).trans (by rw [← cost_add, add_tsub_cancel_of_le h.le])

/-- Old defects before starting the ladder require the insert. -/
theorem cost_start {d} (b : p.Before 0 d) (g : ¬p.Thin d) : p.goal 0 ≤ p.cost d := by
  have z : d p.mailed ≠ 0 := fun h => g ⟨h,mark,by simp [fun i => b i (Nat.zero_le _)]⟩
  refine le_trans ?_ (p.cost_one (Nat.pos_of_ne_zero z))
  change _ ≤ p.oldCost
  xpay p.t.y.pos []

/-- Reinserting at step k. An old defect that uses this step,
other than the full response page itself, will already earn
the next price. -/
theorem cost_return {k : p.Step} {d}
    (paid : 0 < d (p.top k))
    (g : ¬p.Thin d)
    (ne : d ≠ p.page k Finset.univ) :
    p.goal (k+1) ≤ p.cost d := by
  rw [goal_succ]
  by_cases z : d p.mailed = 0
  · have legs (i) : 0 < d (p.leaf k i) := by
      rcases legs i with rfl|⟨j,rfl⟩
      · simpa
      · rw [leaf_other, ← count_other p d j]
        exact Nat.pos_of_ne_zero fun e => g ⟨z,_,e⟩
    have le : p.page k Finset.univ ≤ d := by
      intro i
      rw [page,MI.mark_apply]
      split
      · rename_i h
        obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp h
        exact legs j
      · exact Nat.zero_le _
    refine le_trans ?_ (p.cost_gt (lt_of_le_of_ne le ne.symm))
    rw [cost_full,sub_add_eq_add_sub,add_sub_assoc]
    refine add_le_add_right ?_ _
    unfold arity; push_cast
    xpay p.t.y.pos []
  · have le : MI.basis (p.top k) + MI.basis p.mailed ≤ d := by
      intro i
      by_cases h : i = p.top k
      · subst i; simpa [MI.basis_apply,top,mailed] using (show 1 ≤ d (p.top k) from paid)
      rw [Pi.add_apply, MI.basis_ne h, zero_add]
      exact MI.basis_le_iff.mpr (Nat.pos_of_ne_zero z) _
    refine le_trans ?_ (p.cost_mono le)
    rw [cost_add,cost_basis,cost_basis]
    change _ ≤ p.premium k - p.cut + p.oldCost
    rw [premium, sub_sub, sub_add_eq_add_sub, add_sub_assoc]
    refine add_le_add_right ?_ _
    unfold arity; push_cast
    xpay p.t.y.pos []

/-! ## The slate -/

abbrev Cloth := Pict.Cloth p.Var Feed

/-- The planned slate (given its tape). -/
def slate (P : p.Cloth) : Pict.Slate p.scene p.s p.Stub Feed :=
  p.b.sheet .fan p.input .static (fun _ : Unit => .incoming)
    (fun _ => p.b.insert .fan p.input) p.cost P

theorem sheet (P) :
    p.b.Sheet .fan p.input (fun _ : Unit => .incoming)
      (fun _ => p.b.insert .fan p.input) (p.slate P) :=
  p.b.sheet_single _ _ (by simp) _ _

theorem page_billed {k U} {P} (pos : U.Nonempty) :
    (p.slate P).Bills (p.page k U) := by
  obtain ⟨i,g⟩ := pos
  refine ⟨fun f => ?_,stamps_page ..⟩
  simpa [g] using f _ (p.not_flag k i)

theorem page_base (P) (k) {U} (pos : U.Nonempty) :
    (p.slate P).base (p.page k U) = 0 := by
  obtain ⟨i,g⟩ := pos
  refine (p.sheet P).other ?_ ?_ ?_
  · intro e
    simpa [g] using congrFun e (p.leaf k i)
  · change _ ≠ MI.basis p.flag
    intro e
    simpa using congrFun e p.flag
  · change ∀ _ : Unit, _ ≠ MI.basis p.mailed
    intro _ e
    simpa using congrFun e p.mailed

theorem billed_cost {d P} (b : (p.slate P).Bills d) :
    p.floorCost ≤ p.cost d := by
  have z : ¬ ∀ i, i ≠ p.flag → d i = 0 := b.1
  push Not at z
  obtain ⟨i,e,g⟩ := z
  exact ((p.low_price i).2 e).trans (p.cost_one (Nat.pos_of_ne_zero g))

namespace OK

variable {p} (h : p.OK)
include h

theorem mint : p.s.Mint p.b.z.year 0 ∅ := h.lawful.mint .fan

theorem charge : p.s.fee = p.t.f*c 195 := by
  rw [h.mint.fee, ← h.fee]

theorem ward : p.s.w = p.t.f*c 190 := by
  rw [h.mint.w, ← h.fee]

theorem room : p.s.room = p.t.f*c 80 := by
  rw [h.mint.room, ← h.fee]

theorem menu : p.t.m.Next p.b.z.year.menu := h.pages

theorem x : p.b.z.year.x = p.t.f := h.fee

theorem warm (d : p.Deg) : Studio.cool p.b.z.year * d.size ≤ p.cost d := by
  have g : Studio.cool p.b.z.year ≤ p.lowCost := by
    xpay p.t.y.pos [h.menu,h.x]
  rw [mul_comm, ← nsmul_eq_mul, ← MI.weight_const]
  exact Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right (g.trans (p.low_price i).1) _

theorem budget : p.s.Budget p.cost := by
  have m := h.mint
  have g : p.oldCost + 2*p.s.fee ≤ p.b.z.year.cheap 0 := by
    rw [h.charge]
    change _ ≤ p.b.z.year.f * p.b.z.year.menu.v 234.5 * 1 / _
    xpay p.t.y.pos [h.menu,h.x]
  refine ⟨fun _ _ _ => (cost_add ..).le,fun {i} hi => ?_⟩
  rw [cost_basis]
  refine g.trans ?_
  by_cases j : i ∈ p.s.txn
  · refine le_trans ?_ (m.txn_cost j)
    unfold Year.cheap Year.p
    simp only [Fin.val_zero, pow_zero,mul_one]
    xpay p.b.z.year.pos []
  · exact m.solo_cost ⟨hi,j⟩

theorem endowment : p.b.z.year.cap ≤ p.goal p.steps := by
  xpay p.t.y.pos [h.menu,h.x]

theorem insert [ElemTheory] [RawTheory] {P}
    (t : Taped P (MI.basis p.mailed) (p.b.insert .fan p.input)) :
    p.b.Expense .fan .incoming (p.b.insert .fan p.input) (p.slate P) := by
  refine Pict.House.insert_expense h.lawful h.coat.toBed ?_ t
  have e : (p.slate P).cost (dot .incoming) = p.oldCost := p.cost_basis p.mailed
  change Price ((p.slate P).cost (dot .incoming) + 2*p.s.fee) _
  rw [e]
  have le : p.oldCost + 2*p.s.fee ≤ p.b.z.x*p.t.m.v 233.38 := by
    rw [h.charge,h.fee]
    xpay p.t.y.pos []
  refine House.insert_price (fun k X s t => Price.mono (h.coat.close _ _ _ ?_ ?_) le)
  · exact (mul_nonneg (by norm_num) p.scene.width_pos.le).trans
      (p.scene.seat_trim_lower s t).le
  · rw [h.lawful.dial]
    exact (p.scene.seatX_range s).2.le.trans (p.scene.ranking.2.2.trans
      (mul_le_mul_of_nonneg_right (by norm_num) p.scene.L_pos.le))

/-- Sufficient checks for this slate. -/
theorem plan [ElemTheory] [RawTheory] {P : p.Cloth}
    (deck : p.s.Deck lens P) (hook : Hook p.scene P)
    (flat : Taped P (MI.basis p.flag) (p.b.flat .fan p.input))
    (mail : Taped P (MI.basis p.mailed) (p.b.insert .fan p.input)) :
    p.b.Plan .fan p.input (p.slate P) := by
  refine (p.sheet P).plan h.lawful
    ⟨h.coat.toEntry,h.budget,?_,fun _ => h.warm _,fun _ b => ?_,deck,hook,flat⟩
    (fun _ => h.insert mail)
  · change p.cost (MI.basis p.flag) + 2*p.s.fee ≤ _
    rw [cost_basis,h.charge]
    change p.lowCost + _ ≤ _
    xpay p.t.y.pos [h.pages,h.fee]
  · exact le_trans (by xpay p.t.y.pos [h.pages,h.fee]) (p.billed_cost b)

end OK
end SetUp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
