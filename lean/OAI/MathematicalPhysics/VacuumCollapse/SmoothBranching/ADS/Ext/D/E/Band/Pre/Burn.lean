module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Ember
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Access
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.UriRegister
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Pivot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.ExitMask

/-!
# Burner edits

Steering our way to the step period. Three parts:

* procurement and stocking;
* burning (preview edit and striking edit);
* steering.

# Procuring transactions

F.D10. In the joint optical/G transition we spend on three markers:
the two initial stars of the optical stepping plan (which in part
plan ahead), and the coherent cut. Their blank legs matter; in fact
the two pieces to place will be:

* optical markers for tomorrow and today, and blanks of the cut;
* marker of the cut.

These are *actual* programs at the burner grade. Earnings are here
billed by a bare-venue calculation. This part gives the stock:
admissibility and support, and the bills.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 8192 -- nested Pi on the steering space

@[expose] public section
noncomputable section

section
open ZoomCalc Place Engine Engine.Aurora Engine.Kiln Engine.Microwave Step

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-! ## Signals -/

namespace Rx.Valid

variable {j : Jar b} {r s : Rx b.page}

theorem zero : Valid j 0 where
  supp h := (h rfl).elim
  lifts _ := .const _
  real _ _ _ _ _ _ _ := (star_zero _).symm
  text _ _ _ _ _ := ⟨.const _, fun _ _ _ _ => rfl, fun _ _ => .const _⟩
  period _ _ _ _ _ _ _ := rfl
  slow _ _ _ _ _ _ _ _ _ _ := by
    simp only [Pi.zero_apply, mul_zero]
    exact .const _

theorem add (hr : Valid j r) (hs : Valid j s) : Valid j (r+s) where
  supp {t k T z v p} h := by
    by_cases e : r t k T z v p = 0
    · exact hs.supp (by simpa only [Pi.add_apply, e, zero_add] using h)
    · exact hr.supp e
  lifts t := (hr.lifts t).add (hs.lifts t)
  real _ _ _ _ _ _ _ := by simp only [Pi.add_apply, hr.real, hs.real, star_add]
  text _ _ _ _ _ := ⟨(hr.text ..).lift.add (hs.text ..).lift,
    fun ht hz _ _ => congrArg₂ (·+·) ((hr.text ..).deck ht hz ..) ((hs.text ..).deck ht hz ..),
    fun _ _ => ((hr.text ..).hol ..).add ((hs.text ..).hol ..)⟩
  period hy _ _ _ _ _ _ :=
    congrArg₂ (·+·) (hr.period hy ..) (hs.period hy ..)
  slow t _ _ _ hk hT hz v p i := by
    simp only [Pi.add_apply, mul_add (KC.wave _)]
    exact .add (hr.slow t hk hT hz v p i) (hs.slow t hk hT hz v p i)

theorem smul (hr : Valid j r) (c : K) : Valid j (c • r) where
  supp {_ _ _ _ v _} h := hr.supp (v := v) fun e => h (by simp only [Pi.smul_apply, e, smul_zero])
  lifts t := (LiftsOn.const c).smul (hr.lifts t)
  real _ _ _ _ _ _ _ := by simp only [Pi.smul_apply, hr.real, star_smul, star_trivial]
  text _ _ _ _ _ := ⟨(LiftsOn.const c).smul (hr.text ..).lift,
    fun ht hz _ _ => congrArg (c • ·) ((hr.text ..).deck ht hz ..),
    fun _ _ => (Hol.const c).smul ((hr.text ..).hol ..)⟩
  period hy _ _ _ _ _ _ := congrArg (c • ·) (hr.period hy ..)
  slow t _ _ _ hk hT hz v p i := by
    simp only [Pi.smul_apply, mul_smul_comm]
    simp only [KC.smul_def]
    exact .mul (.const _) (hr.slow t hk hT hz v p i)

theorem neg (hr : Valid j r) : Valid j (-r) := by
  simpa only [neg_one_smul] using hr.smul (-1)

theorem sub (hr : Valid j r) (hs : Valid j s) : Valid j (r-s) := by
  rw [sub_eq_add_neg]
  exact hr.add hs.neg

end Rx.Valid

section

open G.Head G.Lyre
open scoped Classical

variable [E.Size] [Socket] (j : Jar b) (σ : Skin b.page)

theorem arc_hear [IntegrationTheory] {F : K → Packet b.page}
    (a : Arc F) (h : ∀ u ∈ delta, ∀ x, Lifts (F u x)) :
    Arc (fun u => hear j σ (F u)) := by
  intro t k T z v p
  simp only [hear]
  split
  · refine Arc.linear ?_ ((earLin j σ t k T z v p).restrictScalars K)
    simp only [Clock.mode_apply, fourierCoeffZ_apply]
    refine arc_integralZ_finite
      (fun _ _ => (Arc.const _).smul' (a _ _)) (fun u hu => ?_)
    exact ((LiftsOn.const _).pairZ .id).wave.smul
      ((h u hu _).comp (.pair .id (.const _)) (fun _ _ => trivial))
  · exact .const _

end

/-! ## Stock -/

variable [E.Size] [Socket] (o : Office b)

open G.Head G.Lyre

/-- Two-part bid: optical and hard. -/
abbrev Bid (b : Book) := AXJet b.page × Rx b.page

def shape (x : Bid b) : Prop :=
  Coupon o.a 0 x.1 ∧ Rx.Valid o.toJar x.2

abbrev Tender (x : Bid b) := Steering.Ready (shape o) (fee b) x

section
omit [Socket]
variable {o} {x y : Bid b}

theorem shape_line (c : K) (hx : shape o x) (hy : shape o y) :
    shape o (x + c • y) :=
  ⟨hx.1.add (hy.1.smul c), hx.2.add (hy.2.smul c)⟩

theorem Tender.zero : Tender o 0 :=
  ⟨⟨.zero, .zero⟩, .zero⟩

theorem Tender.line (hx : Tender o x) (hy : Tender o y) {t} (ht : t ∈ delta) :
    Tender o (x + t • y) :=
  ⟨shape_line _ hx.shape hy.shape,
    hx.price.add (by simpa only [zero_add] using (mem_delta.mp ht).price.smul hy.price)⟩

end

/-- A ticket prepared as the edit to fire. -/
structure Bill (X : Packet b.page) : Prop extends Purchasing o 0 X where
  price : Price (rate b 233.59) X

def bill (F : Stove o.a) (v : K) (p : KV 4) :=
  ∑ d, feeZ b ((F (some d)).bid o 0 0) v p

structure Tinder (a : Atlas b) where
  bank : Stove a
  preview : Bid b → Stove a
  post : Bid b → Stove a

/-- Launch at the first edit. -/
def Tinder.prime (T : Tinder o.a) (x : Bid b) :=
  pile o (T.preview x) - pile o T.bank

/-- Launch at the second edit. -/
def Tinder.strike (T : Tinder o.a) (x : Bid b) :=
  pile o (T.post x) - pile o (T.preview x)

/-- Prepayment for Day One. -/
def advance (x : Bid b) :=
  roll o.a 0 x.1

def Cool (F : Stove o.a) := F none dims.mark = 0

structure Receipt (s : Flame o.a) (σ : Skin b.page) (T : Tinder o.a) (x : Bid b) : Prop where
  preview : Fire o (T.preview x)
  post : Timely o (T.post x)
  cool : Cool o (T.preview x)
  first : Bill o (T.prime o x)
  second : Bill o (T.strike o x)
  chop : Within (chopLot o.a) (0, T.strike o x)
  clear : ClearDay (pile o (T.post x) - reserve o s - paint o s (peg _) (advance o x))
  hard : Price (fee b + b.i 10)
    (hear o.toJar σ (((T.post x) none).fac o).F - x.2)
  bid (v p) : Walk b p → Price (fee b + b.i 8) (bill o (T.post x) v p - x.1 v p)

structure Stock (s : Flame o.a) (σ : Skin b.page) (T : Tinder o.a) : Prop where
  bank : Fire o T.bank
  cool : Cool o T.bank
  reserve : pile o T.bank = reserve o s
  idle (v p) : Walk b p → Price (fee b + b.i 8) (bill o T.bank v p)
  fill {x} : Tender o x → Receipt o s σ T x
  line (x y) : Arc (fun t : K => T.prime o (x + t • y)) ∧
    Arc (fun t : K => T.strike o (x + t • y))

/-! ## Recipe -/

namespace Recipe

def pay (A : AXJet b.page) (d : Date b.page) :=
  if d = 0 then prize o.a 0 A else if d = peg _ then roll o.a 0 A else 0

variable (s : Flame o.a)

def load (A : AXJet b.page) (F : Batch o.a) : Stove o.a
  | none => F
  | some d => s.act d (pay o A d)

def fill (Q : Match o.a) : Tinder o.a where
  bank := load o s 0 0
  preview x := load o s x.1 (Q.send 0)
  post x := load o s x.1 (Q.send x.2)

/-- Inputs for the arithmetic of optical pay. -/
structure Purse (A : AXJet b.page) : Prop where
  coupon : Coupon o.a 0 A
  price : Price (fee b) A

variable {o s}

omit [Socket]

omit [Zoom] [E.Size] in
private theorem peg_ne {m : Menu} : peg m ≠ 0 :=
  fun e => Nat.succ_ne_zero _ (congrArg Fin.val e)

theorem pay_zero (d) : pay o 0 d = 0 := by
  unfold pay
  split
  · exact (add_left_cancel ((prize_add _ _ 0 0).symm.trans
      (by simp only [add_zero])))
  split
  · exact (add_left_cancel ((roll_add _ _ 0 0).symm.trans
      (by simp only [add_zero])))
  rfl

theorem sum_pay (A) : ∑ d, pay o A d = A := by
  have formula (d) : pay o A d =
      (if d = 0 then prize o.a 0 A else 0) + if d = peg _ then roll o.a 0 A else 0 := by
    unfold pay
    split
    · subst d
      rw [ite_eq_right peg_ne.symm, add_zero]
    rw [zero_add]
  simp_rw [formula]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _), prize_add_roll]

namespace Purse

theorem zero : Purse o 0 := ⟨.zero, .zero⟩

variable (ha : Shelter o.a) {A} (p : Purse o A)
include ha p

variable [ElemTheory]

theorem pay_price (d) : Price (fee b) (pay o A d) := by
  unfold pay
  split
  · exact prize_price ha p.price
  split
  · exact roll_price ha p.price
  exact .zero

variable [Geo.PostTheory]

theorem ready (d) : (pay o A d).Ready o.a d age.t := by
  unfold pay
  split
  · subst d; exact p.coupon.prize_ready ha
  split
  · subst d; exact p.coupon.roll_ready ha rfl
  exact .zero

variable (hs : Stable o s)
include hs

theorem burn (d) : Burn o s d (pay o A d) age :=
  hs.burn (age_valid b) (by intro e; cases e) (Nat.zero_le _) (p.ready ha d)

theorem bill (F) (v p') (w : Walk b p') :
    Price (fee b + b.i 8) (bill o (load o s A F) v p' - A v p') := by
  have g : ∑ d, pay o A d v p' = A v p' := by
    rw [← Finset.sum_apply, ← Finset.sum_apply, sum_pay]
  rw [← g, Pre.bill, ← Finset.sum_sub_distrib]
  refine Price.sum fun d _ => (p.burn ha hs d).bid (p.pay_price ha d) v p' w

theorem price_act (d) :
    Price (bud b (some d)) (s.act d (pay o A d) dims.mark) := by
  rw [Flame.act, ite_eq_left rfl]
  by_cases hd : d.val ≤ 1
  · rw [bud, twig, min_eq_left hd]
    exact ((p.burn ha hs d).price (p.pay_price ha d)).mono (sub_le_self _ (by eprice [b.yr.pos]))
  have h : pay o A d = 0 := by
    rw [pay, ite_eq_right, ite_eq_right]
    · rintro rfl; exact hd le_rfl
    · rintro rfl; exact hd (Nat.zero_le _)
  rw [h, map_zero]
  exact .zero

theorem fire {F : Batch o.a} (cut : F.Cut) (good : F.Good o.toJar age)
    (self : F.Self) (mark : Price (markFloor b) (F dims.mark))
    (unmark : ∀ i, i ≠ dims.mark → Price b.cutLeaf (F i)) :
    Fire o (load o s A F) where
  good
    | none => good
    | some d => (p.burn ha hs d).good
  cut := cut
  star d := (p.burn ha hs d).night
  hollow d := (p.burn ha hs d).hollow
  self
    | none => self
    | some d => (p.burn ha hs d).self
  unmark
    | none => unmark
    | some d => fun i n => by
      rw [load, Flame.act, ite_eq_right n]
      exact (hs.blank d i).mono (twig_flame b d)
  mark
    | none => mark
    | some d => p.price_act ha hs d

theorem timely [Socket] {σ r F} (h : Invoice o σ r F) :
    Timely o (load o s A F) :=
  ⟨p.fire ha hs h.cut h.good h.pair h.mark (fun _ => h.blanks), h.early⟩

end Purse

theorem idle [ElemTheory] [Geo.PostTheory] (ha : Shelter o.a) (hs : Stable o s) :
    Fire o (load o s 0 0) := by
  have c := hs.good 0 (age_valid b) dims.mark
  have f := hs.self 0 dims.mark
  rw [hs.mark] at c f
  exact Purse.zero.fire ha hs (fun n => (n rfl).elim) (fun _ => c)
    (fun _ => f) .zero fun _ _ => .zero

/-! ## Two edits -/

section
variable (l : IsLinearMap KC o.seed)
include l

theorem paint_zero (d) : paint o s d 0 = 0 := by
  rw [paint, map_zero, l.map_zero]

private theorem act (ha : Stable o s) (d A) :
    ∑ i, o.seed (s.act d A i) =
      (∑ i, o.seed (s.blank d i)) + paint o s d A := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem dims.mark (Finset.mem_univ _)]
  · rw [Flame.act, ite_eq_left rfl, ha.mark, l.map_zero, sub_zero]
    rfl
  · intro i _ n
    rw [Flame.act, ite_eq_right n, sub_self]

def optical (o : Office b) (s : Flame o.a) (A : AXJet b.page) :=
  paint o s 0 (prize o.a 0 A) + paint o s (peg _) (roll o.a 0 A)

theorem sum_paint (A) : ∑ d, paint o s d (pay o A d) = optical o s A := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
    Finset.sum_eq_single_of_mem (peg _) (Finset.mem_erase.mpr ⟨peg_ne, Finset.mem_univ _⟩)]
  · rw [pay, ite_eq_left rfl, pay, ite_eq_right peg_ne, ite_eq_left rfl]
    rfl
  · intro d h n
    rw [pay, ite_eq_right (Finset.mem_erase.mp h).1, ite_eq_right n, paint_zero l]

variable (ha : Stable o s)
include ha

theorem pile_load (A F) :
    pile o (load o s A F) = (∑ i, o.seed (F i)) + (reserve o s + optical o s A) := by
  rw [pile, Fintype.sum_option]
  simp_rw [load, act l ha]
  rw [Finset.sum_add_distrib, sum_paint l, reserve]

variable (Q : Match o.a)

theorem bank : pile o (fill o s Q).bank = reserve o s := by
  rw [fill, pile_load l ha, ← sum_paint l]
  simp_rw [pay_zero, paint_zero l, Pi.zero_apply, l.map_zero]
  rw [Finset.sum_const_zero, Finset.sum_const_zero, zero_add, add_zero]

theorem prime (x) :
    (fill o s Q).prime o x = (∑ i, o.seed (Q.send 0 i)) + optical o s x.1 := by
  rw [Tinder.prime, bank l ha, fill, pile_load l ha]
  abel

theorem strike (x) :
    (fill o s Q).strike o x = o.seed (Q.send x.2 dims.mark) := by
  rw [Tinder.strike, fill, pile_load l ha, pile_load l ha,
    add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem dims.mark (Finset.mem_univ _)]
  · rw [Match.send, Match.send, ite_eq_left rfl, ite_eq_left rfl, map_zero, l.map_zero, sub_zero]
  · intro i _ n
    rw [Match.send, Match.send, ite_eq_right n, ite_eq_right n, sub_self]

omit ha in
private theorem opt_line (x y : AXJet b.page) (t : K) :
    optical o s (x + t • y) = optical o s x + t • optical o s y := by
  have h (d : Date b.page) (A B) : paint o s d (A + t • B) =
      paint o s d A + t • paint o s d B := by
    rw [← algebraMap_smul KC, paint, map_add, map_smul, l.map_add, l.map_smul, algebraMap_smul]
    rfl
  unfold optical
  rw [prize_add, roll_add, prize_smul, roll_smul, h, h, smul_add,
    add_add_add_comm]

theorem line (x y : Bid b) :
    Arc (fun t : K => (fill o s Q).prime o (x + t • y)) ∧
    Arc (fun t : K => (fill o s Q).strike o (x + t • y)) := by
  simp_rw [prime l ha, strike l ha, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, opt_line l]
  constructor
  · exact fun a z => Arc.add (.const _) (.line _ _)
  · have lm (t : K) y : o.seed (t • y) = t • o.seed y :=
      ((l.mk' _).restrictScalars K).map_smul _ _
    simp_rw [Match.send, ite_true, map_add, map_smul, l.map_add, lm]
    exact fun a z => Arc.line _ _

end

end Recipe

variable (s : Flame o.a)

/-- Qualifications of an exchange at our burner age. -/
structure Cashier : Prop extends Tapes o where
  linear : IsLinearMap KC o.seed
  stable : Stable o s
  register : Register o s
  add {x y} : Purchasing o 0 x → Purchasing o 0 y → Purchasing o 0 (x+y)
  launch {F} : (scan o.toJar).Contract F → F.Pair F → Price b.cutLeaf F →
    Within (entryLot o.a) (0, o.seed F) → Purchasing o 0 (o.seed F)
  paid {F} : (scan o.toJar).Contract F → Price b.cutLeaf F →
    Price (rate b 233.59) (o.seed F)
  seed_wave {F} : (scan o.toJar).Contract F → (o.hearth age).Wave (o.seed F)

omit [E.Size] [Socket] in
private theorem bud_cut (b : Book) (d) : b.cutLeaf ≤ bud b d :=
  le_trans (by rw [cut_leaf]; eprice [b.yr.pos]) (bud_big b d)

namespace Cashier

open Recipe

variable {o s} (h : Cashier o s)
include h

theorem shed : Shelter o.a := h.session.shed

theorem bill_add {x y} (a : Bill o x) (b : Bill o y) : Bill o (x+y) :=
  ⟨h.add a.toPurchasing b.toPurchasing, a.price.add b.price⟩

theorem bill_zero : Bill o 0 := by
  have c := h.stable.good 0 (age_valid b) dims.mark
  have f := h.stable.self 0 dims.mark
  rw [h.stable.mark] at c f
  refine ⟨?_, .zero⟩
  rw [← h.linear.map_zero]
  refine h.launch c f .zero ?_
  rw [h.linear.map_zero]
  exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

section
variable [FourierTheory]

private theorem within_cut {F : Batch o.a} (cut : F.Cut) (g : F.Good o.toJar age)
    (i) :
    Within (entryLot o.a) (0, o.seed (F i)) ∧
    ((∀ k, F i k ≠ 0 → central (o.a.rho k.c)) → Within (chopLot o.a) (0, o.seed (F i))) := by
  have aux {a z} (n : o.seed (F i) a z ≠ 0) :
      z.2 ∈ entryLot o.a ∧
      ((∀ k, F i k ≠ 0 → central (o.a.rho k.c)) → z.2 ∈ chopLot o.a) := by
    obtain ⟨l, il, n⟩ := Bedrock.occupied (h.seed_wave (g i)).has n
    obtain ⟨k, s, _, v⟩ := h.voice (g i) il n
    obtain ⟨⟨t, u, e⟩, _⟩ := cut v
    obtain ⟨j, m⟩ := h.session.cut_cover s (show k.job = .cut t by rw [Stem.job, e]; rfl)
    exact ⟨j, fun p => m (p _ v)⟩
  exact ⟨⟨fun _ _ _ => rfl, fun _ _ c => of_not_not fun n => c (aux n).1⟩,
    fun p => ⟨fun _ _ _ => rfl, fun _ _ c => of_not_not fun n => c ((aux n).2 p)⟩⟩

theorem cut {σ r F} (m : Invoice o σ r F) (i) : Bill o (o.seed (F i)) := by
  have p : Price b.cutLeaf (F i) := by
    by_cases e : i = dims.mark
    · subst i
      exact m.mark.mono (bud_cut b none)
    exact m.blanks e
  exact ⟨h.launch (m.good i) (m.pair i) p (h.within_cut m.cut m.good i).1, h.paid (m.good i) p⟩

end

variable [ElemTheory] [Geo.PostTheory]

theorem optical {A} (q : Purse o A) : Bill o (Recipe.optical o s A) := by
  have p (d) : Price (fee b) (Recipe.pay o A d) := q.pay_price h.shed d
  have key (d) : Coin o 0 d (Recipe.pay o A d) → Bill o (paint o s d (Recipe.pay o A d)) := by
    intro k
    refine ⟨h.register.buy k (p _), ?_⟩
    have f := q.burn h.shed h.stable d
    have m := q.price_act h.shed h.stable d
    have g := f.good dims.mark
    rw [Flame.act, ite_eq_left rfl] at g m
    exact h.paid g (m.mono (bud_cut b _))
  unfold Recipe.optical
  refine h.bill_add ?_ ?_
  · specialize key 0
    rw [Recipe.pay, ite_eq_left rfl] at key
    exact key (q.coupon.prize_coin o h.shed)
  · specialize key (peg _)
    rw [Recipe.pay, ite_eq_right peg_ne, ite_eq_left rfl] at key
    exact key (q.coupon.roll_coin o h.shed rfl)

section
variable [Wire]

private theorem zeroes {A} (q : Purse o A) :
    ClearDay (paint o s 0 (prize o.a 0 A)) := by
  have r := q.burn h.shed h.stable 0
  have c := r.good dims.mark
  have t : ∀ k, s.act 0 (Recipe.pay o A 0) dims.mark k ≠ 0 → k.r.node.date.val = 0 := by
    intro k n
    obtain ⟨⟨_, e⟩, _⟩ := r.night n
    rw [e]
    rfl
  have y := h.toTapes.clear c t
  rw [Flame.act, ite_eq_left rfl, Recipe.pay, ite_eq_left rfl] at y
  exact y

private theorem clear {A σ r F} (q : Purse o A) (m : Invoice o σ r F) :
    ClearDay (pile o (load o s A F) - reserve o s -
      paint o s (peg _) (roll o.a 0 A)) := by
  rw [pile_load h.linear h.stable, add_sub_assoc, add_sub_cancel_left,
    Recipe.optical, add_sub_assoc, add_sub_cancel_right]
  refine Bearing.add (Bearing.sum fun i _ => h.toTapes.clear (m.good i) ?_) (h.zeroes q)
  intro k n
  obtain ⟨⟨_, _, e⟩, _⟩ := m.cut n
  rw [e]
  rfl

variable [FourierTheory] {σ : Skin b.page} {Q : Match o.a}

theorem receipt (sg : Signed o σ Q) {x} (hx : Tender o x) :
    Receipt o s σ (fill o s Q) x :=
  have q : Purse o x.1 := ⟨hx.shape.1, hx.price.1⟩
  have m₀ := sg 0 .zero .zero
  have m := sg x.2 hx.shape.2 hx.price.2
  { preview := (q.timely h.shed h.stable m₀).toFire
    post := q.timely h.shed h.stable m
    cool := by
      change Q.send 0 dims.mark = 0
      rw [Match.send, ite_eq_left rfl, map_zero]
    first := by
      rw [prime h.linear h.stable]
      exact h.bill_add
        (Finset.sum_induction _ _ (fun _ _ => h.bill_add) h.bill_zero fun i _ => h.cut m₀ i)
        (h.optical q)
    second := by
      rw [strike h.linear h.stable]
      exact h.cut m _
    chop := by
      rw [strike h.linear h.stable]
      exact (h.within_cut m.cut m.good _).2 fun _ => m.early
    clear := h.clear q m
    hard := m.earn
    bid := q.bill h.shed h.stable _ }

theorem stock (sg : Signed o σ Q) : Stock o s σ (fill o s Q) where
  bank := idle h.shed h.stable
  cool := rfl
  reserve := bank h.linear h.stable Q
  idle v p w := by
    simpa only [Pi.zero_apply, sub_zero, Recipe.fill] using Purse.zero.bill h.shed h.stable 0 v p w
  fill := h.receipt sg
  line := Recipe.line h.linear h.stable Q

end

end Cashier

end

/-!
# Burning edits

F.D10. The burner in two edits.

* In the first edit we are not yet paying G charge; we can use
  full release. Moreover retained part and pure hard density modes
  remain *tiny*, even after today's optical issuance.
* In the second we pay G charge. We need the pure hard density exactly
  zero past a strip; on the strip a reading needs to be tiny to very
  high accuracy (to be steered later); *before* it the old validation suffices.
  To achieve this we wipe: take the retained seed at G modes from
  the first edit, cut off. Then add the remaining launch and proceed
  with G retention.

Marker at the cut issuance: in the second edit (even though the
rest of this issuance is placed in the first).
-/

section
open ZoomCalc Place Engine Engine.Kiln Step

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-! ## Wipe -/

def wick (a : Atlas b) :=
  radial b (stripe a 0.06) (stripe a (-0.06))

namespace wick

variable {a : Atlas b} (h : Shelter a)
include h

private theorem gap : Gap b (stripe a 0.06) (stripe a (-0.06)) :=
  h.day_gap (Session.six b) (by norm_num)

theorem lid [ElemTheory] : Lid b (wick a) := h.radial_gap (gap h)

variable {X : KV 4}

theorem past (p : Past a X) : wick a X = 0 := by
  apply (gap h).radial_zero
  rw [UpTo.day h _ (Session.six b) X, real_scientific]
  exact .of_le (le_of_not_ge fun k => p (.of_le k))

theorem before (p : ¬ UpTo (-0.06) (a.cartDay X)) :
    wick a X = 1 ∧ X ∉ chopLot a := by
  have d : ¬ Fuzzy (b.ann.level X) (stripe a (-0.06)) := by
    rw [UpTo.day h _ (lt_trans (by norm_num) (Session.six b)) X, map_neg, real_scientific]
    exact p
  exact ⟨(gap h).radial_one (.of_le (le_of_not_ge fun k => d (.of_le k))), fun x => d x.2.1⟩

end wick

variable [E.Size] [Socket] (o : Office b)

def heat (Y : Page b) :=
  hum o Y.2

def ash (Y : Page b) :=
  crop (wick o.a) (heat o Y)

def wickage (Y : Page b) :=
  ash o Y - heat o Y

def kindle (Y : Page b) (p : Packet b.page) :=
  update o .full Y (0, p)

def burn (Y : Page b) (p : Packet b.page) :=
  update o .wall Y (0, p + wickage o Y)

/-- Relative error (we need to clear a reading of it). -/
def smoke (Y Y' : Page b) :=
  (out o .full Y').F - crop (wick o.a) (out o .full Y).F

/-- Changes obey the gauge equation. -/
structure Change (Y Y' : Page b) : Prop where
  balance : Balance o age (Y'.1 - Y.1) ((out o .full Y').eff - (out o .full Y).eff)
  price : Price (rate b 233.58) (Y' - Y)
  within : Within (entryLot o.a) (Y' - Y)

/-- Tiny pure hard modes. -/
structure Mild (Y : Page b) : Prop where
  price : Price (rate b 233.7) (heat o Y)
  hard (g) : CartInt g → g.hard ≠ 0 → ∀ a, Price (rate b 233.7)
    (Clock.mode ((out o .full Y).F a) (enc 0 g 0))

def Banked (p : Packet b.page) : Prop :=
  ∀ a, o.rig.dock.trim .wall (p a) = 0

/-- Bank of cold transactions up to a tiny quantity with the character
of a retained seed. Importantly the *seed* is known in this format;
the tiny estimate on heat follows, as does an exact relation. -/
structure Bank (z : Slip) (Y₀ Y : Page b) (F : Stove o.a) : Prop where
  change : Change o Y₀ Y
  fits : Fits o age Y
  fire : Fire o F
  cool : Cool o F
  valid : Valid o z Y₀ age Y
  checked : Checked o (strong z) (out o .full Y).F
  price : Price (rate b 233.74) (coat o .full .full Y - pile o F)
  banked : Banked o (coat o .full .full Y - pile o F)

/-- Through the second edit. -/
structure Blaze (z : Slip) (Y₀ Y Y' : Page b) (F : Stove o.a) : Prop where
  change : Change o Y₀ Y'
  preview : Fits o age Y
  fits : Fits o age Y'
  mild : Mild o Y
  fire : Timely o F
  chop : Within (chopLot o.a) (Y'-Y)
  coat : coat o .wall .full Y' = pile o F + ash o Y
  hit : Heard o (strong z) (out o .full Y).F (out o .full Y').F →
    Valid o z Y₀ age Y'

abbrev dawn := Age.dawn 1

/-- The specific widening we need for the transition. -/
structure Widens : Prop where
  forge : Forge o dawn .wall
  step {p} : (o.hearth age).Has p → Bearing (fun d l => Past o.a d.2.2 → l = 0) p →
    (o.hearth dawn).Has p
  launch {F} : Fire o F → (o.hearth dawn).Wave (pile o F)

/-- Qualifications for using burner edits. -/
structure Crate (z : Slip) : Prop extends Tapes o where
  goods : AtDawn o
  lab : Station o z age
  mask : Lid.Fits (wick o.a) o age
  widens : Widens o
  spot {Y Y'} : Legal o age Y → Legal o age Y' → Within (chopLot o.a) (Y'-Y) →
    ∀ a t, t.2 ∉ chopLot o.a → (out o .full Y').F a t = (out o .full Y).F a t
  law {Y} : Fits o age Y → b.Moving (out o .full Y).F ∧
    ∀ a z i j, star ((out o .full Y).F a z i j) = (out o .full Y).F a z i j

variable {o} {z : Slip} {Y₀ Y Y' : Page b} {F F' : Stove o.a}

omit [E.Size] [Socket] in
theorem running (b : Book) : Running b age := ⟨age_valid _, fun h => by cases h⟩

theorem mode_sub_price [ClockTheory] {t} (hf : Forge o age t) {x y}
    (hx : (o.hearth age).Has x) (hy : (o.hearth age).Has y) {p : ℝ}
    (hp : Price p (x-y)) (a k) :
    Price p (Clock.mode (x a) k - Clock.mode (y a) k) := by
  have lifts : Lifts ((x-y) a) :=
    (Bedrock.has_matrix (hf.has_sub hx hy)).regular.width.lifts.comp
      ((LiftsOn.const a).pair .id) (Set.mapsTo_univ _ _)
  have h := Clock.price_modes lifts (hp a) k
  rwa [Pi.sub_apply, Clock.mode_sub] at h

namespace Crate

omit [E.Size] [Socket] in
theorem chop (b : Book) : Border b (-0.06) (Age.α b 0.5) :=
  ⟨lt_trans (by norm_num) (Session.six b), (lot_border (b := b) 0).2⟩

variable (h : Crate o z)
include h

private theorem shed : Shelter o.a := h.session.shed

private theorem full : Forge o age .full := (h.lab.full rfl).forge

private theorem wall : Forge o age .wall := h.lab.wall.forge

private theorem slack : rate b 233.7 ≤ rate b 233.74 - 10^5 * o.oracle.w - o.oracle.w := by
  have l := h.full.sound.valid.large.trans h.full.budget_ge
  have u : rate b 233.7 ≤ rate b 233.74 - budget b := by eprice [b.yr.pos]
  linarith only [u, l, h.full.sound.valid.pos]

private theorem tariff_slack : rate b 233.58 ≤ rate b 233.59 - tariff o := by
  have l := h.full.sound.valid.large.trans h.full.budget_ge
  have u : rate b 233.58 ≤ rate b 233.59 - budget b := by eprice [b.yr.pos]
  unfold tariff
  linarith only [u, l, h.full.sound.valid.pos]

/-! ## Through the first edit -/

private theorem refl (u : Legal o age Y) : Change o Y Y where
  balance := by
    have q := (h.lab.shadow_stroke u).balance
    simpa only [sub_self] using h.lab.balance_sub q q
  price := by rw [sub_self]; exact .zero
  within := by rw [sub_self]; exact .zero

private theorem trans (c : Change o Y₀ Y) (d : Change o Y Y') : Change o Y₀ Y' where
  balance := by
    simpa only [sub_add_sub_cancel] using h.lab.balance_add d.balance c.balance
  price := d.price.sub_trans c.price
  within := by simpa only [sub_add_sub_cancel] using d.within.add c.within

theorem start (g : Gantry o z Y₀) (f : Fire o F) (cool : Cool o F)
    (price : Price (rate b 233.74) (coat o .full .full Y₀ - pile o F))
    (banked : Banked o (coat o .full .full Y₀ - pile o F)) :
    Bank o z Y₀ Y₀ F :=
  have v := g.valid (age_valid b) rfl
  ⟨h.refl v.toLegal, ⟨running _, v.toLegal, g.moves, g.real⟩, f, cool, v, g.checked, price, banked⟩

private theorem border_jamb : entryLot o.a ⊆ jamb o.a := lot_jamb h.shed 0

private theorem edit {t : Ret} (l : Lever o age t) (u : Fits o age Y)
    {p} (x : Command o age (0, p)) (m : OnBeat b (0, p)) (r : Whole b (0, p))
    (price : Price (rate b 233.59) p)
    (w : Within (entryLot o.a) (0, p)) :
    let Y' := update o t Y (0, p)
    Fits o age Y' ∧ Change o Y Y' ∧ coat o t .full Y' = coat o t .full Y + p := by
  have s := l.stroke .full .full u.legal x
  have b := s.balance
  rw [show ((0, p) : Page _).1 = 0 from rfl, sub_zero] at b
  exact ⟨⟨running _, s.legal, s.moves u.moving m, s.real u.real r⟩,
    ⟨b, (l.price u.legal x ⟨.zero, price⟩).mono h.tariff_slack,
      l.support u.legal x (lot_border 0) w⟩, s.clad⟩

theorem prime (u : Bank o z Y₀ Y F) (f : Fire o F') (cool : Cool o F')
    (v : Bill o (pile o F' - pile o F)) :
    Bank o z Y₀ (kindle o Y (pile o F' - pile o F)) F' := by
  obtain ⟨k, e, p⟩ := h.edit (h.lab.full rfl) u.fits v.cmd v.moving v.real v.price v.within
  obtain ⟨x, y⟩ := h.lab.pre rfl u.valid u.checked v.cmd (v.within.mono h.border_jamb) v.clean
  have d : coat o .full .full (kindle o Y (pile o F' - pile o F)) - pile o F' =
      coat o .full .full Y - pile o F := by
    rw [kindle, p]
    abel
  exact ⟨h.trans u.change e, k, f, cool, x, y, d.symm ▸ u.price, d.symm ▸ u.banked⟩

/-! ## Cold estimates -/

theorem ash_price (u : Mild o Y) : Price (rate b 233.7) (ash o Y) :=
  h.mask.toLid.price_crop u.price

variable [VentTheory] [Axis.Theory] [GraftTheory] [AfterTheory] [RawTheory] [BoilerTheory]
  [FourierTheory] [IntegrationTheory] [ClockTheory] [Wire]

theorem mild (u : Bank o z Y₀ Y F) : Mild o Y := by
  let k := (Y.1, pile o F)
  have p := h.full.paid u.fits.legal .full .full
  have l := h.full.lit .full
  obtain ⟨pw, pp⟩ := h.goods.keeps F u.fire
  have q : (o.hearth age).Paid (o.rig.furnace .full) .full k := by
    refine ⟨p.metric, pw, pp.mono ?_⟩
    change o.oracle.base + o.oracle.w ≤ opening b
    linarith only [h.full.budget_ge, h.full.opening_ge, h.full.sound.valid.pos]
  obtain ⟨quiet, hard⟩ := h.toBedrock.cold_solve q (h.toTapes.cold u.fire u.cool)
  have d := l.stability p q (p := rate b 233.74)
    ⟨show Price _ (Y.1 - Y.1) by rw [sub_self]; exact .zero, u.price⟩
  rw [h.full.fuel_out u.fits.legal] at d
  have t := (l.ticket q).graded
  constructor
  · have g := (h.toBedrock.hum_price (h.full.wave_sub u.fits.legal.wave t.y) d.y).mono h.slack
    change hum o ((o.rig.furnace .full).solve .full k).y = 0 at quiet
    rw [h.toBedrock.hum_sub, quiet, sub_zero] at g
    exact g
  · intro g i n a
    rw [← sub_zero (Clock.mode _ _), ← hard g i n a]
    exact (mode_sub_price h.full (h.full.hot u.fits.legal .full).F t.F d.F a _).mono
      (h.slack.trans (sub_le_self _ h.full.sound.valid.pos.le))

omit [AfterTheory] [RawTheory] [BoilerTheory] in
theorem coat_wall (u : Bank o z Y₀ Y F) :
    coat o .wall .full Y = pile o F + heat o Y := by
  have z := h.toBedrock.hum_cold (h.goods.keeps F u.fire).1 (h.toTapes.cold u.fire u.cool)
  funext a
  have t := u.banked a
  have r := congrFun z a
  rw [Pi.sub_apply, (h.toBedrock.safe.linear_trim _).map_sub, sub_eq_zero] at t
  change (o.rig.dock.buzz .wall).play (pile o F a) = 0 at r
  have e : o.rig.dock.trim .wall (pile o F a) = pile o F a := by rw [Dock.trim, r, sub_zero]
  rw [e] at t
  rw [coat, Assay.seed_trim h.toBedrock.safe]
  exact congrArg (· + heat o Y a) t

/-! ## Wiping -/

/- Keep common assumptions (engine inversion, Fourier, burner
wiring) through these internal helpers for effecting the second
edit, rather than micromanaging the dependencies. -/

set_option linter.unusedSectionVars false

private theorem heat_wave (u : Fits o age Y) : (o.hearth age).Wave (heat o Y) :=
  h.toBedrock.hum_wave u.legal.wave

private theorem ash_wave (u : Fits o age Y) : (o.hearth age).Wave (ash o Y) :=
  h.mask.wave (h.heat_wave u)

private theorem ash_clear (u : Fits o age Y) : ClearDay (ash o Y) := by
  refine Bearing.clear ?_
  intro d l i n
  rw [ash, seat_crop] at n
  exact h.toBedrock.hum_bearing u.legal.wave i (right_ne_zero_of_smul n)

private theorem ash_guard :
    Bearing (fun d _ => ¬ Past o.a d.2.2) (ash o Y) :=
  fun _ _ _ n p => n (by rw [ash, seat_crop, wick.past h.shed p, zero_smul])

private theorem wickage_wave (u : Fits o age Y) : (o.hearth age).Wave (wickage o Y) :=
  h.wall.wave_sub (h.ash_wave u) (h.heat_wave u)

private theorem wickage_price (u : Mild o Y) : Price (rate b 233.59) (wickage o Y) :=
  ((h.ash_price u).sub u.price).mono (by eprice [b.yr.pos])

private theorem wickage_banked (u : Fits o age Y) : Banked o (wickage o Y) := by
  intro a
  have t : o.rig.dock.trim .wall (heat o Y a) = 0 :=
    Assay.trim_buzz h.toBedrock.safe (h.toBedrock.basic u.legal.wave a) _
  rw [wickage, Pi.sub_apply, (h.toBedrock.safe.linear_trim _).map_sub, t, sub_zero]
  exact retain_mask h.toBedrock.safe (h.toBedrock.basic (h.heat_wave u) _) t
    (h.toBedrock.basic (h.ash_wave u) _) (wick o.a) (fun _ _ => congrFun (mode_crop ..) _)

private theorem wickage_chop (u : Fits o age Y) :
    Within (chopLot o.a) (0, wickage o Y) := by
  refine ⟨fun _ _ _ => rfl, fun a t c => sub_eq_zero.mpr ?_⟩
  change wick o.a t.2 • _ = heat o Y a t
  by_cases n : heat o Y a t = 0
  · rw [n, smul_zero]
  rw [(wick.before h.shed (fun p => c (h.toBedrock.hum_chop u.legal.wave n p))).1, one_smul]

private theorem strike_command (u : Fits o age Y) (m : Mild o Y) {p} (v : Bill o p) :
    Command o age (0, p + wickage o Y) where
  met := v.cmd.met
  symm := v.cmd.symm
  wave := h.wall.wave_add v.cmd.wave (h.wickage_wave u)
  price := ⟨.zero, (v.price.add (h.wickage_price m)).mono (by eprice [b.yr.pos])⟩

def Reality (p : Packet b.page) := ∀ a z i j, star (p a z i j) = p a z i j

omit h in
private theorem real_crop (f) {p : Packet b.page} (u : Reality p) :
    Reality (crop f p) := by
  intro a z i j
  change star (f z.2 • p a z i j) = _
  rw [star_smul, star_trivial, u]
  rfl

omit h in
private theorem real_sub {p q : Packet b.page} (u : Reality p) (v : Reality q) :
    Reality (p-q) := by
  intro a z i j
  change star (p a z i j - _) = _
  rw [star_sub, u, v]
  rfl

private theorem strike_moving (u : Fits o age Y) {p} (v : Bill o p) :
    OnBeat b (0, p + wickage o Y) :=
  let k := h.toBedrock.hum_moving u.legal.wave u.moving.2
  ⟨v.moving.1, fun _ _ _ e => Rotate.AdditiveMatch.add (v.moving.2 e)
    (Rotate.AdditiveMatch.sub (h.mask.toLid.moving k e) (k e))⟩

private theorem strike_real (u : Fits o age Y) {p} (v : Bill o p) :
    Whole b (0, p + wickage o Y) := by
  have k := h.toBedrock.hum_real u.legal.wave u.real.2
  have r : Reality (wickage o Y) := real_sub (real_crop _ k) k
  refine ⟨v.real.1, fun _ _ _ _ => (star_add ..).trans ?_⟩
  exact congrArg₂ (·+·) (v.real.2 ..) (r ..)

/-! ## Smoke readings -/

private theorem smoke_has (u : Fits o age Y) (v : Fits o age Y') :
    (o.hearth age).Has (smoke o Y Y') :=
  h.wall.has_sub (h.wall.hot v.legal .full).F (h.mask.has (h.wall.hot u.legal .full).F)

omit h in
private theorem smoke_mode (a k X) :
    Clock.mode (smoke o Y Y' a) k X =
      Clock.mode ((out o .full Y').F a) k X -
        wick o.a X • Clock.mode ((out o .full Y).F a) k X := by
  rw [smoke, Pi.sub_apply, Clock.mode_sub, Pi.sub_apply, Pi.sub_apply, mode_crop]
  rfl

private theorem earlier (f : Blaze o z Y₀ Y Y' F) (a k X) (p : ¬ UpTo (-0.06) (o.a.cartDay X)) :
    Clock.mode (smoke o Y Y' a) k X = 0 := by
  obtain ⟨w, c⟩ := wick.before h.shed p
  rw [smoke_mode, w, one_smul, sub_eq_zero]
  exact congrArg (fun u => fourierCoeffZ u k) (funext fun θ =>
    h.spot f.preview.legal f.fits.legal f.chop a (θ, X) c)

private theorem late (f : Blaze o z Y₀ Y Y' F) (a g) (i : CartInt g) (ne : g.hard ≠ 0)
    {X} (p : Past o.a X) :
    Clock.mode (smoke o Y Y' a) (enc 0 g 0) X = 0 := by
  rw [smoke_mode, wick.past h.shed p, zero_smul, sub_zero, ← h.wall.fuel_out f.fits.legal .full]
  refine h.toBedrock.late_solve (h.wall.paid f.fits.legal .full .full) ?_ _ i ne a p
  change Bearing _ (coat o .wall .full Y')
  rw [f.coat]
  exact (h.toTapes.active f.fire).add fun _ _ i n p => (h.ash_guard i n p).elim

private theorem smoke_signal (f : Blaze o z Y₀ Y Y' F) :
    Signal o (smoke o Y Y') where
  has := h.smoke_has f.preview f.fits
  moving := fun _ _ _ e => Rotate.AdditiveMatch.sub ((h.law f.fits).1 e)
    (h.mask.toLid.moving (h.law f.preview).1 e)
  real := real_sub (h.law f.fits).2 (real_crop _ (h.law f.preview).2)
  time i ne n := ⟨of_not_not fun p => n (h.earlier f _ _ _ p),
    of_not_not fun p => n (h.late f _ _ i ne p)⟩

private theorem smoke_price (f : Blaze o z Y₀ Y Y' F) (g) (i : CartInt g)
    (ne : g.hard ≠ 0) (a) :
    Price (rate b 233.7) (Clock.mode ((out o .full Y').F a) (enc 0 g 0) -
      Clock.mode (smoke o Y Y' a) (enc 0 g 0)) := by
  intro X
  rw [Pi.sub_apply, smoke_mode, sub_sub_cancel]
  simpa only [zero_add] using (h.mask.price X).smul (f.mild.hard g i ne a X)

/-! ## Dawn -/

private theorem ash_widen (u : Fits o age Y) :
    (o.hearth dawn).Wave (ash o Y) :=
  ⟨h.widens.step (h.ash_wave u).has (fun _ _ i n p => (h.ash_guard i n p).elim),
    (h.ash_wave u).mean, (h.ash_wave u).sliced⟩

/-- Widen by going back to fuel. We needn't widen the wave directly,
since it is also the output of that fuel at dawn. -/
private theorem dawn_legal (f : Blaze o z Y₀ Y Y' F) :
    Legal o dawn Y' := by
  have v := f.fits.legal
  have met : (o.hearth dawn).Met Y'.1 :=
    h.widens.step v.met (inert_bears (fun _ _ => rfl) Y'.1)
  have w : (o.hearth dawn).Wave (coat o .wall .full Y') :=
    f.coat.symm ▸ h.widens.forge.wave_add (h.widens.launch f.fire.toFire) (h.ash_widen f.preview)
  have cp := h.wall.paid v .full .full
  have p : (o.hearth dawn).Paid (o.rig.furnace .wall) .full (clad o .wall .full Y') :=
    ⟨⟨met, cp.metric.2⟩, w, cp.price⟩
  have t := ((h.widens.forge.lit _).ticket p).graded.y
  rw [h.wall.fuel_out v] at t
  exact ⟨met, v.symm, v.price, t, v.cash⟩

private theorem dawn_valid (f : Blaze o z Y₀ Y Y' F)
    (clear : Heard o (strong z) (out o .full Y).F (out o .full Y').F) :
    Valid o z Y₀ dawn Y' :=
  { f.hit clear with toLegal := h.dawn_legal f }

/-! ## The second edit -/

theorem strike (u : Bank o z Y₀ Y F) (f : Timely o F')
    (v : Bill o (pile o F' - pile o F))
    (w : Within (chopLot o.a) (0, pile o F' - pile o F)) :
    Blaze o z Y₀ Y (burn o Y (pile o F' - pile o F)) F' := by
  have m := h.mild u
  have cmd := h.strike_command u.fits m v
  have cw : Within (chopLot o.a) (0, pile o F' - pile o F + wickage o Y) := by
    simpa only [Prod.mk_add_mk, add_zero] using w.add (h.wickage_chop u.fits)
  have lot := cw.mono h.session.chop_entry
  obtain ⟨k, e, p⟩ := h.edit h.lab.wall u.fits cmd (h.strike_moving u.fits v)
    (h.strike_real u.fits v) (v.price.add (h.wickage_price m)) lot
  refine ⟨h.trans u.change e, u.fits, k, m, f, h.lab.wall.support u.fits.legal cmd (chop _) cw, ?_, ?_⟩
  · rw [burn, p, h.coat_wall u, wickage]
    abel
  refine h.lab.hear u.valid u.checked cmd (lot.mono h.border_jamb)
    ⟨_, v.clean, v.cmd.wave, fun a => ?_⟩
  dsimp only [Pi.add_apply]
  rw [add_sub_cancel_left]
  exact h.wickage_banked u.fits a

/-! ## Regularity -/

section
variable [ArcTheory] {Y Y' : K → Page b} {p : K → Packet b.page}
  (u : ∀ t ∈ delta, Fits o age (Y t)) (y : Arc Y)
include u y

private theorem smoke_arc (v : ∀ t ∈ delta, Fits o age (Y' t)) (y' : Arc Y') :
    Arc (fun t => smoke o (Y t) (Y' t)) :=
  have a := h.wall.arc_out (fun t ht => (u t ht).legal) y .full
  have b := h.wall.arc_out (fun t ht => (v t ht).legal) y' .full
  fun x w => (b.F x w).sub ((Arc.const _).smul (a.F x w))

private theorem wickage_arc : Arc (fun t => wickage o (Y t)) := by
  have a := h.toBedrock.hum_arc (fun t ht => (u t ht).legal.wave)
    (fun t ht => (u t ht).legal.cash) y.2
  exact fun x w => ((Arc.const _).smul (a x w)).sub (a x w)

private theorem kindle_arc (v : ∀ t ∈ delta, Bill o (p t)) (a : Arc p) :
    Arc (fun t => kindle o (Y t) (p t)) :=
  (h.lab.full rfl).arc .full .full (fun t ht => (u t ht).legal)
    (fun t ht => (v t ht).cmd) y ⟨fun _ _ => .const _, a⟩

private theorem burn_arc (m : ∀ t ∈ delta, Mild o (Y t)) (v : ∀ t ∈ delta, Bill o (p t)) (a : Arc p) :
    Arc (fun t => burn o (Y t) (p t)) :=
  h.lab.wall.arc .full .full (fun t ht => (u t ht).legal)
    (fun t ht => h.strike_command (u t ht) (m t ht) (v t ht)) y
    ⟨fun _ _ => .const _, fun x w => (a x w).add (h.wickage_arc u y x w)⟩

end

end Crate

end

/-!
# Steering the burner

F.D10. Through the wipe we have *two* goals:

* a bill for pure G modes (we must clear a through test);
* and a bill for effective optics.

The claims about price improvements are on these two readings.
They form a pair, treated together in a small-gain steering problem.
Even the analytic estimate is needed only *jointly with* our
eligibility conditions.

The outcome is the entry to Day One.
-/

open ZoomCalc Place Engine Engine.Kiln Engine.Microwave Step
open G.Head G.Lyre

variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Socket]
  {b : Book} (o : Office b)

/-! ## The firing sequence -/

section
variable (T : Tinder o.a) (Y₀ : Page b)

/-- Prime. -/
def level (x : Bid b) :=
  kindle o Y₀ (T.prime o x)

/-- Strike. -/
def fired (x : Bid b) :=
  burn o (level o T Y₀ x) (T.strike o x)

def optics (x : Bid b) :=
  beam o .full (fired o T Y₀ x) - beam o .full Y₀

variable (σ : Skin b.page)

def sound (x : Bid b) :=
  hear o.toJar σ (smoke o (level o T Y₀ x) (fired o T Y₀ x))

/-- Return map. -/
def offer (x : Bid b) : Bid b :=
  (propose o.a 0 x.1 (optics o T Y₀ x), x.2 - sound o T Y₀ σ x)

end

/-- The interfaces used at the steering stage. -/
structure Equipped (z : Slip) (s : Flame o.a) (T : Tinder o.a)
    (Y₀ : Page b) (σ : Skin b.page) : Prop where
  burner : Crate o z
  stock : Stock o s σ T
  buyer : Buyer o σ
  register : Register o s
  bank : Bank o z Y₀ Y₀ T.bank
  pay {Y Y' F} : Blaze o z Y₀ Y Y' F →
    Report o T.bank (warmth b) (out o .full Y₀) ∧
    Report o F (warmth b) (out o .full Y')

/-- Step size. -/
abbrev margin (b : Book) := b.i 7

abbrev target (b : Book) (z : Slip) :=
  max (9.62 * z.year.P 2) (strong z + rate b 219)

section

variable (b)

omit [E.Size] [Socket]

private theorem earning_room :
    fee b + margin b ≤ fee b + b.i 8 ∧
    fee b + b.i 8 ≤ fee b + b.i 10 ∧
    fee b + b.i 10 ≤ warmth b - rate b 219 ∧
    fee b + margin b ≤ warmth b ∧
    warmth b ≤ rate b 233.7 := by
  eprice [b.yr.pos]

private theorem earning_room₁ : fee b + margin b ≤ fee b + b.i 10 :=
  (earning_room b).1.trans (earning_room b).2.1

private theorem earning_room₂ : fee b + margin b ≤ warmth b - rate b 219 :=
  (earning_room₁ b).trans (earning_room b).2.2.1

end

omit [Request] [Design] [Forecast] [E.Size] [Socket] in
/-- A window ticket is a pointwise reading of the input field. -/
private theorem ticket_eq (w : Axis.Window) (z) {f g} (h : f (w.chart z) = g (w.chart z)) :
    Assay.ticket w z f = Assay.ticket w z g := by
  unfold Assay.ticket Axis.Window.F
  rw [h]

variable {o} {z : Slip} {s : Flame o.a} {T : Tinder o.a}
  {Y₀ : Page b} {σ : Skin b.page}

-- Common engine assumptions for our internal lemmas as in Crate.

set_option linter.unusedSectionVars false
variable [VentTheory] [Axis.Theory] [GraftTheory] [AfterTheory] [RawTheory] [BoilerTheory]
  [FourierTheory] [IntegrationTheory] [ClockTheory] [Wire]

variable [ElemTheory] [Geo.PostTheory]

namespace Equipped
variable (h : Equipped o z s T Y₀ σ) {x : Bid b}
include h

private theorem shed : Shelter o.a := h.burner.shed

private theorem level_bank (hx : Tender o x) : Bank o z Y₀ (level o T Y₀ x) (T.preview x) :=
  let r := h.stock.fill hx
  h.burner.prime h.bank r.preview r.cool r.first

private theorem blaze (hx : Tender o x) :
    Blaze o z Y₀ (level o T Y₀ x) (fired o T Y₀ x) (T.post x) :=
  let r := h.stock.fill hx
  h.burner.strike (h.level_bank hx) r.post r.second r.chop

private theorem due (hx : Tender o x) : Due o.a 0 (optics o T Y₀ x) :=
  let f := h.blaze hx
  h.register.due f.fits h.bank.fits f.change.within

private theorem sound_valid (hx : Tender o x) : Rx.Valid o.toJar (sound o T Y₀ σ x) :=
  h.buyer.hears (h.burner.smoke_signal (h.blaze hx))

/-! ## Price improvement -/

/-- Neither price requires that either bill has already been cleared.
In particular, we can read the earned optics at a page that hasn't
yet validated at the G modes. -/
private theorem optics_gain (hx : Tender o x) (v p) (w : Walk b p) :
    Price (fee b + margin b) (optics o T Y₀ x v p - x.1 v p) := by
  obtain ⟨g, f⟩ := h.pay (h.blaze hx)
  have gp : Price (fee b + margin b) (beam o .full Y₀ v p) := by
    rw [← sub_add_cancel (beam o .full Y₀ v p) (bill o T.bank v p)]
    exact ((g.bill v p w).mono (earning_room b).2.2.2.1).add
      ((h.stock.idle v p w).mono (earning_room b).1)
  rw [optics, Pi.sub_apply, Pi.sub_apply, sub_right_comm]
  exact (((f.bill v p w).mono (earning_room b).2.2.2.1).sub_trans
    (((h.stock.fill hx).bid v p w).mono (earning_room b).1)).sub gp

private theorem sound_gain (hx : Tender o x) :
    Price (fee b + margin b) (sound o T Y₀ σ x - x.2) := by
  have k := h.blaze hx
  apply Price.sub_trans _ ((h.stock.fill hx).hard.mono (earning_room₁ b))
  refine (h.buyer.price ?_).mono (earning_room₂ b)
  intro g i ne a
  exact ((h.burner.smoke_price k g i ne a).sub_symm.mono (earning_room b).2.2.2.2).sub_trans
    ((h.pay k).2.hard g i ne a)

private theorem maps (hx : Tender o x) :
    Steering.Ready (shape o) (fee b + margin b) (offer o T Y₀ σ x) where
  shape := ⟨hx.shape.1.propose_coupon h.shed (h.due hx), hx.shape.2.sub (h.sound_valid hx)⟩
  price := ⟨hx.shape.1.propose_price h.shed (h.due hx)
    (fun v p c => (h.optics_gain hx v p ((c.full h.shed).walk h.shed)).sub_symm),
    (h.sound_gain hx).sub_symm⟩

/-! ## Lines of bids -/

section
variable [ArcTheory] {y : Bid b} (hx : Tender o x) (hy : Tender o y)
include hx hy

private theorem level_arc :
    Arc (fun t : K => level o T Y₀ (x + t • y)) :=
  h.burner.kindle_arc (fun _ _ => h.bank.fits)
    ⟨fun _ _ => .const _, fun _ _ => .const _⟩
    (fun _ i => (h.stock.fill (hx.line hy i)).first) (h.stock.line x y).1

private theorem fired_arc :
    Arc (fun t : K => fired o T Y₀ (x + t • y)) :=
  h.burner.burn_arc (fun _ i => (h.blaze (hx.line hy i)).preview)
    (h.level_arc hx hy)
    (fun _ i => (h.blaze (hx.line hy i)).mild)
    (fun _ i => (h.stock.fill (hx.line hy i)).second) (h.stock.line x y).2

private theorem optics_arc (v p) (c : Scope o.a (base o.a 0) p) :
    Arc (fun t : K => optics o T Y₀ (x + t • y) v p) :=
  (h.register.arc (fun _ i => (h.blaze (hx.line hy i)).fits)
    (h.fired_arc hx hy) v p (c.down (h.shed.floor_base 0).lt.le)).sub (.const _)

private theorem sound_arc :
    Arc (fun t : K => sound o T Y₀ σ (x + t • y)) := by
  refine arc_hear _ _ (h.burner.smoke_arc (fun _ i => (h.blaze (hx.line hy i)).preview)
    (h.level_arc hx hy) (fun _ i => (h.blaze (hx.line hy i)).fits)
    (h.fired_arc hx hy)) ?_
  intro t i a
  have f := h.blaze (hx.line hy i)
  exact (Bedrock.has_matrix (h.burner.smoke_signal f).has).regular.width.lifts.comp
    ((LiftsOn.const a).pair .id) (fun _ _ => trivial)

private theorem line : Arc (fun t : K => offer o T Y₀ σ (x + t • y)) :=
  ⟨propose_arc h.shed (fun _ _ => .line _ _) (h.optics_arc hx hy),
    fun a b c d e f g => (Arc.line _ _).sub (h.sound_arc hx hy a b c d e f g)⟩

end

private theorem gain [ArcTheory] : Steering.Gain (shape o) (fee b) (margin b) (offer o T Y₀ σ) where
  add_sloped := shape_line
  line := h.line
  maps := h.maps

/-! ## Cleared -/

section Fix

variable (hx : Tender o x)
  (p : Price (target b z) (x - offer o T Y₀ σ x))
include hx p

private theorem saved (v k) (w : Scope o.a (bonus o.a 1) k) :
    Price (9.62 * z.year.P 2) (optics o T Y₀ x v k) :=
  (h.due hx).award h.shed (F := x.1) (p.1.mono (le_max_left _ _)) v k
    (by rw [endline, Fin.val_zero, ite_eq_right (Rung.steps_pos b.page).ne]; exact w)

private theorem heard :
    Heard o (strong z)
      (out o .full (level o T Y₀ x)).F (out o .full (fired o T Y₀ x)).F := by
  have paid : Price (strong z + rate b 219) (sound o T Y₀ σ x) := by
    have a := p.2.mono (le_max_right _ _)
    rwa [offer, Prod.snd_sub, sub_sub_cancel] at a
  intro a k hk w hw d hd _ held
  have v := h.buyer.assay (h.burner.smoke_signal (h.blaze hx)) paid a hk hw hd trivial held
  rw [add_sub_cancel_right] at v
  refine ⟨algebraMap K KC (wick o.a (w.chart d)), (h.burner.mask.price _).ofK, ?_⟩
  rwa [algebraMap_smul, ticket_eq w d (Crate.smoke_mode a k (w.chart d)).symm]

omit p in
private theorem fresh : Fresh o s (peg _) (fired o T Y₀ x) (advance o x) := by
  have f := h.blaze hx
  have g : ClearDay (coat o .wall .full (fired o T Y₀ x)
      - (reserve o s + paint o s (peg _) (advance o x))) := by
    rw [f.coat, add_sub_right_comm, ← sub_sub]
    exact Bearing.add (h.stock.fill hx).clear (h.burner.ash_clear f.preview)
  intro _ _ i j t
  by_contra n
  have k := g i n j
  rw [k] at t
  exact Nat.not_succ_le_zero _ t

private theorem entry : Entry z o s Y₀ (fired o T Y₀ x) (advance o x) := by
  have f := h.blaze hx
  refine {
    valid := h.burner.dawn_valid f (h.heard hx p)
    moving := f.fits.moving
    real := f.fits.real
    within := f.change.within.mono ?_
    saved := h.saved hx p
    ready := (hx.shape.1.roll_ready h.shed (D := peg _) rfl).widens (f_pos b) ?_
    price := (roll_price h.shed hx.price.1).mono ?_
    short := fun n => hx.shape.1.roll_short h.shed n
    fresh := h.fresh hx
    extra := f.change.price.mono (by eprice [b.yr.pos]) }
  · intro X hx
    simpa only [Set.mem_ofPred, peg_val, Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_one] using
      lot_admit (a := o.a) 0 hx
  · rw [peg_val]
    change (0.6:ℝ) ≤ _
    norm_num
  · rw [peg_val]
    exact (ask_first b).trans (by rw [cut_leaf]; eprice [b.yr.pos])

end Fix

theorem steer [ArcTheory] : ∃ Y F, Entry z o s Y₀ Y F := by
  obtain ⟨x, hx, _, p⟩ := h.gain.steer (extra := fun _ => True) (by eprice [b.yr.pos])
    ⟨0, Tender.zero, trivial⟩ (fun _ _ _ => trivial) (target b z)
  exact ⟨_, _, h.entry hx p⟩

end Equipped

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre
