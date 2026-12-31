module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.CollierHours
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.CollierFulcrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse.Whoso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticBlitBeaker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Fireworks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticBlitCoach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat

/-!
# Collier: hours in a mine

Here we work at the level of transactions. From the stock and
codec laws on the one hand and response-level properties on the
other (`Drill`, `Sweep`, collectively with the other hypotheses in
`Mine`), we prove the market hours. We also prepare the hidden-tag
application.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Collier

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open ZoomCalc Ultra
open Place Aurora

/-!
## Market hours: the easy laws

Here we prove the linearity, summation, family liftability and pricing
claims of `Hours`. At this level we work just from the stock and latch laws
and the analogous properties of the resolved response itself
(characterized here by `Drill`). No scans.

In particular we never need to *assume* that the launch integrated in
one slot is itself a tender. This makes the summation rule as close to
the finite-dimensional one as possible.
-/

section
variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}

open Kiln.Fuse Aurora.Fuse Trade Finset
open scoped ZoomCalc.Tablet

/-! ### Conditions on a market

We work with any captain. For transaction directions we can then keep
the stronger predicate of freshness, ensuring all needed cabin output
via `Observation`. -/

variable (o : Office b) (n : Node b.page)

abbrev Metal := Chalet o (day n) (.fresh n.date.val)
abbrev mine := packet b.page (Metal o n)

/-- Response properties needed for the easy part of Hours. -/
structure Drill : Prop where
  slot {u} : Captain o (day n) u →
    ∀ {σ : Type} [Finite σ] [DecidableEq σ] {v : σ → Packet b.page}
      {I : Finset σ} {k},
    k ∈ I → (∀ i, i ≠ k → Metal o n (v i)) →
    Line (mine o n) (lodging o n)
      (fun x => jet o.rig u (Function.update v k x) I)
  depends {σ : Type} [Finite σ] {v v' : σ → Packet b.page} {I} (u) :
    (∀ i ∈ I, v i = v' i) → jet o.rig u v I = jet o.rig u v' I
  digs {u s} : Captain o (day n) u → Admitted o.toJar n s → ∀ t i,
    Line (launch b n.date.val) (mine o n) (play o u n s t i)
  lifts {u} : Captain o (day n) u →
    ∀ (T : Tablet) {σ : Type} [Finite σ] {v : T → σ → Packet b.page},
    (∀ y i, Metal o n (v y i)) → (∀ i, LiftsPacket (fun y => v y i)) →
    ∀ I, LiftsPacket (fun y => jet o.rig u (v y) I)
  digs_lift {u} : Captain o (day n) u →
    ∀ (T : Tablet) {s : T → Session o.a} {t : T → Tags b} {f : T → Spark},
    (∀ y, Admitted o.toJar n (s y)) → Lifts s → Lifts t →
    (∀ y, Tender b n.date.val (f y)) → Lifts (Function.uncurry f) →
    ∀ i, LiftsPacket (fun y => play o u n (s y) (t y) i (f y))
  price {u u' r} : Captain o (day n) u → Captain o (day n) u' → Price r (u - u') →
    ∀ {σ : Type} [Finite σ] {v v' : σ → Packet b.page} (p : σ → ℝ),
    (∀ i, Metal o n (v i)) → (∀ i, Metal o n (v' i)) →
    (∀ i, Ample (p i) r (v i) (v' i)) →
    ∀ I : Finset σ, Ample ((∑ i ∈ I, p i) - (#I + 1) * b.f) r
      (jet o.rig u v I) (jet o.rig u' v' I)
  digs_price {u u' r} : Captain o (day n) u → Captain o (day n) u' → Price r (u - u') →
    ∀ {s f}, Admitted o.toJar n s → Tender b n.date.val f → Price 0 f →
    ∀ t i, Ample (0 - 6 * b.f) r (play o u n s t i f) (play o u' n s t i f)

/-- A day of business. -/
structure Market : Prop extends Drill o n where
  stock : Stock o
  clasp : Clasp o
  pos : 0 < n.date.val
  fee : handle o ≤ b.f

variable {o n} {u u' : Packet b.page} {s : Session o.a} {t : Tags b}
variable (M : Market o n)
  (cap : Captain o (day n) u) (a : Admitted o.toJar n s)

omit [Socket] in
theorem fee_easy (width : o.wide = b.d * c 13.55) : handle o ≤ b.f := by
  rw [handle, width]
  eprice [b.yr.pos]

namespace Market

include M

theorem tier : Tier b (day n) := by
  have h := Nat.lt_succ_iff.mp n.date.isLt
  exact ⟨Age.wage_valid M.pos h _, M.pos, h⟩

theorem latch : Latch o (day n) := M.clasp.latch M.tier.valid (by rfl)

include cap in
theorem dig {σ : Type} [Finite σ] {v : σ → Packet b.page} {I : Finset σ}
    (hv : ∀ i, Metal o n (v i)) (hI : I.Nonempty) :
    Cabin o (day n) (jet o.rig u v I) := by
  have h := (M.stock.observation I M.tier ⟨cap, hv⟩).cabin
  rwa [photo, ite_eq_left hI] at h

include a

theorem file (t i) : File o (s.pod n) (n.ray i) (owed o n s t i).x :=
  M.clasp.file (M.stock.license a).right ((M.stock.license a).title t i)

theorem laid (t i) {d} (h : Draft o.toJar n s d) : Metal o n (lay o n s t i d) :=
  (M.stock.lay t i a h).chalet

include cap

theorem wages (t) : Wages o n s t u := M.stock.wages t a cap

theorem plays (t i) {f} (h : Tender b n.date.val f) :
    Metal o n (play o u n s t i f) :=
  ((M.wages cap a t).play i h).chalet

theorem dug (t e) {f} (h : ∀ i, Tender b n.date.val (f i)) (i) :
    Metal o n (wSeeds o u n s t e f i) :=
  M.plays cap a t _ (h _)

theorem both (t i) {d f} (hd : Draft o.toJar n s d) (hf : Tender b n.date.val f) :
    ∀ k, Metal o n (kSeeds o u n s t i d f k)
  | true => M.laid a t i hd
  | false => M.plays cap a t i hf

end Market

/-! ### Linear bookkeeping -/

section
omit [Request] [Design] [Forecast] [Size] [Socket]
variable {A B C : Type} [Add A] [Add B] [Add C] [SMul KC A] [SMul KC B] [SMul KC C]

/-- A map with the preservation properties needed to compose `Line`s. -/
private structure Clerk (X : Desk A) (Y : Desk B) (f : A → B) : Prop
    extends Line X Y f where
  legal {x} : X.legal x → Y.legal (f x)
  queue (T : Tablet) {x : T → A} : (∀ i, X.legal (x i)) → X.queue T x →
    Y.queue T (fun i => f (x i))

variable {X : Desk A} {Y : Desk B} {Z : Desk C} {f : A → B} {g : B → C}

private theorem Line.after (L : Line Y Z g) (F : Clerk X Y f) : Line X Z (fun x => g (f x)) where
  add hx hy := by rw [F.add hx hy, L.add (F.legal hx) (F.legal hy)]
  smul hx c := by rw [F.smul hx, L.smul (F.legal hx)]
  tab T _ hx l := by rw [F.tab T hx l, L.tab T (fun i => F.legal (hx i)) (F.queue T hx l)]

private theorem Clerk.then_do (F : Clerk X Y f) (G : Clerk Y Z g) :
    Clerk X Z (fun x => g (f x)) where
  toLine := G.toLine.after F
  legal hx := G.legal (F.legal hx)
  queue T _ hx l := G.queue T (fun i => F.legal (hx i)) (F.queue T hx l)

end

private theorem stop_clerk {f} (p : Stop o (day n) f) (l : IsLinearMap KC f) :
    Clerk (lodging o n) (lodging o n) f where
  legal hx := p.closed hx
  queue _ _ hx lx := p.lift hx lx
  add _ _ := l.map_add ..
  smul _ _ := l.map_smul ..
  tab _ _ hx lx := p.tab hx lx

include M in
private theorem Market.staff (k) :
    Clerk (lodging o n) (lodging o n) (due o k) :=
  ((stop_clerk M.latch.pay_law (linear_pay _)).then_do
    (stop_clerk M.latch.off_law (linear_off _))).then_do
      (stop_clerk (M.latch.keep_law k) (linear_keep _))

include M in
private theorem Market.teller (s : Session o.a) (t i) :
    Line (lodging o n) (debt o n s) (redeem o n s t i) := by
  let f := readTT o (s.pod n) (n.ray i) (owed o n s t i).x
  have l : IsLinearMap KC f := linear_readTT ..
  have L : Line (lodging o n) (debt o n s) f :=
    ⟨fun _ _ => l.map_add .., fun _ _ => l.map_smul ..,
      fun _ _ h l => funext (M.latch.readTT_tab h l _ _ _)⟩
  exact L.after (M.staff _)

theorem const_lift {e v} (hv : Cabin o e v) (T : Tablet) :
    LiftsPacket (fun _ : T => v) :=
  .matrix fun i j => (hv.has i j).1.regular.width.lifts.comp (.snd .id) (Set.mapsTo_univ ..)

include M cap in
private theorem Market.jetter {σ : Type} [Finite σ] [DecidableEq σ]
    {v : σ → Packet b.page} {I : Finset σ} {k}
    (hk : k ∈ I) (hv : ∀ i, i ≠ k → Metal o n (v i)) :
    Clerk (mine o n) (lodging o n)
      (fun x => jet o.rig u (Function.update v k x) I) := by
  have met (x) (hx : Metal o n x) (i) : Metal o n (Function.update v k x i) := by
    by_cases h : i = k
    · rwa [h, Function.update_self]
    rw [Function.update_of_ne h]; exact hv _ h
  refine ⟨M.slot cap hk hv, fun hx => M.dig cap (met _ hx) ⟨k, hk⟩, ?_⟩
  intro T x hx l
  refine M.lifts cap T (fun y => met _ (hx y)) (fun i => ?_) I
  by_cases h : i = k
  · simp only [h, Function.update_self]; exact l
  simp only [Function.update_of_ne h]; exact const_lift (hv i h).cabin T

/-! ### Looped tags -/

omit [Size] [Socket] in
theorem key_lift {a : Atlas b} (T : Tablet) {s : T → Session a} {t : T → Tags b}
    (hs : Lifts s) (ht : Lifts t) (i : Leg n.kind) :
    Lifts (fun y => key n (s y) (t y) i) := by
  classical
  refine .pair hs.fst (.pair (.const _) (.pi fun k => ?_))
  exact .if_then_else (.const _) ((Session.lifts_pay _ hs ht).apply k) (.const _)

namespace Market

section
variable (T : Tablet) {s : T → Session o.a} {t : T → Tags b}
  (ha : ∀ y, Admitted o.toJar n (s y))
  (hs : Lifts s) (ht : Lifts t)
include M ha hs

private theorem loop : Looped o (fun y => (s y).pod n) :=
  M.clasp.looped (n := n) ⟨hs.fst, Session.lifts_cash hs, fun _ => rfl,
    fun y => (M.stock.license (ha y)).right⟩

include ht

private theorem layer (i) {d : T → IOU}
    (hd : ∀ y, Draft o.toJar n (s y) (d y)) (ld : Lifts (Function.uncurry d)) :
    LiftsPacket (fun y => lay o n (s y) (t y) i (d y)) :=
  (M.loop T ha hs).rollTT_lift (fun y => (M.stock.license (ha y)).title _ _)
    (key_lift T hs ht i).snd.snd.neg hd ld

/-- Read liftably after packaging a fresh due payment. -/
private theorem encash (i) {z : T → Packet b.page} {d : T → IOU}
    (h : ∀ y, Repays o n (s y) (t y) i (z y) (d y))
    (l : LiftsPacket (fun y => due o (.fresh n.date.val) (z y))) :
    Lifts (Function.uncurry (fun y => redeem o n (s y) (t y) i (z y))) :=
  (M.loop T ha hs).readTT_lift (fun y => (M.stock.license (ha y)).title _ _)
    (key_lift T hs ht i).snd.snd.neg (fun y => (h y).packs) l

end

/-! ### Linearity of transactions

For example, in a missing-leg transaction we have a linear
launch-to-metal map, then a linear metal-to-lodging map from the
slot in question by the mixed response taken with the paying leg
omitted, producing stress at every retained label. From lodging
to debt is by the codec through `due`. -/

section
include M a

private theorem deposits (t i) :
    Clerk (debt o n s) (mine o n) (lay o n s t i) := by
  have lifts (T : Tablet) {d : T → IOU} (hd : ∀ y, Draft o.toJar n s (d y))
      (ld : Lifts (Function.uncurry d)) :=
    M.layer T (fun _ => a) (.const s) (.const t) i hd ld
  have l : IsLinearMap KC (lay o n s t i) := linear_rollTT ..
  exact {
    legal := M.laid a t i
    queue := lifts
    add := fun _ _ => l.map_add ..
    smul := fun _ _ => l.map_smul ..
    tab := fun T _ hd ld => M.latch.rollTT_tab (M.file a t i) hd (lifts T hd ld)
  }

include cap

private theorem launches (t i) :
    Clerk (launch b n.date.val) (mine o n) (play o u n s t i) where
  toLine := M.digs cap a t i
  legal := M.plays cap a t i
  queue T _ h l := M.digs_lift cap T (fun _ => a) (.const s) (.const t) h l i

private theorem at_w (t e) {f : Part → Spark} (h : ∀ i, Tender b n.date.val (f i))
    {k I} (hk : k ∈ I) :
    Clerk (launch b n.date.val) (lodging o n)
      (fun x => jet o.rig u (wSeeds o u n s t e (Function.update f k x)) I) := by
  have update (x) : wSeeds o u n s t e (Function.update f k x) =
      Function.update (wSeeds o u n s t e f) k (play o u n s t (dims.hit e k) x) := by
    funext i
    unfold wSeeds
    by_cases e : i = k
    · rw [e, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne e, Function.update_of_ne e]
  simp only [update]
  exact (M.launches cap a t _).then_do
    (M.jetter cap hk (fun i _ => M.dug cap a t e h i))

theorem roster (t) : Roster o u n s t where
  ws e _ h k := ((M.at_w cap a t e h (mem_univ k)).then_do (M.staff _)).toLine
  wm e _ h k _ ne := (M.teller s t (dims.hit e k)).after
    (M.at_w cap a t e h (mem_erase.mpr ⟨ne.symm, mem_univ _⟩))
  skip e _ _ _ _ k := congrArg (redeem o n s t (dims.hit e k)) (M.depends _ (by
    intro i hi
    unfold wSeeds
    rw [Function.update_of_ne (mem_erase.mp hi).1]))
  ks i d hd := by
    let v := lay o n s t i d
    have e (x) : kSeeds o u n s t i d x =
        Function.update (fun _ => v) false (play o u n s t i x) := by
      funext k; cases k <;> rfl
    unfold KS
    simp only [e]
    exact (M.staff _).toLine.after ((M.launches cap a t i).then_do
      (M.jetter cap (v := fun _ => v) (mem_univ false) (fun _ _ => M.laid a t i hd)))
  ksDebt i f hf := by
    let v := play o u n s t i f
    have e (x) : kSeeds o u n s t i x f =
        Function.update (fun _ => v) true (lay o n s t i x) := by
      funext k; cases k <;> rfl
    simp only [KS, e]
    exact (M.staff _).toLine.after ((M.deposits a t i).then_do
      (M.jetter cap (v := fun _ => v) (mem_univ true) (fun _ _ => M.plays cap a t i hf)))
  dm i := by
    have e (x : Packet b.page) :
        Function.update (fun _ => 0) () x = fun _ => x := by
      funext ⟨⟩; rw [Function.update_self]
    have h := M.jetter cap (v := fun _ => 0) (mem_univ ()) (fun _ h => (h rfl).elim)
    simp only [e] at h
    exact (M.teller s t i).after ((M.deposits a t i).then_do h)

end

/-! ### Joint lifts -/

omit [Zoom] [Forecast] [Size] [Socket] in
theorem erase_part (i : Part) : (univ.erase i).Nonempty := by
  rw [← card_pos, card_erase_of_mem (mem_univ i), card_part]
  exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) dims.big)

include M cap in
private theorem due_lift (T : Tablet) {σ : Type} [Finite σ] {v : T → σ → Packet b.page}
    (met : ∀ y i, Metal o n (v y i)) (lift : ∀ i, LiftsPacket (fun y => v y i))
    ⦃I : Finset σ⦄ (hI : I.Nonempty) (k) :
    LiftsPacket (fun y => due o k (jet o.rig u (v y) I)) :=
  (M.staff k).queue T (x := fun y => jet o.rig u (v y) I)
    (fun y => M.dig cap (met y) hI) (M.lifts cap T met lift I)

include M cap in
theorem window (T : Tablet) {s : T → Session o.a} {t : T → Tags b}
    (ha : ∀ y, Admitted o.toJar n (s y)) (hs : Lifts s) (ht : Lifts t) :
    Window o u n T s t where
  w e f h l := by
    have carry := M.due_lift cap T
      (v := fun y => wSeeds o u n (s y) (t y) e (f y))
      (fun y => M.dug cap (ha y) (t y) e (h y))
      (fun i => M.digs_lift cap T ha hs ht (fun y => h y i) (l i) (dims.hit e i))
    exact ⟨carry univ_nonempty _, fun i => M.encash T ha hs ht _
      (fun y => (M.wages cap (ha y) (t y)).WM e i (h y)) (carry (erase_part i) _)⟩
  k i d h l := by
    have layer := M.layer T ha hs ht i h l
    constructor
    · exact M.encash T ha hs ht i (fun y => (M.wages cap (ha y) (t y)).DM i (h y))
        (M.due_lift cap T (v := fun y (_ : Unit) => lay o n (s y) (t y) i (d y))
          (fun y _ => M.laid (ha y) _ _ (h y)) (fun _ => layer) univ_nonempty _)
    · intro f hf lf
      refine M.due_lift cap T (v := fun y => kSeeds o u n (s y) (t y) i (d y) (f y))
        (fun y => M.both cap (ha y) _ i (h y) (hf y)) ?_ univ_nonempty _
      rintro (_|_)
      · exact M.digs_lift cap T ha hs ht hf lf i
      · exact layer

omit [Request] [Design] [Forecast] [Size] [Socket] [Zoom] in
private theorem vac {A R B S : Type} [Reps A R] [Reps B S] [Zero B] [IsEmpty A]
    {f : A → B} : Lifts f :=
  (LiftsOn.const 0).congr (fun x => isEmptyElim x)

theorem window_vac (T : Tablet) [IsEmpty T] {s t} : Window o u n T s t where
  w _ _ _ _ := ⟨vac, fun _ => vac⟩
  k _ _ _ _ := ⟨vac, fun _ _ => vac⟩

end Market

/-! ### Prices

Each transaction chain is short: play or lay costs at most
`6 * b.f`, then we bear the resolved jet cost, then the test and
possibly reading by codec (another four handling fees).
We carry the estimates on differences right alongside those on
the transactions themselves. -/

variable {p q r : ℝ}

omit [Request] [Design] [Forecast] [Size] [Socket] [Zoom] in section

variable {A : Type} [Prices A] [Sub A] {x y : A}

theorem Ample.mono (h : Ample p r x y) (e : q ≤ p) : Ample q r x y :=
  ⟨h.left.mono e, h.right.mono e, h.gap.mono (by gcongr)⟩

theorem Ample.pi {ι : Type} {x y : ι → A} (h : ∀ i, Ample p r (x i) (y i)) :
    Ample p r x y :=
  ⟨fun i => (h i).left, fun i => (h i).right, fun i => (h i).gap⟩

end

namespace Market

omit [Size] [Socket] in
private theorem fpos (b : Book) : 0 ≤ b.f := by eprice [b.yr.pos]

omit [Size] [Socket] in
private theorem fee_room (b : Book) : (7 * dims.order + 5) * b.f ≤ b.tiny := by
  change (7 * Rung.order + 5) * b.f ≤ _
  eprice [b.yr.pos]

include M

private theorem receipt {L} (law : Stop o (day n) L) (lin : IsLinearMap KC L)
    {x y} (hx : Cabin o (day n) x) (hy : Cabin o (day n) y) (h : Ample p r x y) :
    Ample (p - handle o) r (L x) (L y) := by
  refine ⟨law.price hx h.left, law.price hy h.right, ?_⟩
  rw [← lin.map_sub, sub_add_eq_add_sub]
  exact law.price (M.latch.sub hx hy) h.gap

variable (cap' : Captain o (day n) u') (δ : Price r (u - u'))

include cap cap' δ in
private theorem due_price {σ : Type} [Finite σ] {v v' : σ → Packet b.page} (wage : σ → ℝ)
    (hx : ∀ i, Metal o n (v i)) (hy : ∀ i, Metal o n (v' i))
    (h : ∀ i, Ample (wage i - 6 * b.f) r (v i) (v' i))
    ⦃I : Finset σ⦄ (hI : I.Nonempty) (hcard : #I ≤ dims.order) (hw : (∑ i ∈ I, wage i) = q)
    (k) : Ample (q - b.tiny + b.f) r (due o k (jet o.rig u v I)) (due o k (jet o.rig u' v' I)) := by
  have x := M.dig cap hx hI
  have y := M.dig cap' hy hI
  have l := M.latch
  refine (M.receipt (l.keep_law k) (linear_keep _)
    (l.off_law.closed (l.pay_law.closed x)) (l.off_law.closed (l.pay_law.closed y))
    (M.receipt l.off_law (linear_off _) (l.pay_law.closed x) (l.pay_law.closed y)
      (M.receipt l.pay_law (linear_pay _) x y
        (M.price cap cap' δ (fun i => wage i - 6 * b.f) hx hy h I)))).mono ?_
  rw [sum_sub_distrib, hw, sum_const, nsmul_eq_mul]
  have le := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard) (fpos b)
  linarith only [le, M.fee, fee_room b]

include a

private theorem redeem_price {i x y d d'}
    (hx : Repays o n s t i x d) (hy : Repays o n s t i y d')
    (h : Ample (p + b.f) r (due o (.fresh n.date.val) x) (due o (.fresh n.date.val) y)) :
    Ample p r (redeem o n s t i x) (redeem o n s t i y) := by
  have f := M.file a t i
  have e : p ≤ p + b.f - handle o := by linarith only [M.fee]
  refine Ample.mono ⟨f.read_price hx.packs h.left, f.read_price hy.packs h.right, ?_⟩ e
  unfold redeem
  rw [← (linear_readTT ..).map_sub, sub_add_eq_add_sub]
  exact f.read_price (hx.packs.sub M.latch hy.packs) h.gap

private theorem debt_price {d} (hd : Draft o.toJar n s d) (h : Price q d) (t i) :
    Ample (q - 6 * b.f) r (lay o n s t i d) (lay o n s t i d) := by
  have e : q - 6 * b.f ≤ q - handle o := by linarith only [M.fee, fpos b]
  have g := (M.file a t i).roll_price hd h
  exact Ample.mono ⟨g, g, by rw [sub_self]; exact .zero⟩ e

include cap cap' δ

theorem scale (t) : Scale o u u' n s t r where
  w e f hf h := by
    rw [← zero_sub]
    have carry := M.due_price cap cap' δ (fun _ => 0)
      (M.dug cap a t e hf) (M.dug cap' a t e hf)
      (fun i => M.digs_price cap cap' δ a (hf i) (h i) t (dims.hit e i)) (q := 0)
    have bound (I : Finset Part) : #I ≤ dims.order :=
      (card_le_card (subset_univ I)).trans card_part.le
    exact ⟨(carry univ_nonempty (bound _) sum_const_zero _).mono (le_add_of_nonneg_right (fpos b)),
      Ample.pi fun i => M.redeem_price a ((M.wages cap a t).WM e i hf)
        ((M.wages cap' a t).WM e i hf)
        (carry (erase_part i) (bound _) sum_const_zero _)⟩
  k i q d hd h := by
    have lay := M.laid a t i hd
    have price := M.debt_price (r := r) a hd h t i
    constructor
    · exact M.redeem_price a ((M.wages cap a t).DM i hd) ((M.wages cap' a t).DM i hd)
        (M.due_price cap cap' δ (fun _ : Unit => q) (fun _ => lay) (fun _ => lay)
          (fun _ => price) univ_nonempty ((by decide : #(@univ Unit _) ≤ 40000).trans dims.big)
          (by simp) _)
    · intro f hf pf
      refine (M.due_price cap cap' δ (fun k => bif k then q else 0)
        (M.both cap a t i hd hf) (M.both cap' a t i hd hf) ?_
        univ_nonempty ((by decide : #(@univ Bool _) ≤ 40000).trans dims.big)
        (q := q) (by simp) _).mono (le_add_of_nonneg_right (fpos b))
      rintro (_|_)
      · exact M.digs_price cap cap' δ a hf pf t i
      · exact price

end Market

end

/-!
## Looking for a hidden leg

The hollow-tag annihilation trick in isolation. For any star placement
and coherent charge supported by the firing legs: if an issue at a
given leg is modulated by a moment-killing factor in the badge tag, and
under the associated integer shear the charge is slow after peeling
off this factor, it sums to zero.

We include the label calculation used to arrange *fixed* output labels
along this shear. The invariant of interest is the restriction of E-code
to the hot dates.

See F.D7.
-/

section
variable [Zoom]

open Finset
open scoped Classical

/-! ### Vanishing on a lattice by one coordinate -/

section
variable {ι : Type} [Finite ι] [DecidableEq ι]

private def patch (i : ι) (x : {j // j ≠ i} → K) (y : K) (j : ι) : K :=
  if h : j = i then y else x ⟨j, h⟩

private theorem patch_reindex (i : ι) : Cart.Reindex (Function.uncurry (patch i)) := by
  let e : Cart.Index (ι → K) ≃ Cart.Index (({j // j ≠ i} → K) × K) :=
    { toFun := fun j =>
        if h : j.1 = i then Sum.inr () else Sum.inl ⟨⟨j.1, h⟩, ()⟩
      invFun := Sum.elim (fun j => ⟨j.1.1, ()⟩) (fun _ => ⟨i, ()⟩)
      left_inv := by rintro ⟨j, _⟩; dsimp only; split <;> subst_vars <;> rfl
      right_inv := by
        rintro (⟨⟨j, h⟩, _⟩|_)
        · exact dite_eq_right h
        · exact dite_eq_left rfl }
  refine ⟨e, fun p j => ?_⟩
  change patch i p.1 p.2 j.1 =
    Cart.coord p (if h : j.1 = i then Sum.inr () else Sum.inl ⟨⟨j.1, h⟩, ()⟩)
  unfold patch
  split <;> rfl

omit [Finite ι] in
private theorem patch_update (i : ι) (x : {j // j ≠ i} → K) (y z : K) :
    Function.update (patch i x y) i z = patch i x z := by
  funext j
  by_cases h : j = i
  · subst j; simp [patch]
  simp [patch, h]

theorem grid_peel [IntegrationTheory] (i : ι) {f : (ι → K) → KM}
    (hf : IntegrableZ f gridZ)
    (h : ∀ x, CartInt x → f x ≠ 0 →
      LiftsOn (fun y => f (Function.update x i y)) gridZ.set →
      ∫ᶻ y, f (Function.update x i y) ∂gridZ = 0) :
    ∫ᶻ x, f x ∂gridZ = 0 := by
  have hp := patch_reindex i
  have h2 : IntegrableZ (fun xy => f (Function.uncurry (patch i) xy)) gridZ := by
    obtain ⟨l, r, p⟩ := integrableZ_gridZ.mp hf
    refine integrableZ_gridZ.mpr ⟨l.comp (hp.lifts.mono (Set.subset_univ _))
      (fun _ => hp.cartInt_iff.mpr), r, ?_⟩
    intro xy hi hn
    exact hp.price_iff.mp (p _ (hp.cartInt_iff.mpr hi) hn)
  rw [← gridZ_reindex hp hf, gridZ_prod h2]
  refine Eq.trans (integralZ_congr' ?_) (integralZ_zero _)
  intro x hx
  change ∫ᶻ y, f (patch i x y) ∂gridZ = 0
  by_cases hz : ∀ y, CartInt y → f (patch i x y) = 0
  · exact (integralZ_congr' (μ := gridZ) hz).trans (integralZ_zero _)
  push Not at hz
  obtain ⟨y, hy, hn⟩ := hz
  specialize h (patch i x y)
    ((hp.cartInt_iff (x := (x, y))).mpr (cartInt_prod.mpr ⟨hx, hy⟩)) hn
  simp only [patch_update] at h
  apply h
  exact (integrableZ_gridZ.mp h2).1.comp ((LiftsOn.const x).pair .id)
    (fun _ ht => cartInt_prod.mpr ⟨hx, ht⟩)

end

/-! ### Moment killing on one axis -/

structure Eclipse (r : Rail) (a : K → KC) : Prop where
  wage : r.wage = 0
  lift : LiftsOn a {y | IntK y}
  price : ∃ q, Price q a
  moment (n : ℕ) : ∫ᶻ y, a y * (y : KC) ^ n ∂gridZ = 0
  set (y) : a y ≠ 0 ↔ y ∈ r.set
  int (y) : y ∈ r.set → IntK y

open Polynomial

variable {r : Rail} {a : K → KC}

private theorem Eclipse.poly (e : Eclipse r a) (P : KC[X]) :
    ∫ᶻ y, a y * P.eval (y : KC) ∂gridZ = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q ih ik =>
    simp only [eval_add, mul_add, integralZ_add, ih, ik, zero_add]
  | monomial n c =>
    simp only [eval_monomial, mul_left_comm _ c]
    let L : KC →ₗ[K] KC := c • LinearMap.id
    change ∫ᶻ y, L (a y * (y : KC) ^ n) ∂gridZ = 0
    rw [← map_integralZ, e.moment, map_zero]

private theorem lifts_eval (U : Set K) (P : KC[X]) :
    LiftsOn (fun y : K => P.eval (y : KC)) U := by
  induction P using Polynomial.induction_on' with
  | add P Q ih ik => simp only [eval_add]; exact ih.add ik
  | monomial n c => simp only [eval_monomial]; exact (LiftsOn.const _).mul (.pow (.ofK .id) _)

/-- The actual charge is liftable; its slow part needn't
be given with any liftability. -/
theorem Eclipse.kills [IntegrationTheory] (e : Eclipse r a) {f g : K → KC}
    (lf : LiftsOn f gridZ.set) (hg : r.ok g)
    (hf : ∀ y, IntK y → f y = a y * g y) : ∫ᶻ y, f y ∂gridZ = 0 := by
  obtain ⟨p, cp⟩ := e.price
  apply zero_of_price
  intro q
  obtain ⟨P, hP⟩ := hg (q - p)
  let h (y : K) := f y - a y * P.eval (y : KC)
  have form (y : K) (hy : CartInt y) : h y = a y * (g y - P.eval (y : KC)) :=
    (congrArg (· - _) (hf y (hy ()))).trans (mul_sub ..).symm
  have lp : LiftsOn h gridZ.set :=
    lf.sub ((e.lift.mono (fun y (hy : y ∈ gridZ.set) => hy ())).mul (lifts_eval _ _))
  have price (y : K) (hy : CartInt y) : Price q (h y) := by
    rw [form y hy]
    by_cases hz : a y = 0
    · rw [hz, zero_mul]; exact .zero
    simpa using (cp y).mul (hP y ((e.set y).mp hz))
  have bound (y : K) (hy : CartInt y) (hn : h y ≠ 0) : Price 0 y := by
    rw [form y hy] at hn
    simpa only [e.wage, neg_zero] using
      r.bound ((e.set y).mp (left_ne_zero_of_mul hn))
  simpa [h, integralZ_sub, e.poly] using price_gridZ lp price bound

/-! ### Tilting a rail

Rebase at a point, possibly reversing the parameter sign. -/

structure Tilt where
  base : K
  dir : K
  sign : dir = 1 ∨ dir = -1

namespace Tilt

variable (t : Tilt) (r : Rail)

def run (x : K) := t.base + x * t.dir

def back (y : K) := (y - t.base) * t.dir

theorem run_back (y) : t.run (t.back y) = y := by
  unfold run back
  rcases t.sign with h|h <;> simp [h]

theorem back_run (x) : t.back (t.run x) = x := by
  unfold back run
  rcases t.sign with h|h <;> simp [h]

def rail (h : t.base ∈ r.set) : Rail where
  wage := r.wage
  set := {x | t.run x ∈ r.set}
  bound {x} hx := by
    have py := (r.bound hx).sub (r.bound h)
    rw [← t.back_run x]
    unfold back
    rcases t.sign with he|he
    · simpa only [he, mul_one] using py
    rw [he, mul_neg_one]; exact py.neg
  dense := by
    obtain ⟨p, hp, hq⟩ := r.dense
    refine ⟨fun i => t.back (p i), fun i => ?_, fun i j h => ?_⟩
    · change t.run (t.back (p i)) ∈ r.set
      rw [t.run_back]
      exact hp _
    simp only [back, ← sub_mul, sub_sub_sub_cancel_right]
    rcases t.sign with he|he
    · simpa [he] using hq h
    rw [he, mul_neg_one]; exact (hq h).neg

theorem back_mem {y} (h : t.base ∈ r.set) (hy : y ∈ r.set) :
    t.back y ∈ (t.rail r h).set := by
  change t.run (t.back y) ∈ r.set
  rwa [t.run_back]

theorem back_slow (h : t.base ∈ r.set) {g} (hg : (t.rail r h).ok g) :
    r.ok (fun y => g (t.back y)) := by
  intro q
  obtain ⟨P, hP⟩ := hg q
  refine ⟨P.comp ((X - C (t.base : KC)) * C (t.dir : KC)), fun y hy => ?_⟩
  simpa [eval_comp, back] using hP _ (t.back_mem r h hy)

theorem rail_int {h} (hi : ∀ y ∈ r.set, IntK y) :
    ∀ x ∈ (t.rail r h).set, IntK x := by
  intro x hx
  rw [← t.back_run x]
  apply ((hi _ hx).sub (hi _ h)).mul
  rcases t.sign with e|e
  · rw [e]; exact .one
  rw [e]; exact IntK.one.neg

end Tilt

/-! ### Cold digits

Any shear at date d only changes E-code via the dates at and beyond
it. Hence a label with cold support is fixed. -/

variable [Request] [Design] [Forecast] {b : Book} {m : Menu}

section
variable {j : ℕ} {d : Date m} (src : Dot) (h : Job m → Tag → K)

theorem slate_cold {x : Slate m K} (hj : j ≤ d.val)
    (hx : Slate.mint (Fuse.hot j) x = 0) :
    Slate.shift d src h x = x := by
  funext r
  change r.shift d src (h _) (x r) = x r
  by_cases hi : r.node ∈ Fuse.hot j
  · have e : x r = 0 := (ite_eq_left hi).symm.trans (congrFun hx r)
    rw [e, map_zero]
  change x r + r.cap _ = _
  apply add_eq_left.mpr
  funext i
  rw [Ray.cap_at]
  split
  · rename_i see
    have hne : i.1 ≠ d :=
      fun he => hi (hj.trans (he ▸ see.1))
    change (tagAt d i).elim 0 _ = 0
    rw [tagAt_ne hne]; rfl
  · rfl

theorem code_cold {x : Code m K} (hj : j ≤ d.val)
    (hx : Code.mint (Fuse.hot j) x = 0) :
    Code.shift d src h x = x := by
  rw [Code.shift_apply, slate_cold src h (x := x.1) hj (congrArg Prod.fst hx),
    slate_cold src h (x := x.2) hj (congrArg Prod.snd hx)]
  simp

end

/-- A shear amplitude on one job and one tag. -/
def tiltAt (j : Job m) (k : Tag) (t : K) (j' : Job m) (k' : Tag) : K :=
  if j' = j ∧ k' = k then t else 0

theorem foil_shift (x : Chit m K) (d : Date m) (j : Job m) (k : Tag) (t : K) :
    Chit.shift d .head (tiltAt j k t j) x =
      Function.update x (d, .foil k) (x (d, .foil k) + t * x (d, .head)) := by
  funext i
  rw [Chit.shift_apply]
  by_cases hi : i = (d, .foil k)
  · subst i
    simp [tagAt_foil, tiltAt]
  rw [Function.update_of_ne hi]
  cases e : tagAt d i with
  | none => exact add_zero _
  | some k' =>
    have h : k' ≠ k := by rintro rfl; exact hi (tagAt_some.mp e)
    simp [tiltAt, h]

/-! ### The lantern

Witnessing a coherent non-vanishing charge; tracking a hidden digit.
The batch data don't vary, only the digit vector used for focusing. -/

variable {A : Atlas b}

structure Hidden (I : Finset Part) (k : Tag) : Prop where
  badge : dims.badge k ∈ I
  missing (i) : i ∉ I → ¬ dims.sees i k

omit [Zoom] [Forecast] in
theorem find_hidden (I : Finset Part) (h : Fintype.card Part ≤ I.card + 1) :
    ∃ k, Hidden I k := by
  have hle : (univ \ I).card ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  by_cases hall : ∀ i, i ∈ I
  · exact ⟨dims.stamp, hall _, fun i h => (h (hall i)).elim⟩
  push Not at hall
  obtain ⟨u, hu⟩ := hall
  have only (i) (hi : i ∉ I) : i = u :=
    card_le_one.mp hle _ (mem_sdiff.mpr ⟨mem_univ _, hi⟩) _ (mem_sdiff.mpr ⟨mem_univ _, hu⟩)
  obtain ⟨k, hk⟩ := dims.not_sees u
  refine ⟨k, ?_, fun i hi => only i hi ▸ hk⟩
  by_contra hn
  exact hk (only _ hn ▸ dims.sees_badge k)

structure Lantern (F : Batch A) (d : Date b.page) (I : Finset Part) where
  c : A.Cell
  p : Pixel b.page
  x : Chit b.page K
  dated : (moon d p).node.Dated x
  int : CartInt x
  sign : x (d, .head) = 1 ∨ x (d, .head) = -1
  tag : Tag
  hidden : Hidden I tag
  strike (i) : i ∈ I → F.strike c (moon d p) x i ≠ 0

variable {d : Date b.page} {F : Batch A} {I : Finset Part}
variable (w : Lantern F d I)

namespace Lantern

abbrev ask := moon d w.p
abbrev job := w.ask.node.job
abbrev slot : Index b.page := (d, .foil w.tag)
abbrev raw (y : K) := Function.update w.x w.slot y
abbrev tilt : Tilt := ⟨w.x w.slot, w.x (d, .head), w.sign⟩
abbrev issue := leg w.c w.ask w.x
abbrev batch := F.focus w.c w.ask w.x
abbrev amplitude (t : K) := tiltAt w.job w.tag t
abbrev shift (t : K) := Code.shift d .head (w.amplitude t)
abbrev turnKey (t : K) := leg w.c w.ask (w.raw (w.tilt.run t))

/-- Normalized chip campaign during the shear. These are *all* the
slots, including any slot missing from the bill, firing or not. -/
def burst (t : K) : Batch A :=
  fun i => Pi.single (w.turnKey t i) (F i (w.issue i))

abbrev take (y : K) := F.focus w.c w.ask (w.raw y)

theorem raw_dated (y) : w.ask.node.Dated (w.raw y) := by
  intro i hi
  have hne : i ≠ w.slot := by rintro rfl; exact hi le_rfl
  rw [raw, Function.update_of_ne hne, w.dated i hi]

theorem raw_run (t) :
    w.raw (w.tilt.run t) = Chit.shift d .head (w.amplitude t w.job) w.x :=
  (foil_shift ..).symm

theorem turn_x [Wire] (t i) : (w.turnKey t i).x =
    (w.issue i).r.shift d .head (w.amplitude t w.job) (w.issue i).x := by
  change (w.ask.hit i).cap (w.raw _) = _
  rw [w.raw_run]
  exact (Wire.law.shift d (.inl rfl)).cap ..

private theorem turn_missing (t i) (hi : i ∉ I) :
    (w.turnKey t i).x = (w.issue i).x := by
  have no : ¬(w.ask.hit i).Sees w.slot := by
    rw [show w.slot = ((w.ask.hit i).node.date, .foil w.tag) from rfl, Ray.sees_foil]
    rw [Fuse.part_hit]
    exact w.hidden.missing i hi
  funext j
  change (w.ask.hit i).cap (w.raw _) j = (w.ask.hit i).cap w.x j
  rw [Ray.cap_at, Ray.cap_at]
  split
  · rename_i sees
    exact Function.update_of_ne (show j ≠ w.slot by rintro rfl; exact no sees) ..
  · rfl

private theorem code_missing [Wire] (t i) (hi : i ∉ I) :
    w.shift t (w.issue i).code = (w.issue i).code := by
  have hx : (w.issue i).r.shift d .head
      (w.amplitude t (w.issue i).r.node.job) (w.issue i).x = (w.issue i).x :=
    (w.turn_x t i).symm.trans (w.turn_missing t i hi)
  have s := Wire.law.shift d (.inl rfl)
  change Code.shift _ _ _ (wire _ ((w.issue i).r.put _)) = _
  rw [s.through, s.put, hx]
  rfl

abbrev total := ∑ i ∈ I, (w.issue i).code

theorem fixed_total [Wire] (invoice : ∑ i, (w.issue i).word = 0) (t) :
    w.shift t w.total = w.total := by
  have eq : ∑ i, (w.issue i).code = 0 := by
    have h := congrArg Prod.fst invoice
    rw [Prod.fst_sum] at h
    exact h
  have expr : w.total = -(∑ i ∈ Iᶜ, (w.issue i).code) := by
    unfold total
    rw [eq_neg_iff_add_eq_zero, sum_add_sum_compl]
    exact eq
  rw [expr, map_neg, map_sum]
  exact congrArg Neg.neg (sum_congr rfl fun i hi =>
    w.code_missing t i (mem_compl.mp hi))

theorem fixed_of_mint [Wire] (invoice : ∑ i, (w.issue i).word = 0)
    {l : Code b.page K} {j} (hj : j ≤ d.val)
    (eq : Code.mint (Fuse.hot j) l = ∑ i ∈ I, Code.mint (Fuse.hot j) (w.issue i).code)
    (t) : w.shift t l = l := by
  have h : w.shift t (l - w.total) = l - w.total := by
    apply code_cold _ _ hj
    rwa [total, map_sub, map_sum, sub_eq_zero]
  rwa [map_sub, w.fixed_total invoice, sub_left_inj] at h

abbrev badge := dims.badge w.tag

structure Showers (r : Rail) (a : K → KC) : Prop extends Eclipse r a where
  base : w.tilt.base ∈ r.set
  badge_eq (y) : IntK y → F.strike w.c w.ask (w.raw y) w.badge =
    a y • F.strike w.c w.ask w.x w.badge
  rest (y) : y ∈ r.set → ∀ i ≠ w.badge, F.strike w.c w.ask (w.raw y) i =
    F.strike w.c w.ask w.x i

theorem showers (hh : F.Hollow d) : ∃ r a, w.Showers r a := by
  obtain ⟨r, a, p, base, l, pa, m, s, int, bg, rest⟩ :=
    hh w.c w.p w.x w.tag w.int (w.strike _ w.hidden.badge)
  exact ⟨r, a, ⟨p, l, pa, m, s, int⟩, base, bg, rest⟩

namespace Showers
variable {w} (h : w.Showers r a)

abbrev track := w.tilt.rail r h.base

theorem active {t} (ht : t ∈ h.track.set) : a (w.tilt.run t) ≠ 0 :=
  (h.set _).mpr ht

theorem badge_kick {t} (ht : t ∈ h.track.set) :
    w.take (w.tilt.run t) w.badge = a (w.tilt.run t) • w.burst t w.badge := by
  change (Pi.single (w.turnKey t w.badge)
    (F.strike w.c w.ask (w.raw (w.tilt.run t)) w.badge) : Kick A) = _
  rw [h.badge_eq _ (h.int _ ht), Pi.single_smul]
  rfl

theorem other {t} (ht : t ∈ h.track.set) {i} (hi : i ≠ w.badge) :
    w.take (w.tilt.run t) i = w.burst t i :=
  congrArg (Pi.single (w.turnKey t i)) (h.rest _ ht i hi)

end Showers

/-- The condition to be checked by a slow charge. -/
structure Glow (G : Batch A → KM) (h : w.Showers r a) : Prop where
  turns {t} : t ∈ h.track.set →
    G (w.take (w.tilt.run t)) = a (w.tilt.run t) • G (w.burst t)
  slow (μ ν) : h.track.ok (fun t => G (w.burst t) μ ν)

theorem out [IntegrationTheory] {G : Batch A → KM} (h : w.Showers r a)
    (glow : w.Glow G h)
    (lift : LiftsOn (fun y => G (w.take y)) gridZ.set)
    (play : ∀ y, G (w.take y) ≠ 0 → F.strike w.c w.ask (w.raw y) w.badge ≠ 0) :
    ∫ᶻ y, G (w.take y) ∂gridZ = 0 := by
  ext μ ν : 1
  change (∫ᶻ y, (fun i j => G (w.take y) i j) ∂gridZ) μ ν = 0
  rw [integralZ_apply, integralZ_apply]
  refine h.toEclipse.kills ((lift.apply μ).apply ν)
    (w.tilt.back_slow r h.base (glow.slow μ ν)) ?_
  intro y hy
  by_cases ha : a y = 0
  · have hz : G (w.take y) = 0 := by
      by_contra hn
      apply play _ hn
      rw [h.badge_eq _ hy, ha, zero_smul]
    rw [ha, zero_mul, hz]
    rfl
  have eq := glow.turns (w.tilt.back_mem r h.base ((h.set _).mp ha))
  rw [w.tilt.run_back] at eq
  rw [eq]
  rfl

end Lantern

/-- Vanishing after summing all focus chips at a given cell and pixel. -/
theorem blackout [IntegrationTheory] {G : Batch A → KM} (c : A.Cell)
    (p : Pixel b.page) (hn : F.Night d) (hh : F.Hollow d)
    (many : Fintype.card Part ≤ I.card + 1)
    (glow : ∀ w : Lantern F d I, G w.batch ≠ 0 →
      ∀ {r a} (h : w.Showers r a), w.Glow G h)
    (play : ∀ x, G (F.focus c (moon d p) x) ≠ 0 →
      ∀ i ∈ I, F.strike c (moon d p) x i ≠ 0) :
    let f := fun x => if (moon d p).node.Dated x then G (F.focus c (moon d p) x) else 0
    IntegrableZ f gridZ → ∫ᶻ x, f x ∂gridZ = 0 := by
  obtain ⟨k, hk⟩ := find_hidden I many
  intro f hf
  apply grid_peel (d, .foil k) hf
  intro x hx hit l
  obtain ⟨hd, v⟩ := (by
    by_cases hd : (moon d p).node.Dated x
    · exact ⟨hd, ne_of_eq_of_ne (ite_eq_left hd).symm hit⟩
    exact (hit (ite_eq_right hd)).elim :
      (moon d p).node.Dated x ∧ G (F.focus c (moon d p) x) ≠ 0)
  have st := play _ v
  have s := (hn (st _ hk.badge)).2
  let r := (moon d p).hit (dims.badge k)
  change r.cap x (d, .head) = _ ∨ r.cap x (d, .head) = _ at s
  have hs : r.Sees (d, .head) := ⟨le_rfl, trivial⟩
  rw [Ray.cap_at, ite_eq_left hs] at s
  let w : Lantern F d I := ⟨c, p, x, hd, hx, s, k, hk, st⟩
  have eq : (fun y => f (Function.update x (d, .foil k) y)) =
      (fun y => G (w.take y)) := funext fun y => ite_eq_left (w.raw_dated y)
  rw [eq] at l ⊢
  obtain ⟨_, _, ha⟩ := w.showers hh
  exact w.out ha (glow w v ha) l (fun _ ne => play _ ne _ hk.badge)

end

/-!
## The two triggers for integer shears

F.D7. We use a fuse in two ways:

* The foil scan of a `Lantern` while arguing that a coherent
  star payment cancels.
* A tag interval while doing a transaction in the active market.

This section sets up both and relates the slot keys used at the
transaction level to the actual stem transformation in the scan.
It also records our interface to the analytic input: the response
calculus for a sweeping fuse. Finally we give some preliminary cold-
support bounds using the stock law for transactions.
-/

section
variable [Request] [Design] [Forecast] [Zoom] {b : Book}

open Trade
open scoped Classical

variable {A : Atlas b} {r : Rail} {a : K → KC}

theorem i_pos (b : Book) : 0 < b.i 2 := by eprice [b.yr.pos]

/-- Ready, at or above the fresh date; we only need rails through zero. -/
structure Tripped (f : Aurora.Fuse b.page) (j : Jar b) (e : Age) : Prop where
  ready : f.Ready (e.showing j)
  ahead : e.j ≤ f.date.val
  zero : 0 ∈ f.rail.set

/-! ### Lantern fuse -/

namespace Lantern.Showers
variable {d : Date b.page} {F : Batch A} {I : Finset Part} {w : Lantern F d I}
variable (h : w.Showers r a)

abbrev fuse : Aurora.Fuse b.page where
  rail := h.track
  job := w.job
  date := d
  tag := w.tag

theorem tripped (j : Jar b) {e : Age} (hj : e.j ≤ d.val) : Tripped h.fuse j e where
  ahead := hj
  zero := by
    change w.tilt.run 0 ∈ r.set
    simpa only [Tilt.run, zero_mul, add_zero] using h.base
  ready := {
    order := le_rfl
    ahead := e.count_bounds.2.trans (Nat.add_le_add_right hj _)
    root_cut := fun no => by cases no
    int := fun t => w.tilt.rail_int r (h := h.base) h.int t
    wage := show r.wage ≤ b.i 2 from h.wage ▸ (i_pos b).le
  }

theorem turn [Wire] (t : K) (i) : w.turnKey t i = h.fuse.stem t (w.issue i) :=
  Prod.ext rfl (Prod.ext rfl (w.turn_x t i))

end Lantern.Showers

/-! ### Tag interval -/

theorem cup_flows (b : Book) : Flows b.cup (b.i 2) := b.flows_cup (by eprice [b.yr.pos])

abbrev road (b : Book) := (cup_flows b).rail

def pickTag (b : Book) : K → b.cup.set := (cup_flows b).reindex.choose

theorem pickTag_val {t} (ht : t ∈ (road b).set) : (pickTag b t).val.val = t := by
  obtain ⟨z, rfl⟩ := (cup_flows b).exists_tag ht
  rw [pickTag, (cup_flows b).reindex.choose_spec]

theorem road_ok {g : b.cup.set → KC} :
    (road b).ok (fun t => g (pickTag b t)) ↔ Delicious g := by
  rw [(cup_flows b).bridge]
  simp only [pickTag, (cup_flows b).reindex.choose_spec]

structure Trail (b : Book) where
  tags : Tags b
  tag : Tag

namespace Trail

variable (p : Trail b)

abbrev atTag (t : K) : Tags b := Function.update p.tags p.tag (pickTag b t)

abbrev fuse (n : Node b.page) : Aurora.Fuse b.page where
  rail := road b
  job := n.job
  date := n.date
  tag := p.tag

theorem tripped (j : Jar b) (n : Node b.page) (pos : 0 < n.date.val) :
    Tripped (p.fuse n) j (Fuse.day n) where
  ahead := le_rfl
  zero := (cup_flows b).tag 0
  ready := {
    order := n.birth
    ahead := (Fuse.day n).count_bounds.2
    root_cut := fun _ => pos
    int := fun _ ht => ht.1
    wage := le_rfl
  }

variable {n : Node b.page}

theorem pay (s : Session A) {t} (ht : t ∈ (road b).set) :
    s.pay n (p.atTag t) = Chit.shift n.date .head ((p.fuse n).bump t n.job)
      (s.pay n (p.atTag 0)) := by
  change _ = Chit.shift _ _ (tiltAt n.job p.tag t n.job) _
  rw [foil_shift]
  funext i
  by_cases e : i = (n.date, .foil p.tag)
  · subst i
    simp only [Session.pay, Session.fill, atTag, Function.update_self, ite_true]
    rw [pickTag_val ht, pickTag_val (show (0 : K) ∈ (road b).set from (cup_flows b).tag 0)]
    simp
  · rw [Function.update_of_ne e]
    rcases i with ⟨d, k⟩
    simp only [Session.pay, Session.fill]
    split
    · subst d
      cases k <;> try rfl
      rename_i l
      have h : l ≠ p.tag := by rintro rfl; exact e rfl
      simp [atTag, h]
    · rfl

theorem turn_key [Wire] (s : Session A) {t} (ht : t ∈ (road b).set) (i) :
    key n s (p.atTag t) i = (p.fuse n).stem t (key n s (p.atTag 0) i) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (n.ray i).cap (s.pay n _) = _
  rw [p.pay s ht]
  exact (Wire.law.shift n.date (.inl rfl)).cap ..

theorem turn_owed [Size] [Wire] (o : Office b) (s : Session o.a) {t} (ht : t ∈ (road b).set) (i) :
    Fuse.owed o n s (p.atTag t) i = (p.fuse n).stem t (Fuse.owed o n s (p.atTag 0) i) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change -(key n s (p.atTag t) i).x = (n.ray i).shift _ _ _ (-_)
  rw [p.turn_key s ht, map_neg]
  rfl

end Trail

/-! ### The response interface

To use the two triggers, we state the compatibility property of the
mixed response on particular input profiles. We will have a
retained background (or zero) and want directions which are either:

* packet families already generated in the old ambient, or
* primary responses to elementary sparks.

See F.D7. Crucially we do not try to obtain slowness of the old
system merely from the statement about its linearization at pilot!
-/

variable [Size] [Socket]

/-- Entrywise rail test. -/
def SmoothKM (r : Rail) (x : K → KM) : Prop :=
  ∀ i j, r.ok (fun t => x t i j)

variable (o : Office b) (e : Age) (f : Aurora.Fuse b.page)

/-- Swept regularity of every occupied seating. -/
def Soot (P : K → Packet b.page) : Prop :=
  ∀ d l, CartInt l → SmoothKM f.rail
    (fun t => (e.showing o.toJar).dye d (f.shift t l) • (P t).seats d (f.shift t l))

structure Swept (P : K → Packet b.page) : Prop where
  has {t} : t ∈ f.rail.set → (o.hearth e).Has (P t)
  soot : Soot o e f P

/-- Allowed retained backgrounds. -/
def Ground (u : Packet b.page) : Prop :=
  u = 0 ∨ (e.stage = .late ∧ Captain o e u)

/-- Packet profile. -/
structure Baked (v : K → Packet b.page) : Prop where
  late : e.stage = .late
  cabin {t} : t ∈ f.rail.set → Cabin o e (v t)
  met {t} : t ∈ f.rail.set → (v t).Met (o.hearth e)
  price : ∃ q, ∀ t ∈ f.rail.set, Price q (v t)
  soot : Soot o e f v

/-- Single-spark profile, shooting along the issue keys. -/
structure Lamp (k : K → Stem o.a) (g : K → Spark) : Prop where
  orbit : ∃ k₀, ∀ t ∈ f.rail.set, k t = f.stem t k₀
  contract {t} : t ∈ f.rail.set →
    (e.showing o.toJar).Contract (Pi.single (k t) (g t))
  fresh (t) : e.j ≤ (k t).r.node.date.val
  cut : e.stage = .cut → ∀ t, (k t).r.node.kind = .star
  price : ∃ q, ∀ t ∈ f.rail.set, Price q (g t)
  slow (z i) : f.rail.ok (fun t => g t z i)

/-- Inputs at which we'll use mixed response compatibility. -/
def Candle (u : Packet b.page) (v : K → Packet b.page) : Prop :=
  Baked o e f v ∨ ∃ k g, Lamp o e f k g ∧
    v = fun t => primary o.rig e.j u (o.seed (Pi.single (k t) (g t)))

structure Sweep : Prop where
  runs {u} : Ground o e u →
    ∀ {σ : Type} [Finite σ] (v : K → σ → Packet b.page),
    (∀ i, Candle o e f u (fun t => v t i)) →
    ∀ I,
      Swept o e f (fun t => (mold o.rig (.mac none) u (v t) I).y) ∧
      Swept o e f (fun t => jet o.rig u (v t) I)

/-! ### Stock bounds for releases

Before attending to the actual fees of a moving label,
record two cold-support consequences of the transaction laws.
-/

open Kiln.Fuse Aurora.Fuse

structure Shaft : Prop where
  valid : e.Valid b
  stage : e.stage ≠ .idle
  stock : Stock o
  scene : Fuse.Scene o
  clasp : Clasp o

structure Pattern : Prop extends Shaft o e where
  tripped : Tripped f o.toJar e
  inj {t} : t ∈ f.rail.set → Function.Injective (f.shift t)
  lat {t} : t ∈ f.rail.set → ∀ {l}, CartInt l → CartInt (f.shift t l)
  toll {d l} : (e.showing o.toJar).Admits d l → (e.showing o.toJar).dye d l ≠ 0

variable {o e f}

namespace Pattern

variable (p : Pattern o e f)
include p

theorem tier (late : e.stage = .late) : Tier b e where
  valid := p.valid
  pos := p.valid.late.mp late
  last := p.tripped.ahead.trans (Nat.lt_succ_iff.mp f.date.isLt)

theorem fixed {l : Label b.page} (hcold : Code.mint (hot e.j) l.1 = 0) (t) :
    f.shift t l = l :=
  Prod.ext (code_cold _ _ p.tripped.ahead hcold) rfl

variable [Wire] {u : Packet b.page}

theorem cold (late : e.stage = .late) (cap : Captain o e u) : HasMint e.j u 0 :=
  (p.stock.base (p.tier late) cap).has_mint

theorem soot_ground (g : Ground o e u) : Soot o e f (fun _ => u) := by
  intro d l hl i j
  by_cases hc : Code.mint (hot e.j) l.1 = 0
  · simp only [p.fixed hc]
    exact Trolley.const _
  refine (Trolley.const 0).congr ?_
  intro t ht
  dsimp only
  suffices hz : u.seats d (f.shift t l) = 0 by rw [hz, smul_zero]; rfl
  rcases g with rfl|⟨late, cap⟩
  · simp
  by_contra hn
  have he := p.cold late cap (p.lat ht hl) hn
  have eq : f.shift t l = l := p.inj ht (p.fixed he t)
  rw [eq] at he
  exact hc he

end Pattern

variable (o e) {σ : Type} [Finite σ] (u : Packet b.page) (v : σ → Packet b.page)
  (I : Finset σ)

/-- Situation for reporting on resolved dues. -/
structure Crowd : Prop where
  tier : Tier b e
  cap : Captain o e u
  life (i) : Chalet o e (.fresh e.j) (v i)
  nonempty : I.Nonempty

namespace Shaft

variable {o e u v I} (s : Shaft o e) (c : Crowd o e u v I)
include s c

omit [Finite σ] in
theorem late : e.stage = .late := s.valid.late.mpr c.tier.pos

private theorem spy :
    Cabin o e (jet o.rig u v I) ∧ Alarm o e u v I (off o (pay o (jet o.rig u v I))) := by
  have h := s.stock.observation I c.tier ⟨c.cap, c.life⟩
  rw [show jet o.rig u v I = photo o u v I from (ite_eq_left c.nonempty).symm]
  exact ⟨h.cabin, h.alarm⟩

theorem cabin : Cabin o e (jet o.rig u v I) := (s.spy c).1

theorem cabin_due (k) : Cabin o e (due o k (jet o.rig u v I)) :=
  ((s.clasp.latch s.valid (s.late c)).keep_law k).closed (s.spy c).2.cabin

theorem crowds {d l} (hl : CartInt l) {k}
    (h : (due o k (jet o.rig u v I)).seats d l ≠ 0) :
    Flash o e u v I d l.1 ∧ channel l.1 ∈ k := by
  have a := (s.spy c).2
  rw [due, (s.clasp.latch s.valid (s.late c)).out_keep a.cabin k d hl] at h
  split at h
  · exact ⟨a.sees hl h, ‹_›⟩
  · contradiction

variable [Wire]

theorem cold_host : HasMint e.j (due o (.host e.j) (jet o.rig u v I)) 0 := by
  intro d l hl h
  obtain ⟨flash, k⟩ := s.crowds c hl h
  exact flash.host_mint s.scene s.valid k

theorem mint_due (k) (z : σ → Code b.page K)
    (hz : ∀ i ∈ I, HasMint e.j (v i) (z i)) :
    HasMint e.j (due o k (jet o.rig u v I)) (∑ i ∈ I, z i) := by
  intro d l hl h
  exact (s.crowds c hl h).1.mint (s.stock.base c.tier c.cap).has_mint z hz

end Shaft

end

/-!
## Rail receipts

The seat calculation for a transaction: to show slow variation on
a given row of the stress residual (with a desired phase
removed), it suffices to show slow variation of the raw TT reading
at each north-shift, including an additional negative axial phase.

D7. Here also the application when the row is itself fixed in the
sweep. Then moving-row receipts (on a pod) and the `Shine`
component of `Hours`.
-/

section
variable [Zoom] {r : Rail}

namespace SmoothKM

variable {x y : K → KM}

theorem const (x : KM) : SmoothKM r (fun _ => x) :=
  fun _ _ => Trolley.const _

theorem sub (hx : SmoothKM r x) (hy : SmoothKM r y) :
    SmoothKM r (fun t => x t - y t) :=
  fun _ _ => Wash.ok.sub (w := .car r) (hx _ _) (hy _ _)

theorem smul (hx : SmoothKM r x) (c : KC) :
    SmoothKM r (fun t => c • x t) :=
  fun _ _ => Rail.ok.mul (Trolley.const c) (hx _ _)

theorem congr (hx : SmoothKM r x) (he : ∀ t ∈ r.set, x t = y t) :
    SmoothKM r y :=
  fun i j => (hx i j).congr fun t ht => congrArg (fun A : KM => A i j) (he t ht)

theorem linear (hx : SmoothKM r x) {L : KM → KM} (lin : IsLinearMap KC L) :
    SmoothKM r (fun t => L (x t)) := by
  intro i j
  let E := (Matrix.entryLinearMap KC KC i j).comp (lin.mk' _)
  let c (m n) := E (Matrix.single m n 1)
  have decomp (A) : E A = ∑ m, ∑ n, A m n * c m n := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    simp only [map_sum, c, ← smul_eq_mul, ← map_smul, Matrix.smul_single]
    simp only [smul_eq_mul, mul_one]
  change (Wash.car r).ok (fun t => E (x t))
  simp only [decomp]
  exact Wash.ok.sum fun _ _ => Wash.ok.sum fun _ _ =>
    Wash.ok.mul (hx _ _) (.const _)

theorem integral [RailTheory] {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Local] [μ.Exhaust]
    {F : K → A → KM} (ok : ∀ x ∈ μ.set, SmoothKM r (fun t => F t x))
    (reg : ∀ t ∈ r.set, ∀ i j, IntegrableZ (fun x => F t x i j) μ) :
    SmoothKM r (fun t => integralZ μ (F t)) := by
  intro i j
  refine (RailTheory.integral (fun x hx => ok x hx i j) (fun t ht => reg t ht i j)).congr ?_
  intro t _
  exact (map_integralZ μ (F t) (Matrix.entryLinearMap K KC i j)).symm

end SmoothKM

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] {b : Book}

variable {o : Office b} {e : Age} {f : Aurora.Fuse b.page}
  {P : K → Packet b.page} {d : PixelSite} {l : Label b.page}

private theorem film {x} (h : (o.hearth e).Has x) :
    Film.Regular (e.showing o.toJar).canvas.w (fun z => x z.1 z.2) :=
  Film.Regular.matrix fun i j => (h i j).1.regular

private theorem admits {x} (h : (o.hearth e).Has x)
    (hl : CartInt l) (ne : Packet.seats x d l ≠ 0) :
    (e.showing o.toJar).Admits d l := by
  by_contra hn
  apply ne
  funext i j
  rw [Packet.seats, seat_entry]
  exact of_not_not fun nz => hn ((h i j).1.carries hl nz)

/-- Fixed-label seats are slow in ordinary (unphased) units. -/
theorem Swept.fixed (p : Pattern o e f) (sp : Swept o e f P)
    (hl : CartInt l) (fix : ∀ t ∈ f.rail.set, f.shift t l = l) (d : PixelSite) :
    SmoothKM f.rail (fun t => (P t).seats d l) := by
  let a := (e.showing o.toJar).dye d l
  refine ((sp.soot d l hl).smul a⁻¹).congr fun t ht => ?_
  rw [fix t ht]
  by_cases hz : (P t).seats d l = 0
  · rw [hz, smul_zero, smul_zero]
  exact inv_smul_smul₀ (p.toll (admits (sp.has ht) hl hz)) _

section
variable [FourierTheory] [RailTheory]

/-- From all fixed seats back to packet values. -/
theorem slow_field [IntegrationTheory] (h : ∀ t ∈ r.set, (o.hearth e).Has (P t))
    (slow : ∀ d l, CartInt l → SmoothKM r (fun t => (P t).seats d l))
    (a z) : SmoothKM r (fun t => P t a z) := by
  let d := (slots (a, z)).1
  let k := (slots (a, z)).2
  let F t l := waveZ l k • (P t).seats d l
  have int (t) (ht : t ∈ r.set) (i j) : IntegrableZ (fun l => F t l i j) gridZ := by
    have hs := (film (h t ht)).seats
    rw [integrableZ_gridZ]
    refine ⟨((LiftsOn.id.pairZ (.const k)).wave.smul (hs.lifts_grid d)).entry i j,
      _, fun l hl hn => hs.price (d := d) hl ?_⟩
    rintro (h0 : (P t).seats d l = 0)
    simp [F, h0] at hn
  refine (SmoothKM.integral (μ := gridZ) (F := F) (fun l hl => (slow d l hl).smul _) int).congr
    fun t ht => ?_
  exact (synthZ_apply _ _).symm.trans (congrFun (film (h t ht)).print_seat (a, z))

/-! ### Paying the TT reading minus its correct axial frequency -/

variable [IntegrationTheory] {word : K → Label b.page} {row : Channel b.page}

private def shiftFee (o : Office b) (d : PixelSite) (l : Label b.page) (z : K) :=
  KC.phase (- (coin o d.2.2 l.1 * z))

private def Axial (r : Rail) (o : Office b) (P : K → Packet b.page)
    (d : PixelSite) (word : K → Label b.page) : Prop :=
  ∀ z, SmoothKM r (fun t => shiftFee o d (word t) z • (P t).seats (north d z) (word t))

private theorem slow_pitch
    (has : ∀ t ∈ r.set, (o.hearth e).Has (P t))
    (fixed : ∀ t ∈ r.set, channel (word t).1 = row)
    (slow : Axial r o P d word) :
    SmoothKM r (fun t => pitch o 0 (P t).seats d (word t)) := by
  by_cases hk : row ∈ Kin.ret
  swap
  · refine (SmoothKM.const 0).congr fun t ht => ?_
    rw [pitch, fixed t ht, ite_eq_right hk]
  let z (x : K) := 2 * K.pi / b.mz * x
  let F t (x : K) := shiftFee o d (word t) (z x) • (P t).seats (north d (z x)) (word t)
  have reg (t) (ht : t ∈ r.set) (i j) : IntegrableZ (fun x => F t x i j) unitZ := by
    have hz : LiftsOn z unitZ.set := (.mul (.const _) .id)
    have hq : LiftsOn (fun x => north d (z x)) unitZ.set :=
      .pair (.add (.const _) (hz.linear (LinearMap.single K (fun _ => K) 1))) (.const _)
    have hl : LiftsOn (F t) unitZ.set := .smul
      (.phase (.neg (.mul (.const _) hz)))
      ((lifts_seat (film (has t ht)).width.lifts).comp (hq.pair (.const _)) (fun _ _ => trivial))
    exact (hl.entry i j).integrableZ
  refine (SmoothKM.integral (F := F) (fun _ _ => slow _) reg).congr fun t ht => ?_
  rw [pitch, fixed t ht, ite_eq_left hk, add_zero, fourierCoeffZ_apply]
  refine congrArg _ (funext fun x => ?_)
  simp only [F, shiftFee, waveZ, KC.wave, pairZ_k, z]
  have id (a b c x : K) : -(c * (a / b * x)) = a * (-(c / b) * x) := by ring
  rw [id]

omit [FourierTheory] [RailTheory] [IntegrationTheory] in
private theorem slow_keep
    (s : Latch o e) (cab : ∀ t ∈ r.set, Cabin o e (P t))
    (lat : ∀ t ∈ r.set, CartInt (word t))
    (fixed : ∀ t ∈ r.set, channel (word t).1 = row)
    (slow : SmoothKM r (fun t => (P t).seats d (word t))) (k) :
    SmoothKM r (fun t => (keep k (P t)).seats d (word t)) := by
  by_cases h : row ∈ k
  · refine slow.congr fun t ht => ?_
    rw [s.out_keep (cab t ht) _ _ (lat t ht), fixed t ht, ite_eq_left h]
  · refine (SmoothKM.const 0).congr fun t ht => ?_
    rw [s.out_keep (cab t ht) _ _ (lat t ht), fixed t ht, ite_eq_right h]

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

private theorem slow_off
    (s : Latch o e) (cab : ∀ t ∈ r.set, Cabin o e (P t))
    (lat : ∀ t ∈ r.set, CartInt (word t))
    (fixed : ∀ t ∈ r.set, channel (word t).1 = row)
    (slow : Axial r o P d word) :
    SmoothKM r (fun t => (off o (P t)).seats d (word t)) := by
  have h : SmoothKM r (fun t => (P t).seats d (word t)) := by
    simpa [north, shiftFee] using slow 0
  refine ((slow_keep s cab lat fixed h .ret).sub
    (slow_pitch (fun t ht => (cab t ht).has) fixed slow)).congr fun t ht => ?_
  rw [off, linear_seats.map_sub, Pi.sub_apply, Pi.sub_apply,
    s.out_tone (cab t ht) .zero _ (lat t ht)]

/-- Axial receipt. -/
theorem receipt
    (s : Latch o e) (cab : ∀ t ∈ r.set, Cabin o e (P t))
    (lat : ∀ t ∈ r.set, CartInt (word t))
    (fixed : ∀ t ∈ r.set, channel (word t).1 = row) (charge : K → KC)
    (read : ∀ z, SmoothKM r (fun t =>
      fig o true d.2.2 (word t).1
        ((KC.phase (- (coin o d.2.2 (word t).1 * z)) * charge t) •
          (P t).seats (north d z) (word t)))) (k) :
    SmoothKM r (fun t => charge t • (due o k (P t)).seats d (word t)) := by
  let Q t := charge t • pay o (P t)
  have hQ (t) (ht : t ∈ r.set) : Cabin o e (Q t) :=
    s.smul (s.pay_law.closed (cab t ht)) _
  have ax : Axial r o Q d word := by
    refine fun z => (read z).congr fun t ht => ?_
    simp only [Q, linear_seats.map_smul, Pi.smul_apply, s.out_pay (cab t ht) _ (lat t ht)]
    rw [(linear_fig ..).map_smul, mul_smul]
    rfl
  refine (slow_keep s (fun t ht => s.off_law.closed (hQ t ht)) lat fixed
    (slow_off s hQ lat fixed ax) k).congr fun t _ => ?_
  simp only [Q, (linear_off _).map_smul, (linear_keep _).map_smul, linear_seats.map_smul]
  rfl

theorem Swept.fixed_due
    (p : Pattern o e f) (late : e.stage = .late)
    (sp : Swept o e f P) (cab : ∀ t ∈ f.rail.set, Cabin o e (P t))
    (hl : CartInt l) (fix : ∀ t ∈ f.rail.set, f.shift t l = l) (k) (d : PixelSite) :
    SmoothKM f.rail (fun t => (due o k (P t)).seats d l) := by
  simpa only [one_smul] using
    receipt (d := d) (word := fun _ => l) (p.clasp.latch p.valid late) cab
      (fun _ _ => hl) (fun _ _ => rfl) (fun _ => 1)
      (fun z => ((sp.fixed p hl fix _).smul _).linear (linear_fig ..)) k

open Kiln.Fuse Aurora.Fuse

theorem Swept.host [Wire] {σ : Type} [Finite σ] {u} {v : K → σ → Packet b.page} {I}
    (p : Pattern o e f)
    (crowd : ∀ t ∈ f.rail.set, Crowd o e u (v t) I)
    (sp : Swept o e f (fun t => jet o.rig u (v t) I)) (a z) :
    SmoothKM f.rail (fun t => due o (.host e.j) (jet o.rig u (v t) I) a z) := by
  refine slow_field (o := o) (fun t ht => (p.cabin_due (crowd t ht) _).has) ?_ _ _
  intro d l hl
  by_cases hc : Code.mint (hot e.j) l.1 = 0
  · exact sp.fixed_due p (p.late (crowd _ p.tripped.zero))
      (fun t ht => p.cabin (crowd t ht)) hl (fun t _ => p.fixed hc t) _ _
  refine (SmoothKM.const 0).congr fun t ht => Eq.symm (of_not_not fun ne => ?_)
  exact hc (p.cold_host (crowd t ht) hl ne)

end

/-! ### Following a moving label through the booth codec

Transaction on a pod. Through a one-tag family of transactions,
with only the tag varying:

* A slowly varying booth field in the transaction rolls up
  to a candle -- the dye cancels the codec modulation.
* A response swept on this fuse has slowly varying TT payment
  through this family of transactions -- cancellation persists
  as we also Fourier-project in the axial direction.

First record the geometric interface for the cancellation.
-/

structure Ribbon (o : Office b) where
  p : Pod o.toJar
  r : Ray b.page
  x : K → Chit b.page K

def SmoothTwo (r : Rail) (y : K → Fin 2 → KC) : Prop :=
  ∀ i, r.ok (fun t => y t i)

namespace Ribbon

variable (s : Ribbon o) (f : Aurora.Fuse b.page)

abbrev key (t : K) := s.p.stem s.r (s.x t)
abbrev word (t : K) := (s.key t).word

abbrev pixel (d : PixelSite) (t : K) :=
  o.vignette.view d.2.2 (s.key t).code

abbrev dye (d : PixelSite) (t : K) :=
  (s.p.age.showing o.toJar).dye d (s.word t)

def price (d : PixelSite) (ξ : K) (k : KV 4) (t : K) :=
  s.p.phaseTT s.r (s.x t) ξ (b.fly d.1 k)

structure Curl : Prop where
  right : s.p.Right
  title {t} : t ∈ f.rail.set → s.p.Title s.r (s.x t)
  orbit {t} : t ∈ f.rail.set → s.key t = f.stem t (s.key 0)

/-- Modulation and pixel properties at a reach point. -/
structure Tassel (d : PixelSite) (ξ : K) (k : KV 4) : Prop where
  knot (z : K) : ∃ c : KC, c ≠ 0 ∧ ∀ t ∈ f.rail.set,
    s.dye (north d z) t *
      KC.phase (coin o d.2.2 (s.word t).1 * z + s.price d ξ k t) = c
  emit {y} : SmoothTwo f.rail y → SmoothKM f.rail (fun t => (s.pixel d t).emit (y t))
  label {y} : SmoothKM f.rail y → SmoothTwo f.rail (fun t => (s.pixel d t).label (y t))
  assess {y} : SmoothKM f.rail y → SmoothTwo f.rail (fun t => assess (s.pixel d t) (y t))

structure Wrap : Prop extends s.Curl f where
  pattern : Pattern o s.p.age f
  late : s.p.age.stage = .late
  turn {d t} : s.p.Reaches d → t ∈ f.rail.set → s.word t = f.shift t (s.word 0)
  tassel {d ξ k} : s.p.Reach d ξ k → s.Tassel f d ξ k

namespace Wrap

variable {s f} (w : s.Wrap f)
include w

theorem file {t} (ht : t ∈ f.rail.set) : File o s.p s.r (s.x t) :=
  w.pattern.clasp.file w.right (w.title ht)

theorem channel {t} (ht : t ∈ f.rail.set) :
    channel (s.word t).1 = .ray s.r := (w.file ht).channel

/-! #### Rolling -/

variable {g : K → IOU} (hg : ∀ t ∈ f.rail.set, s.p.Ready (g t))
  (slow : ∀ z, SmoothTwo f.rail (fun t => g t z))
include hg slow

private theorem stripe {ξ k} (h : s.p.Reach d ξ k) :
    SmoothKM f.rail (fun t => s.dye d t •
      (rollTT o s.p s.r (s.x t) (g t)).seats d (s.word t)) := by
  obtain ⟨c, _, knot⟩ := (w.tassel h).knot 0
  simp only [mul_zero, zero_add, north, Pi.single_zero, add_zero, Prod.mk.eta] at knot
  refine (((w.tassel h).emit (slow (s.p.atBooth d.1 ξ k))).smul c).congr fun t ht => ?_
  have reach := (w.file ht).reach_pack ((w.file ht).cover (hg t ht)) h
  rw [(w.file ht).read_roll (hg t ht)] at reach
  rw [← knot t ht, mul_smul, reach]
  unfold Envelope.carry
  simp only [rayEnvelope, h.pos]
  rfl

private theorem soot :
    Soot o s.p.age f (fun t => rollTT o s.p s.r (s.x t) (g t)) := by
  intro d l hl
  by_cases h : l = s.word 0 ∧ s.p.Reaches d
  · obtain ⟨rfl, ξ, k, h⟩ := h
    refine (w.stripe hg slow h).congr fun t ht => ?_
    rw [← w.turn ⟨_, _, h⟩ ht]
  · refine (SmoothKM.const 0).congr fun t ht => ?_
    have packs := (w.file ht).cover (hg t ht)
    suffices hz : (rollTT o s.p s.r (s.x t) (g t)).seats d (f.shift t l) = 0 by
      rw [hz, smul_zero]
    by_contra hn
    obtain ⟨e, r⟩ := packs.supp (w.pattern.lat ht hl) hn
    exact h ⟨w.pattern.inj ht (e.trans (w.turn r ht)), r⟩

theorem baked (hp : ∃ q, ∀ t ∈ f.rail.set, Price q (g t)) :
    Baked o s.p.age f (fun t => rollTT o s.p s.r (s.x t) (g t)) where
  late := w.late
  cabin ht := ((w.file ht).cover (hg _ ht)).cabin
  met ht := (w.file ht).met ((w.file ht).cover (hg _ ht))
  price := by
    obtain ⟨q, hq⟩ := hp
    exact ⟨_, fun t ht => (w.file ht).roll_price (hg t ht) (hq t ht)⟩
  soot := w.soot hg slow

omit hg slow

/-! #### Reading -/

variable (soot : Soot o s.p.age f P)
include soot

private theorem axle {ξ k} (h : s.p.Reach d ξ k) (z : K) :
    SmoothKM f.rail (fun t =>
      (KC.phase (- (coin o d.2.2 (s.word t).1 * z)) * KC.phase (- s.price d ξ k t)) •
        (P t).seats (north d z) (s.word t)) := by
  obtain ⟨c, cn, knot⟩ := (w.tassel h).knot z
  refine ((soot (north d z) _ (w.file w.pattern.tripped.zero).cart).smul c⁻¹).congr
    fun t ht => ?_
  rw [← w.turn ⟨_, _, h⟩ ht, smul_smul, ← KC.phase_add, ← neg_add, KC.phase_neg]
  refine congrArg (· • _) ?_
  exact (inv_mul_eq_iff_eq_mul₀ cn).mpr (by
    rw [← knot t ht, mul_inv_cancel_right₀ (KC.phase_ne_zero _)])

theorem read [FourierTheory] [RailTheory] [IntegrationTheory]
    (cab : ∀ t ∈ f.rail.set, Cabin o s.p.age (P t)) (k z) :
    SmoothTwo f.rail (fun t => readTT o s.p s.r (s.x t) (due o k (P t)) z) := by
  classical
  unfold readTT Envelope.pull
  by_cases hw : s.p.Wax z
  swap
  · simp only [ite_eq_right hw]
    exact fun _ => Trolley.const _
  have h := ((w.pattern.clasp.pin w.right).test hw).1
  generalize s.p.test z = pt at *
  obtain ⟨d, ξ, j⟩ := pt
  change s.p.Reach d ξ j at h
  simp only [ite_eq_left hw, rayEnvelope, h.pos]
  refine (w.tassel h).label (receipt (word := s.word)
    (w.pattern.clasp.latch w.pattern.valid w.late) cab (fun _ ht => (w.file ht).cart)
    (fun _ ht => w.channel ht) (fun t => KC.phase (- s.price d ξ j t)) ?_ k)
  intro c
  refine ((w.tassel h).emit ((w.tassel h).assess (w.axle soot h c))).congr fun t ht => ?_
  rw [fig, w.channel ht]
  rfl

end Wrap

end Ribbon

/-! ### Charter of the mine

Finish the `Hours` laws, giving the slow dependence in an admissible
transaction by applying receipts to the stress at either a fixed
or a moving label. This uses `Sweep` over the whole tag rail.
Individual bounds on each input indeed give a uniform price there by
the polynomial approximation lemma (`chest`).
-/

open Trade Kiln.Fuse Aurora.Fuse Finset

structure FurnacePass (o : Office b) : Prop where
  clasp : Clasp o
  stock : Stock o
  scan {e : Age} {f} : e.Valid b → e.stage ≠ .idle → Tripped f o.toJar e →
    Pattern o e f ∧ Sweep o e f
  wrap {s : Ribbon o} {f} : s.Curl f → Pattern o s.p.age f → s.Wrap f

structure Mine (o : Office b) : Prop extends FurnacePass o where
  fee : handle o ≤ b.f
  drill {n : Node b.page} : 0 < n.date.val → Drill o n

omit [Request] [Design] [Forecast] [Size] [Socket] in
private theorem chest {I J : Type} {g : K → I → J → KC}
    (pt : ∀ t ∈ r.set, ∃ q, Price q (g t)) (slow : ∀ i j, r.ok (fun t => g t i j)) :
    ∃ q, ∀ t ∈ r.set, Price q (g t) := by
  obtain ⟨q, h⟩ := r.uniform_price (fun p : I × J => fun t => g t p.1 p.2)
    (fun _ => slow _ _) fun t ht =>
      let ⟨_, p⟩ := pt t ht
      ⟨_, fun _ => p _ _⟩
  exact ⟨q, fun t ht i j => h t ht (i, j)⟩

variable {n : Node b.page} {u : Packet b.page} {s : Session o.a}

private theorem foreman (h : Incumbent o n.date.val u) : Captain o (day n) u :=
  ⟨⟨h.cabin, h.met, h.tt, h.host⟩, h.off, h.crop, h.price.mono (by eprice [b.yr.pos])⟩

theorem Mine.market (m : Mine o) (pos : 0 < n.date.val) : Market o n :=
  ⟨m.drill pos, m.stock, m.clasp, pos, m.fee⟩

namespace Trail

variable (o n u s) (x : Trail b)

abbrev owe (i : Leg n.kind) : Ribbon o :=
  ⟨s.pod n, n.ray i, fun t => (owed o n s (x.atTag t) i).x⟩

structure Party : Prop where
  mine : Mine o
  cap : Captain o (day n) u
  admitted : Admitted o.toJar n s
  sweep : Sweep o (day n) (x.fuse n)
  pattern : Pattern o (day n) (x.fuse n)

/-- One transaction input through the whole trail. -/
structure Tile (v : K → Packet b.page) : Prop where
  candle : Candle o (day n) (x.fuse n) u v
  metal (t) : Metal o n (v t)

variable {o n u s x}

namespace Party
variable (p : Party o n u s x)
include p

theorem market : Market o n := p.mine.market p.admitted.pos

theorem license : License o n s := p.mine.stock.license p.admitted

variable [Wire]

theorem entered (i) : (owe o n s x i).Wrap (x.fuse n) :=
  p.mine.wrap
    ⟨p.license.right, fun _ => p.license.title _ _, fun ht => x.turn_owed _ _ ht _⟩
    p.pattern

theorem pays (i) {g : b.cup.set → Spark} (hg : ∀ y, Tender b n.date.val (g y))
    (slow : ∀ z j, Delicious (fun y => g y z j)) :
    Tile o n u x (fun t => play o u n s (x.atTag t) i (g (pickTag b t))) := by
  have ok (z j) : (road b).ok (fun t => g (pickTag b t) z j) := road_ok.mpr (slow z j)
  have prompt (t) := p.license.prompt (x.atTag t) i (hg (pickTag b t))
  exact {
    metal := fun _ => p.market.plays p.cap p.admitted _ _ (hg _)
    candle := .inr ⟨_, _, {
      orbit := ⟨_, fun _ ht => x.turn_key s ht i⟩
      contract := fun _ => (prompt _).contract
      fresh := fun t => (prompt t).fresh
      cut := fun h => by cases h
      price := chest (fun _ _ => (prompt _).price) ok
      slow := ok
    }, rfl⟩
  }

theorem owes [GenericTheory] [IntegrationTheory] (i) {g : b.cup.set → IOU}
    (hg : ∀ y, Draft o.toJar n s (g y))
    (slow : ∀ z j, Delicious (fun y => g y z j)) :
    Tile o n u x (fun t => lay o n s (x.atTag t) i (g (pickTag b t))) := by
  have ok (z j) : (road b).ok (fun t => g (pickTag b t) z j) := road_ok.mpr (slow z j)
  exact {
    metal := fun _ => p.market.laid p.admitted _ _ (hg _)
    candle := .inl ((p.entered i).baked (fun _ _ => hg _) ok
      (chest (fun _ _ => (hg _).cost) ok))
  }

variable [RailTheory] [FourierTheory] [IntegrationTheory]

theorem fire {σ : Type} [Finite σ] (v : K → σ → Packet b.page)
    (hv : ∀ i, Tile o n u x (fun t => v t i))
    {I : Finset σ} (hI : I.Nonempty) :
    (∀ i z, SmoothTwo (road b)
      (fun t => redeem o n s (x.atTag t) i (jet o.rig u (v t) I) z)) ∧
    (∀ a z, SmoothKM (road b)
      (fun t => due o (.host n.date.val) (jet o.rig u (v t) I) a z)) := by
  have sp := (p.sweep.runs (.inr ⟨rfl, p.cap⟩) v (fun i => (hv i).candle) I).2
  have crowd (t) : Crowd o (day n) u (v t) I :=
    ⟨p.market.tier, p.cap, fun i => (hv i).metal t, hI⟩
  exact ⟨fun i z => (p.entered i).read sp.soot (fun t _ => p.pattern.cabin (crowd t)) _ z,
    sp.host p.pattern (fun t _ => crowd t)⟩

theorem shine [GenericTheory] : Shine o u n s (fun y => Function.update x.tags x.tag y) where
  w edge g hg slow := by
    have act {I} := p.fire (I := I) (fun t => wSeeds o u n s (x.atTag t) edge (g (pickTag b t)))
      (fun h => p.pays (g := fun y => g y h) (dims.hit edge h) (fun y => hg y h) (slow h))
    exact ⟨fun a z μ ν => road_ok.mp ((act univ_nonempty).2 a z μ ν),
      fun h z i => road_ok.mp ((act (Market.erase_part h)).1 (dims.hit edge h) z i)⟩
  k i g hg slow := by
    have d := p.owes i hg slow
    constructor
    · exact fun z j => road_ok.mp
        ((p.fire (fun t (_ : Unit) => lay o n s (x.atTag t) i (g (pickTag b t)))
          (fun _ => d) univ_nonempty).1 i z j)
    · intro f hf sf a z μ ν
      refine road_ok.mp ((p.fire (fun t => kSeeds o u n s (x.atTag t) i
        (g (pickTag b t)) (f (pickTag b t))) ?_ univ_nonempty).2 a z μ ν)
      rintro (_|_)
      · exact p.pays i hf sf
      · exact d

end Party
end Trail

theorem Mine.hours [GenericTheory] [Wire] [RailTheory] [FourierTheory] [IntegrationTheory]
    (m : Mine o) : Hours o where
  shift inc adm := (m.market adm.pos).roster (foreman inc) adm
  scale inc inc' h adm :=
    (m.market adm.pos).scale (foreman inc) adm (foreman inc') h
  window T _ _ inc adm ls lt := by
    cases isEmpty_or_nonempty T
    · exact Market.window_vac T
    · have pos := (adm (Classical.ofNonempty)).pos
      exact (m.market pos).window (foreman inc) T adm ls lt
  shine {u n s} inc adm tags tag := by
    let x : Trail b := ⟨tags, tag⟩
    have scan := m.scan (m.market adm.pos).tier.valid (by intro h; cases h)
      (x.tripped _ _ adm.pos)
    exact Trail.Party.shine (x := x) ⟨m, foreman inc, adm, scan.2, scan.1⟩

end

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Collier
