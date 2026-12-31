module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Appraiser.Blocks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.AppraiserAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.BandSlowFlip

/-!
# Score sheets

A round and its transaction tables, the Taylor receipts we want,
their rearrangement into transaction fees (`Settlement`), and
tools for the payments and launch aggregation.

## Score data

We do Taylor accounting for a `Round` (one Grant).
The alphabet has packet directions—so Taylor monomials on it are
deliberately still aggregates at this stage. Finer directions are
indexed by hyperfinite transaction tables (`Tx`). Even the table for
one leg uses **all** tags and sessions; we can insert rows restricting
the tags visible to a leg (`visible`) or requiring a valid session,
without changing table types.

To keep the accounting uniform, the Taylor experiment itself is
parametric in a `Test`, trichotomy between host stress, fresh stress,
optical bill (one coordinate). All tests scored in packet currency.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Appraiser

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

open ZoomCalc Place Aurora Microwave Trade
open scoped Classical ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {o : Office b} {j : ℕ}

/-- Hyperfinite transaction table for this office. -/
abbrev Tx (o : Office b) := Session o.a × Tags b

/-- Mask out repeats due to hidden tags: just use the default completion. -/
def visible {A : Type} [Zero A] (p : Part) (f : Tx o → A) : Tx o → A :=
  fun x => if LocalTag p x.2 then f x else 0

/-- Round of the appraisal. -/
structure Round (o : Office b) (j : ℕ) where
  base : Packet b.page
  stars : Stars o.a
  esc : Escrow o.a
  grant : Grant o j base stars esc

def signed {m : Menu} (sign : Bool) (v : Packet m) : Packet m :=
  bif sign then companion v else v

namespace Round

variable (r : Round o j)

def first : Packet b.page := premiere o j r.base r.stars r.esc
def cash : Packet b.page := invest o j r.esc

def night (d : Night b.page j) (p : Part) : Packet b.page :=
  (r.stars d.val).HP o r.base j p

section
variable (n : Act b.page j) (i : Leg n.val.kind)

/-- Kick of one leg in one transaction (positive orientation). -/
def action (x : Tx o) : Kick o.a :=
  Pi.single (key n.val x.1 x.2 i) ((r.esc n.val).1 x.1 x.2 i)

/-- Its primary. -/
def actionField (x : Tx o) : Packet b.page :=
  play o r.base n.val x.1 x.2 i ((r.esc n.val).1 x.1 x.2 i)

/-- Its matching debt. -/
def payment (x : Tx o) : Packet b.page :=
  if x.1.Eligible o.g n.val then lay o n.val x.1 x.2 i ((r.esc n.val).2 x.1 x.2 i)
  else 0

/-- Primary for the whole leg. -/
def wage : Packet b.page :=
  packetSum (visible (dims.part i) (r.actionField n i))

/-- Its matching debt. -/
def stake : Packet b.page :=
  packetSum (visible (dims.part i) (r.payment n i))

end

def field : Play b.page j → Packet b.page
  | .star d p => r.night d p
  | .wage n s i => signed s (r.wage n i)

def direction (err : Packet b.page) : Letter b.page j → Packet b.page
  | .debt => r.cash
  | .error g => keep (.singleton g.val) err
  | .play a => r.field a

end Round

inductive Test (b : Book) where
  | stress (short : Bool)
  | bill (p : KV 4) (hp : Walk b p) (w : K) (i : Slot b.page)

/-- Record a scalar as a constant packet. -/
def render (m : Menu) (c : KC) : Packet m := fun _ _ => Matrix.of (fun _ _ => c)

namespace Test

abbrev host : Test b := .stress false
abbrev fresh : Test b := .stress true

def side : Test b → Side
  | .stress short => bif short then .fresh else .host
  | .bill .. => .bill

def sector {m : Menu} (short : Bool) (j : ℕ) : Kin m :=
  bif short then .fresh j else .host j

/-- Subtract the pilot value separately, if required. -/
def value (T : Test b) (o : Office b) (j : ℕ) (u : Packet b.page) : Packet b.page :=
  match T with
  | .stress short => due o (sector short j) (Kiln.stress o.rig u)
  | .bill p _ w i => render _ (feeZ b (ticket o u) w p i)

def coeff (T : Test b) (o : Office b) (j : ℕ) (u : Packet b.page)
    {I : Type} (v : I → Packet b.page) (S : Finset I) : Packet b.page :=
  match T with
  | .stress short => due o (sector short j) (jet o.rig u v S)
  | .bill p _ w i => render _ (feeZ b (ticketJet o u v S) w p i)

end Test

namespace Round

open Finset
variable (r : Round o j) (T : Test b)

/-- Taylor score sheet at a background `u` (directions still
using the incumbent). -/
def sheet (err u : Packet b.page) : Scores b.page j (Packet b.page) where
  eval f := T.coeff o j u (fun i => r.direction err (f i))

/-- Coefficients for the block layouts, always at the incumbent. -/
def one (v : Packet b.page) : Packet b.page :=
  T.coeff o j r.base (fun _ : Unit => v) univ

def two (v w : Packet b.page) : Packet b.page :=
  T.coeff o j r.base (fun x => bif x then v else w) univ

def starTerm (d : Night b.page j) (S : Finset Part) : Packet b.page :=
  T.coeff o j r.base (r.night d) S

def wageTerm (n : Act b.page j) (sign : Bool) (e : Edge n.val.kind)
    (S : Finset Part) : Packet b.page :=
  T.coeff o j r.base (fun p => signed sign (r.wage n (dims.hit e p))) S

lemma receipt (err : Packet b.page) :
    (r.sheet T err r.base).receipt T.side =
      r.one T r.cash +
      ((if T.side = .host then ∑ g, r.two T r.cash (r.field g) else 0) +
      ((∑ d, ∑ k : Mask T.side, r.starTerm T d k.val) +
      (if T.side ≠ .bill then
        ∑ n, ∑ sign, ∑ e, ∑ k : Mask T.side, r.wageTerm T n sign e k.val else 0))) := by
  rw [Scores.receipt, sum_awards]
  have hpair (g) : (r.sheet T err r.base).reward (s := T.side) (.pair g) =
      r.two T r.cash (r.field g) :=
    congrArg (fun v : Bool → _ => T.coeff o j r.base v univ)
      (show (fun x => r.direction err (bif x then .debt else .play g)) =
        (fun x => bif x then r.cash else r.field g) from funext (by rintro (_|_) <;> rfl))
  simp only [hpair]
  rfl

/-- Exact target settlement. -/
def amount : Packet b.page :=
  match T with
  | .stress false => gross o j r.base r.esc
  | .stress true => 0
  | .bill p _ w i => render _ (feeZ b (bids o j r.base r.stars) w p i)

end Round

/-! ### Bill utilities -/

section
omit [Place.Socket]
variable (m : Menu)

def rendering : KC →ₗ[K] Packet m where
  toFun := render m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma render_price {q : ℝ} {z : KC} : Price q (render m z) ↔ Price q z :=
  ⟨fun h => h 0 0 0 0, fun h _ _ _ _ => h⟩

lemma render_sub (x y : KC) : render m (x - y) = render m x - render m y := rfl

lemma render_sum {I : Type} (s : Finset I) (f : I → KC) :
    render m (∑ i ∈ s, f i) = ∑ i ∈ s, render m (f i) :=
  map_sum (rendering m) f s

lemma render_lifts {X R : Type} [Reps X R] {f : X → KC} (h : Lifts f) :
    LiftsPacket (fun x => render m (f x)) :=
  .matrix (fun _ _ => h.comp (.fst .id) (by simp))

lemma render_tab {X R : Type} [Reps X R] [Tabular X] (f : X → KC) :
    render m (integralZ (tabZ _) f) = packetSum (fun x => render m (f x)) := by
  funext a z
  apply Matrix.ext
  intro i k
  change integralZ _ f = integralZ _ (fun x i k => render m (f x) a z i k) i k
  rw [integralZ_apply, integralZ_apply]
  rfl

end

/-- Axial billing at a point is additive even for inputs without
liftability certificates. -/
def feeBit (b : Book) (w : K) (p : KV 4) (i : Slot b.page) :
    AXJet b.page →+ KC where
  toFun x := feeZ b x w p i
  map_zero' := by simp [feeZ, zmean]
  map_add' x y := by
    simp only [feeZ, zmean, Pi.add_apply, integralZ_add]
    abel

lemma Round.star_bill (r : Round o j) {p} (hp : Walk b p) (w i) :
    r.amount (.bill p hp w i) =
      ∑ d, r.starTerm (.bill p hp w i) d Finset.univ := by
  have sum : bids o j r.base r.stars =
      ∑ d : Night b.page j, (r.stars d.val).bid o r.base j := by
    exact Finset.sum_subtype _ (by simp) _
  change render _ (feeBit b w p i (bids o j _ _)) = _
  rw [sum, map_sum, render_sum]
  rfl

/-- Stationarity at a test background. In particular, axiality
in these tests is exact, not merely up to price. -/
structure Quiet (o : Office b) (j : ℕ) (u : Packet b.page) : Prop where
  stress (short) : (Test.stress short).value o j u = 0
  bill {p} : Walk b p → ∀ w, feeZ b (ticket o u - ticket o 0) w p = 0

lemma Round.prediction_of_tests (r : Round o j) {v x} (q : Quiet o j v)
    (h : ∀ T : Test b, Price (b.pay j (T.side.limit Rung.order))
      (T.value o j x - T.value o j v - r.amount T)) :
    Prediction o j r.base r.stars r.esc x where
  host := by
    specialize h (.stress false)
    rw [q.stress, sub_zero] at h
    exact h
  fresh := by
    specialize h (.stress true)
    rw [q.stress, sub_zero, show r.amount (.stress true) = 0 from rfl, sub_zero] at h
    exact h
  ticket := by
    intro p hp w i
    let g := feeBit b w p i
    have hv : g (ticket o v - ticket o 0) = 0 := congrFun (q.bill hp w) i
    rw [map_sub, sub_eq_zero] at hv
    change Price _ (g _)
    rw [map_sub, map_sub, ← hv, ← render_price b.page, render_sub, render_sub]
    exact h (.bill p hp w i)

/-! ### Transactions and visibility -/

section

omit [Place.Socket] [E.Size]

/-- Trim off tags not visible to a part. -/
def trim (p : Part) (t : Tags b) : Tags b :=
  fun k => if dims.sees p k then t k else 0

lemma meet_iff_trim {p} {t t' : Tags b} : MeetTag p t t' ↔ trim p t = trim p t' := by
  constructor
  · intro h
    funext k
    unfold trim
    split
    · exact h k ‹_›
    · rfl
  · intro h k hk
    simpa only [trim, ite_eq_left hk] using congrFun h k

lemma trim_local (p) (t : Tags b) : LocalTag p (trim p t) :=
  fun _k hk => ite_eq_right hk

lemma local_iff_trim {p} {t : Tags b} : LocalTag p t ↔ trim p t = t := by
  refine ⟨fun h => funext fun k => ?_, fun h => h ▸ trim_local p t⟩
  unfold trim
  split
  · rfl
  · exact (h k ‹_›).symm

lemma trim_meet (p) (t : Tags b) : MeetTag p (trim p t) t :=
  meet_iff_trim.mpr (local_iff_trim.mp (trim_local p t))

variable {A R : Type} [Reps A R] {U : Set A}

lemma lifts_trim (p) {f : A → Tags b} (hf : LiftsOn f U) :
    LiftsOn (fun x => trim p (f x)) U := by
  refine .pi fun k => ?_
  unfold trim
  by_cases h : dims.sees p k
  · simpa only [ite_eq_left h] using hf.apply k
  · simp only [ite_eq_right h]
    exact .const _

lemma lifts_local (p) {f : A → Tags b} (hf : LiftsOn f U) :
    LiftsOn (fun x => LocalTag p (f x)) U := by
  simp_rw [local_iff_trim]
  exact (lifts_trim _ hf).eq hf

lemma lifts_meet (p) {f g : A → Tags b} (hf : LiftsOn f U) (hg : LiftsOn g U) :
    LiftsOn (fun x => MeetTag p (f x) (g x)) U := by
  simp_rw [meet_iff_trim]
  exact (lifts_trim _ hf).eq (lifts_trim _ hg)

end

section
omit [Place.Socket]

/-- Transaction seen by one part. -/
def showTo (p : Part) (x : Tx o) : Tx o :=
  (x.1, trim p x.2)

lemma lifts_showTo (p) : Lifts (showTo (o := o) p) :=
  .pair (.fst .id) (lifts_trim _ (.snd .id))

lemma showTo_local (p) (x : Tx o) : LocalTag p (showTo p x).2 :=
  trim_local p _

/-- Impressions on a field of parts. -/
def diagonal (S : Finset Part) (x : Tx o) : S → Tx o :=
  fun p => showTo p.val x

lemma lifts_diagonal (S : Finset Part) : Lifts (diagonal (o := o) S) :=
  .pi (fun _ => lifts_showTo _)

open Finset

omit [E.Size] [Forecast] [Zoom] in
lemma witness (S : Finset Part) (hS : Rung.order - 1 ≤ #S) (k) :
    ∃ p : S, dims.sees p.val k := by
  by_contra! h
  have hsub : S ⊆ ({p | ¬dims.sees p k} : Finset Part) :=
    fun p hp => mem_filter.mpr ⟨mem_univ _, h ⟨p, hp⟩⟩
  have hsmall := (card_le_card hsub).trans (dims.hidden_bound k)
  change dims.order - 1 ≤ #S at hS
  have := dims.big
  have := dims.base_bound
  omega

lemma diagonal_injective (S : Finset Part) (hS : Rung.order - 1 ≤ #S) :
    Function.Injective (diagonal (o := o) S) := by
  intro x y e
  apply Prod.ext
  · obtain ⟨p, -⟩ := witness S hS dims.stamp
    have := congrArg Prod.fst (congrFun e p)
    exact this
  · funext k
    obtain ⟨p, hp⟩ := witness S hS k
    exact meet_iff_trim.mpr (congrArg Prod.snd (congrFun e p)) k hp

lemma diagonal_range (S : Finset Part) (hS : Rung.order - 1 ≤ #S) (f : S → Tx o)
    (hloc : ∀ p, LocalTag p.val (f p).2)
    (h : ∀ p q, (f p).1 = (f q).1 ∧
      ∀ k, dims.sees p.val k → dims.sees q.val k → (f p).2 k = (f q).2 k) :
    f ∈ Set.range (diagonal S) := by
  choose q hq using witness S hS
  refine ⟨((f (q dims.stamp)).1, fun k => (f (q k)).2 k), ?_⟩
  funext p
  refine Prod.ext (h _ p).1 ?_
  exact ((meet_iff_trim (p := p.val)).mp
    (fun k hk => (h (q k) p).2 k (hq k) hk)).trans (local_iff_trim.mp (hloc p))

end

/-! ### Packet arithmetic -/

section packet

omit [Place.Socket]

variable {m : Menu} {A R B Q : Type} [Reps A R] [Reps B Q]

lemma lifts_at {f : A → Packet m} (hf : LiftsPacket f) (a z) :
    Lifts (fun x => f x a z) :=
  .post (.pair .id (.const (a,z))) hf

lemma lifts_pullback {f : A → Packet m} (hf : LiftsPacket f)
    {g : B → A} (hg : Lifts g) : LiftsPacket (fun y => f (g y)) :=
  .post (.pair (.post (.fst .id) hg) (.snd .id)) hf

lemma lifts_select {f : A → Packet m} {P : A → Prop} [DecidablePred P]
    (hP : Lifts P) (hf : LiftsPacket f) :
    LiftsPacket (fun x => if P x then f x else 0) := by
  unfold LiftsPacket
  simp only [ite_apply, Pi.zero_apply]
  exact .if_then_else (.post (.fst .id) hP) hf (.const _)

lemma lifts_visible (p) {f : Tx o → Packet m} (hf : LiftsPacket f) :
    LiftsPacket (visible p f) :=
  lifts_select (lifts_local p (.snd .id)) hf

lemma companion_twice (x : Packet m) : companion (companion x) = x := by
  funext _ _
  apply Matrix.ext
  intro _ _
  exact star_star _

def flips (m : Menu) : Packet m →+ Packet m where
  toFun := companion
  map_zero' := funext fun _ => funext fun _ => Matrix.ext fun _ _ => star_zero KC
  map_add' _ _ := funext fun _ => funext fun _ => Matrix.ext fun _ _ => star_add _ _

lemma flip_zero : companion (m := m) 0 = 0 := map_zero (flips m)
lemma flip_add (x y : Packet m) : companion (x + y) = companion x + companion y :=
  map_add (flips m) _ _

lemma lifts_flip {f : A → Packet m} (hf : LiftsPacket f) :
    LiftsPacket (fun x => companion (f x)) :=
  .matrix (fun i k => (hf.entry i k).conj)

lemma price_flip {p} {x : Packet m} (h : Price p x) : Price p (companion x) :=
  fun a z i k => (h a z i k).conj

variable [Tabular A]

lemma tab_congr {f g : A → Packet m} (h : ∀ x, f x = g x) :
    packetSum f = packetSum g :=
  congrArg packetSum (funext h)

lemma tab_zero {f : A → Packet m} (h : ∀ x, f x = 0) :
    packetSum f = 0 := by
  rw [funext h]
  funext a z
  exact integralZ_zero _

lemma tab_add (f g : A → Packet m) :
    packetSum (fun x => f x + g x) = packetSum f + packetSum g :=
  funext fun _ => funext fun _ => integralZ_add ..

lemma tab_sum {I : Type} (s : Finset I) (f : A → I → Packet m) :
    packetSum (fun x => ∑ i ∈ s, f x i) =
      ∑ i ∈ s, packetSum (fun x => f x i) := by
  funext a z
  simp only [packetSum, Finset.sum_apply, integralZ_sum]

def flipKM : KM →ₗ[K] KM where
  toFun x := x.map star
  map_add' _ _ := Matrix.ext fun _ _ => star_add _ _
  map_smul' c x := Matrix.ext fun i k => by
    change star (c • x i k) = c • star (x i k)
    rw [star_smul, star_trivial]

lemma flip_tab (f : A → Packet m) :
    companion (packetSum f) = packetSum (fun x => companion (f x)) :=
  funext fun _ => funext fun _ => map_integralZ _ _ flipKM

variable [GenericTheory]

lemma tab_single (x) {f : A → Packet m} (h : ∀ y, y ≠ x → f y = 0) :
    packetSum f = f x := by
  funext a z
  exact tabInt_single _ fun _ ne => by rw [h _ ne]; rfl

lemma price_tab {f : A → Packet m} {p q}
    (hc : Price p (tabCard A)) (hf : LiftsPacket f) (h : ∀ x, Price q (f x)) :
    Price (p+q) (packetSum f) :=
  fun a z => price_tabInt hc (lifts_at hf a z) (fun x => h x a z)

variable [Tabular B]

lemma tab_prod {f : A × B → Packet m} (hf : LiftsPacket f) :
    packetSum f = packetSum (fun x => packetSum (fun y => f (x,y))) :=
  funext fun _ => funext fun _ => tabInt_prod (lifts_at hf _ _)

lemma tab_inj {e : A → B} {f : A → Packet m} {g : B → Packet m}
    (he : Lifts e) (hinj : Function.Injective e) (hf : LiftsPacket f)
    (h : ∀ x, f x = g (e x)) (off : ∀ y, y ∉ Set.range e → g y = 0) :
    packetSum f = packetSum g := by
  funext a z
  exact tabInt_inj he hinj (lifts_at hf a z)
    (fun x => by rw [h]) (fun y hy => by rw [off y hy]; rfl)

lemma tab_fiberwise [DecidableEq B] {e : A → B} {f : A → Packet m}
    (he : Lifts e) (hf : LiftsPacket f) :
    packetSum (fun y => packetSum (fun x => if e x = y then f x else 0)) =
      packetSum f := by
  funext a z
  simp only [packetSum, ite_apply, Pi.zero_apply]
  exact tabInt_fiberwise he (lifts_at hf a z)

end packet

/-! ### Session notation -/

namespace Round

variable (r : Round o j) (n : Act b.page j) (i : Leg n.val.kind)

/-- Cleared leg's launch and debt. -/
abbrev buy (x : Tx o) : Spark :=
  (r.esc n.val).1 x.1 x.2 i

abbrev owe (x : Tx o) : IOU :=
  (r.esc n.val).2 x.1 x.2 i

lemma clear : Clear o r.base n.val (r.esc n.val).1 (r.esc n.val).2 :=
  r.grant.cleared _ n.property

section
omit [Place.Socket]

omit [E.Size] in
lemma day : n.val.date.val = j := n.property.1

/-- Eligible to make a transaction. -/
abbrev OK (x : Tx o) : Prop :=
  x.1.Eligible o.g n.val

/-- The key for its positive launch. -/
abbrev stem (x : Tx o) : Stem o.a :=
  key n.val x.1 x.2 i

lemma key_meet (s : Session o.a) {t t'} (ht : MeetTag (dims.part i) t t') :
    key n.val s t i = key n.val s t' i :=
  Prod.ext rfl (Prod.ext rfl (Session.cap_pay_congr rfl ht))

lemma local_unique {x y : Tx o} (hx : OK n x) (hy : OK n y)
    (lx : LocalTag (dims.part i) x.2) (ly : LocalTag (dims.part i) y.2)
    (h : stem n i x = stem n i y) : x = y := by
  obtain ⟨he, hm⟩ :=
    (Session.cap_pay_eq hx.fits hy.fits (r := n.val.ray i)
      rfl (congrArg Stem.c h)).mp (congrArg Stem.x h)
  exact Prod.ext he ((local_iff_trim.mp lx).symm.trans
    (((meet_iff_trim (p := dims.part i)).mp hm).trans (local_iff_trim.mp ly)))

end

include r in
lemma admitted {x : Tx o} (hx : OK n x) : Admitted o.toJar n.val x.1 where
  pos := (day n).symm ▸ r.grant.pos
  active := by rw [day n]; exact n.property
  eligible := hx

lemma silent {x : Tx o} (hx : ¬ OK n x) :
    r.buy n i x = 0 ∧ r.owe n i x = 0 := by
  obtain ⟨U, box, off⟩ := (r.clear n).box
  obtain ⟨h, h'⟩ := off x.1 (fun h => hx (box.eligible h))
  exact ⟨congrFun (congrFun h _) _, congrFun (congrFun h' _) _⟩

lemma buy_lifts :
    Lifts (fun z : Tx o × KV 4 => r.buy n i z.1 z.2) :=
  .post (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))) ((r.clear n).liftL i)

lemma owe_lifts :
    Lifts (fun z : Tx o × Booth => r.owe n i z.1 z.2) :=
  .post (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))) ((r.clear n).liftD i)

lemma bought {x : Tx o} (hx : OK n x) :
    Tender b n.val.date.val (r.buy n i x) ∧
    Price (freight b (n.val.ray i)) (r.buy n i x) :=
  (r.clear n).fitL _ _ _ hx

lemma buy_price (x : Tx o) : Price (freight b (n.val.ray i)) (r.buy n i x) := by
  by_cases hx : OK n x
  · exact (r.bought n i hx).2
  · rw [(r.silent n i hx).1]
    exact .zero

lemma owes {x : Tx o} (hx : OK n x) :
    Draft o.toJar n.val x.1 (r.owe n i x) ∧
    Price (b.pay n.val.date.val (Rung.order - 1 + 0.38)) (r.owe n i x) :=
  (r.clear n).fitD _ _ _ hx

lemma payment_eq {x : Tx o} (hx : OK n x) :
    r.payment n i x = lay o n.val x.1 x.2 i (r.owe n i x) :=
  ite_eq_left hx

lemma payment_ineligible {x : Tx o} (hx : ¬ OK n x) : r.payment n i x = 0 :=
  ite_eq_right hx

lemma actionField_showTo (x : Tx o) :
    r.actionField n i (showTo (dims.part i) x) = r.actionField n i x := by
  simp only [actionField, play, showTo, key_meet n i x.1 (trim_meet _ _),
    (r.clear n).seeL i x.1 _ _ (trim_meet _ _)]

end Round

/-! ### Layout of the settlement

Here we rearrange the receipts so only local payment identities
will remain to be proved.

`recovery` pools both awards involving debt: it has the singleton
and, for host, the pairing with the primary response.
`edge` is one edge contribution in one transaction, formed from
positive legs.

Our receipt will collapse to the following:

* reserve edges (and these contribute only on bills),
* recovery on each payment (and companion),
* outside bills, edges in each transaction (and companion).

In `Settlement` we collect conditions for precisely this collapse
(basically additivity for recovery and diagonality for edges),
and the necessary local payment identities: on bills recovery
vanishes; on host it gives KS; on fresh it balances the edges
missing that key.
-/

namespace Round

open Finset Appraiser.Test Place.Test

variable (r : Round o j) (T : Test b)

def recovery (k : Packet b.page) : Packet b.page :=
  r.one T k + if T.side = .host then r.two T k r.first else 0

lemma recovery_fresh (k) : r.recovery fresh k = r.one fresh k :=
  (add_zero _)

/-- Edge contribution in one transaction. -/
def edge (n : Act b.page j) (e : Edge n.val.kind)
    (S : Finset Part) (x : Tx o) : Packet b.page :=
  T.coeff o j r.base (fun p => r.actionField n (dims.hit e p) x) S

lemma edge_host (n : Act b.page j) (e) (x : Tx o) :
    r.edge host n e univ x =
      WS o r.base n.val x.1 x.2 e (fun p => r.buy n (dims.hit e p) x) := by
  rw [WS, day n]
  rfl

/-- Recovery in one transaction, masked on visibility. -/
def recovered (n : Act b.page j) (i : Leg n.val.kind) : Tx o → Packet b.page :=
  visible (dims.part i) (fun x => r.recovery T (r.payment n i x))

/-- Amount and its companion. -/
def both {m : Menu} : Packet m →+ Packet m :=
  AddMonoidHom.id _ + flips _

def around {k : Kind} (i : Leg k) : Finset (Edge k) :=
  univ.filter (dims.On · i)

structure Settlement : Prop where
  star_zero (short d) (k : Mask (Test.side (b := b) (.stress short))) :
    r.starTerm (.stress short) d k.val = 0
  primary : ∑ g, r.two host r.cash (r.field g) = r.two host r.cash r.first
  recovery_zero (T : Test b) : r.recovery T 0 = 0
  recovery_tab (T : Test b) :
    r.recovery T r.cash = both (∑ n, ∑ i, packetSum (r.recovered T n i))
  recovery_lifts (T : Test b) (n i) : LiftsPacket (r.recovered T n i)
  edge_diag (short n e) (k : Mask (Test.side (b := b) (.stress short))) :
    ∑ sign, r.wageTerm (.stress short) n sign e k.val =
      both (packetSum (r.edge (.stress short) n e k.val))
  edge_lifts (short n e) (k : Mask (Test.side (b := b) (.stress short))) :
    LiftsPacket (r.edge (.stress short) n e k.val)
  edge_off (short n e) (k : Mask (Test.side (b := b) (.stress short)))
    {x : Tx o} : ¬ OK n x → r.edge (.stress short) n e k.val x = 0
  bill {p} (hp : Walk b p) (w i n l) {x : Tx o} :
    OK n x → r.one (.bill p hp w i) (r.payment n l x) = 0
  host_fee (n i) {x : Tx o} : OK n x → LocalTag (dims.part i) x.2 →
    r.recovery host (r.payment n i x) =
      KS o r.base n.val x.1 x.2 i (r.owe n i x) (r.buy n i x)
  balance (n i) {s t} : OK n (s, t) → LocalTag (dims.part i) t →
    r.one fresh (r.payment n i (s,t)) +
      (∑ e ∈ around i, packetSum fun v =>
        if MeetTag (dims.part i) v t then
          r.edge fresh n e (univ.erase (dims.part i)) (s, v)
        else 0) = 0

/-- Positive contributions to stress in one session. -/
def stressTab (short : Bool) (n : Act b.page j) (s : Session o.a) : Packet b.page :=
  (∑ i, packetSum (fun t => r.recovered (.stress short) n i (s,t))) +
  (∑ e, ∑ k : Mask (Test.side (b := b) (.stress short)),
    packetSum (fun t => r.edge (.stress short) n e k.val (s,t)))

omit [E.Size] [Forecast] [Zoom] [Place.Socket] in
set_option backward.isDefEq.respectTransparency.types false in
lemma reindex_legs {k : Kind} {A : Type} [AddCommMonoid A] (f : Edge k → Part → A) :
    ∑ e, ∑ p, f e p = ∑ i, ∑ e ∈ around i, f e (dims.part i) := by
  simp_rw [around, sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter]
  refine sum_bij (fun p _ => dims.hit e p) ?_ (fun _ _ _ _ he => dims.hit_inj _ he) ?_ ?_
  · simp [Dim.On, dims.part_hit]
  · exact fun i hi => ⟨dims.part i, mem_univ _, (mem_filter.mp hi).2⟩
  · simp [dims.part_hit]

namespace Settlement
variable {r} (H : Settlement r)
include H

lemma recovered_off (n i) {x : Tx o} (hx : ¬ OK n x) :
    r.recovered T n i x = 0 := by
  simp only [recovered, visible, r.payment_ineligible n i hx, H.recovery_zero, ite_self]

lemma recovered_bill {p} (hp : Walk b p) (w i n l) (x : Tx o) :
    r.recovered (.bill p hp w i) n l x = 0 := by
  by_cases hx : OK n x
  · simp [recovered, visible, recovery, H.bill hp w i n l hx, side]
  · exact H.recovered_off _ _ _ hx

lemma receipt_bill (err) {p} (hp : Walk b p) (w i) :
    (r.sheet (.bill p hp w i) err r.base).receipt .bill = r.amount (.bill p hp w i) := by
  let T : Test b := .bill p hp w i
  have hj : r.one T r.cash = 0 := by
    have hc : r.recovery T r.cash = 0 := by
      rw [H.recovery_tab, sum_eq_zero, map_zero]
      exact fun _ _ => sum_eq_zero fun _ _ => tab_zero (H.recovered_bill hp w i _ _)
    simpa [recovery, T, side] using hc
  change (r.sheet T err r.base).receipt T.side = _
  rw [receipt, hj, r.star_bill hp w i]
  have hn : T.side ≠ .host := by simp [T, side]
  have hf : T.side ≠ .fresh := by simp [T, side]
  rw [ite_eq_right hn, ite_eq_right (show ¬ T.side ≠ .bill from fun h => h rfl), add_zero, zero_add, zero_add]
  exact sum_congr rfl fun _ _ => Mask.sum_full hf _

lemma stressTab_off (short n) {s} (hs : ¬ Session.Eligible o.g n.val s) :
    r.stressTab short n s = 0 := by
  rw [stressTab, sum_eq_zero, zero_add]
  · exact sum_eq_zero fun _ _ => sum_eq_zero fun k _ =>
      tab_zero fun _ => H.edge_off _ _ _ k hs
  · exact fun _ _ => tab_zero fun _ => H.recovered_off _ _ _ hs

lemma stressTab_host (n s) :
    r.stressTab false n s =
      collect o r.base n.val (r.esc n.val).1 (r.esc n.val).2 s := by
  rw [collect]
  split
  case isFalse hs => exact H.stressTab_off _ _ hs
  rename_i hs
  rw [stressTab, add_comm]
  refine congrArg₂ (· + ·) (sum_congr rfl fun e _ => ?_) (sum_congr rfl fun i _ => ?_)
  · rw [Mask.sum_full (by simp [side])]
    exact tab_congr (fun _ => r.edge_host _ _ _)
  · refine tab_congr (fun t => ?_)
    simp only [recovered, visible]
    split
    · exact H.host_fee n i (x := (s,t)) hs ‹_›
    · rfl

lemma local_balance (n i) {s} (hs : Session.Eligible o.g n.val s) (t) :
    r.recovered fresh n i (s,t) +
      (∑ e ∈ around i, packetSum fun v =>
        if trim (dims.part i) v = t then
          r.edge fresh n e (Mask.skip (dims.part i)).val (s,v)
        else 0) = 0 := by
  simp only [recovered, visible, recovery_fresh]
  split
  · rename_i ht
    have hc := H.balance n i (t := t) (s := s) hs ht
    simp_rw [meet_iff_trim, local_iff_trim.mp ht] at hc
    exact hc
  · rename_i ht
    rw [zero_add]
    refine sum_eq_zero fun _ _ => tab_zero fun v => ite_eq_right ?_
    exact fun he => ht (he ▸ trim_local _ v)

variable [GenericTheory]

lemma part_balance (n i) {s} (hs : Session.Eligible o.g n.val s) :
    packetSum (fun t => r.recovered fresh n i (s,t)) +
      (∑ e ∈ around i, packetSum fun v =>
        r.edge fresh n e (Mask.skip (dims.part i)).val (s,v)) = 0 := by
  have h := tab_zero (H.local_balance n i hs)
  rw [tab_add, tab_sum] at h
  refine Eq.trans ?_ h
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun e _ => ?_)
  symm
  exact tab_fiberwise (lifts_trim _ .id)
    (lifts_pullback (H.edge_lifts true n e (Mask.skip _)) (.pair (.const s) .id))

lemma stressTab_fresh (n s) : r.stressTab true n s = 0 := by
  by_cases hs : Session.Eligible o.g n.val s
  · rw [stressTab, show Test.side (b := b) (.stress true) = .fresh from rfl]
    simp_rw [Mask.sum_skip]
    rw [reindex_legs, ← sum_add_distrib]
    exact sum_eq_zero fun _ _ => H.part_balance _ _ hs
  · exact H.stressTab_off _ _ hs

lemma tab_node (short n) :
    both (packetSum (r.stressTab short n)) =
      both (∑ i, packetSum (r.recovered (.stress short) n i)) +
      (∑ sign, ∑ e, ∑ k : Mask (Test.side (b := b) (.stress short)),
        r.wageTerm (.stress short) n sign e k.val) := by
  unfold stressTab
  rw [tab_add, map_add]
  refine congrArg₂ (· + ·) (congrArg both ?_) ?_
  · rw [tab_sum]
    exact sum_congr rfl fun _ _ => (tab_prod (H.recovery_lifts _ _ _)).symm
  · rw [tab_sum, map_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [tab_sum, map_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [H.edge_diag _ _ _ k, tab_prod (H.edge_lifts _ _ _ k)]

lemma receipt_stress (err short) :
    (r.sheet (.stress short) err r.base).receipt (Test.side (b := b) (.stress short)) =
      ∑ n, both (packetSum (r.stressTab short n)) := by
  let T : Test b := .stress short
  have h₁ : ∑ d, ∑ k : Mask T.side, r.starTerm T d k.val = 0 :=
    sum_eq_zero fun _ _ => sum_eq_zero fun k _ => H.star_zero _ _ k
  have h₂ : r.one T r.cash +
      (if T.side = .host then ∑ g, r.two T r.cash (r.field g) else 0) =
        r.recovery T r.cash := by
    rw [recovery]
    split
    · cases short
      · exact congrArg₂ (· + ·) rfl H.primary
      · contradiction
    · rfl
  have h₃ : T.side ≠ .bill := by cases short <;> simp [T, side]
  rw [receipt, h₁, zero_add, ite_eq_left h₃, ← add_assoc, h₂, H.recovery_tab,
    map_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (H.tab_node _ _).symm

lemma exact_receipt (err) : (r.sheet T err r.base).receipt T.side = r.amount T := by
  rcases T with ⟨_|_⟩|⟨_,_,_,_⟩
  · rw [H.receipt_stress, amount, gross, ← sum_filter,
      sum_subtype _ (p := fun n : Node b.page => n.Active j) (by simp)]
    refine sum_congr rfl fun n _ => ?_
    exact congrArg both (tab_congr (H.stressTab_host n))
  · rw [H.receipt_stress, amount]
    exact sum_eq_zero fun n _ => by rw [tab_zero (H.stressTab_fresh n), map_zero]
  · exact H.receipt_bill _ _ _ _

end Settlement

end Round

end

/-!
## Launch aggregation

Assuming we can order each individual launch (one admissible
transaction at one key), aggregate them to the new fire.

For a fixed leg, we exploit uniqueness of a launch key among
visible eligible transactions. This simplifies price control and
allows us to aggregate launch contracts *without* a theory of
general sums preserving slowness: at the rays tested for slowness
the shear cannot shift today's keys.

The ordering engine takes care of invisible tags by restricting
summation to their default completions. The launch action of an
entire leg is a tablet sum, useful when computing primary responses.
-/

open ZoomCalc Place Aurora Microwave Trade
open scoped Classical ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {o : Office b} {j : ℕ}

abbrev stage (o : Office b) (j : ℕ) : Show o.toJar :=
  (Age.wage j true).showing o.toJar

namespace Round
variable (r : Round o j)

/-- Ability to place each eligible launch. -/
def Authorized : Prop :=
  ∀ n i x, OK n x → (stage o j).Contract (r.action n i x)

variable (n : Act b.page j) (i : Leg n.val.kind)

/-- Aggregate order. -/
def trigger : Kick o.a :=
  fun k z => ∫ᶻ x, visible (dims.part i) (r.action n i) x k z ∂tabZ _

section
omit [Place.Socket]

lemma lifts_stem : Lifts (stem (o := o) n i) := by
  refine .pair (.fst (.fst .id)) (.pair (.const _) (.pi fun k => ?_))
  let a := n.val.ray i
  change Lifts (fun x : Tx o => if a.Sees k then x.1.pay n.val x.2 k else 0)
  exact .if_then_else (.const _) ((Session.lifts_pay _ (.fst .id) (.snd .id)).apply k) (.const _)

lemma stem_int (x : Tx o) (k) : IntK ((stem n i x).x k) := by
  let a := n.val.ray i
  change IntK (if a.Sees k then x.1.pay n.val x.2 k else 0)
  split
  · exact Session.int_pay ..
  · exact .zero

end

lemma action_at (x : Tx o) (k : Stem o.a) :
    r.action n i x k = if k = stem n i x then r.buy n i x else 0 :=
  Pi.single_apply ..

lemma action_silent {x} (hx : ¬OK n x) : r.action n i x = 0 := by
  funext k
  rw [action_at, (r.silent n i hx).1, ite_self]
  rfl

lemma action_contract (h : r.Authorized) (x) :
    (stage o j).Contract (r.action n i x) := by
  by_cases hx : OK n x
  · exact h _ _ _ hx
  · rw [r.action_silent n i hx]
    exact .zero

lemma action_price (x) : Price (freight b (n.val.ray i)) (r.action n i x) := by
  intro k
  rw [action_at]
  split
  · exact r.buy_price n i x
  · exact .zero

omit [E.Size] [Place.Socket] in
lemma detect_stem_eq {a : Atlas b} {A R : Type} [Reps A R] {U : Set A}
    {f g : A → Stem a} (hf : LiftsOn f U) (hg : LiftsOn g U)
    (fi : ∀ x ∈ U, ∀ k, IntK ((f x).x k))
    (gi : ∀ x ∈ U, ∀ k, IntK ((g x).x k)) :
    LiftsOn (fun x => f x = g x) U := by
  simp_rw [Prod.ext_iff]
  refine (hf.fst.eq hg.fst).and ((hf.snd.fst.eq hg.snd.fst).and ?_)
  refine hf.snd.snd.eq_cartInt hg.snd.snd ?_ ?_
  · exact fun x hx => cartInt_pi.mpr fun k => cartInt_k.mpr (fi x hx k)
  · exact fun x hx => cartInt_pi.mpr fun k => cartInt_k.mpr (gi x hx k)

lemma lifts_action :
    LiftsOn (fun z : Tx o × Stem o.a × KV 4 => r.action n i z.1 z.2.1 z.2.2)
      {z | ∀ k, IntK (z.2.1.x k)} := by
  simp only [action_at, ite_apply, Pi.zero_apply]
  refine .if_then_else ?_ ?_ (.const _)
  · exact detect_stem_eq (.fst (.snd .id)) (.post (.fst .id) (lifts_stem _ _))
      (fun _ hz => hz) (fun _ _ => stem_int _ _ _)
  · exact .post (.pair (.fst .id) (.snd (.snd .id))) (r.buy_lifts _ _)

lemma lifts_visible_action :
    LiftsOn (fun z : Tx o × Stem o.a × KV 4 =>
      visible (dims.part i) (r.action n i) z.1 z.2.1 z.2.2)
      {z | ∀ k, IntK (z.2.1.x k)} := by
  simp only [visible, ite_apply, Pi.zero_apply]
  exact .if_then_else (lifts_local _ (.snd (.fst .id))) (r.lifts_action _ _) (.const _)

lemma visible_hit {x k} (h : visible (dims.part i) (r.action n i) x k ≠ 0) :
    OK n x ∧ LocalTag (dims.part i) x.2 ∧ k = stem n i x := by
  unfold visible at h
  split at h
  · rename_i hl
    refine ⟨by_contra fun hx => h (by rw [r.action_silent n i hx]; rfl), hl, ?_⟩
    exact by_contra fun ne => h ((r.action_at n i x k).trans (ite_eq_right ne))
  · exact (h rfl).elim

lemma lifts_vis_at (k z) :
    Lifts (fun x => visible (dims.part i) (r.action n i) x k z) := by
  by_cases h : ∀ i, IntK (k.x i)
  · exact (r.lifts_visible_action _ _).comp
      (.pair .id (.const (k,z))) (fun _ _ => h)
  · refine (LiftsOn.const 0).congr fun x _ => ?_
    have hy : visible (dims.part i) (r.action n i) x k = 0 := by
      by_contra ne
      apply h
      rw [(r.visible_hit n i ne).2.2]
      exact stem_int _ _ _
    simp only [hy, Pi.zero_apply]

section
variable [GenericTheory]

lemma trigger_lifts :
    LiftsOn (fun z : Stem o.a × KV 4 => r.trigger n i z.1 z.2)
      {z | ∀ k, IntK (z.1.x k)} :=
  .tabIntOn ((r.lifts_visible_action _ _).comp (.pair (.snd .id) (.fst .id))
    (fun _ hz => hz.1))

lemma ounces_eq :
    ounces o n.val (r.esc n.val).1 = ∑ i, r.trigger n i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  funext k z
  rw [trigger, tabInt_prod (r.lifts_vis_at n i k z)]
  refine tabInt_congr fun s => tabInt_congr fun t => ?_
  simp only [visible, ite_apply, Pi.zero_apply, action_at, ← ite_and]

lemma trigger_hit {k} (h : r.trigger n i k ≠ 0) :
    ∃ x, OK n x ∧ k = stem n i x ∧ r.trigger n i k = r.action n i x k := by
  obtain ⟨x,hx⟩ : ∃ x, visible (dims.part i) (r.action n i) x k ≠ 0 := by
    by_contra! hy
    exact h (funext fun z => tabInt_zero fun x => congrFun (hy x) z)
  obtain ⟨ok,loc,eq⟩ := r.visible_hit n i hx
  have other (y) (ne : y ≠ x) : visible (dims.part i) (r.action n i) y k = 0 := by
    by_contra hy
    obtain ⟨ok',loc',eq'⟩ := r.visible_hit n i hy
    exact ne (local_unique n i ok' ok loc' loc (eq'.symm.trans eq))
  refine ⟨x,ok,eq,?_⟩
  funext z
  rw [trigger, tabInt_single x (h := fun y ne => congrFun (other y ne) z), visible, ite_eq_left loc]

lemma trigger_price : Price (freight b (n.val.ray i)) (r.trigger n i) := by
  intro k
  by_cases h : r.trigger n i k = 0
  · rw [h]
    exact .zero
  · obtain ⟨x,-,-,eq⟩ := r.trigger_hit n i h
    rw [eq]
    exact r.action_price n i x k

def OnDay (o : Office b) (j : ℕ) (k : Stem o.a) : Prop :=
  k.r.node.Active j ∧ Age.Ap b (j + 0.1) (o.a.y k.c)

lemma trigger_today {k} (h : r.trigger n i k ≠ 0) : OnDay o j k := by
  obtain ⟨x,hx,rfl,-⟩ := r.trigger_hit n i h
  have ha := hx.ap
  rw [day n] at ha
  exact ⟨n.property, ha⟩

lemma trigger_at (h : r.Authorized) (k) :
    ∃ F, (stage o j).Contract F ∧ r.trigger n i k = F k := by
  by_cases hk : r.trigger n i k = 0
  · exact ⟨0, .zero, hk⟩
  · obtain ⟨x,-,-,eq⟩ := r.trigger_hit n i hk
    exact ⟨_, r.action_contract n i h x, eq⟩

end

section
omit [E.Size] [Place.Socket]

lemma shift_today {a : Atlas b} {k : Stem a} (q : Shear b.page) (x : K)
    (hd : k.r.node.date.val ≠ 0) (hy : Shear.YoungRay k.r) :
    k.shift q x = k := by
  have hv : q.dir k.r.node.job = 0 := q.dir_of_not_cut fun t ht => hd (by rw [hy t ht]; rfl)
  refine Prod.ext rfl (Prod.ext rfl (funext fun l => ?_))
  change k.r.shift _ _ _ k.x l = k.x l
  simp [q.ray_apply, hv]

lemma assemble {a : Jar b} {s : Show a} {F : Kick a.a}
    (date : ∀ k, F k ≠ 0 → k.r.node.date.val ≠ 0)
    (lookup : ∀ k, ∃ G, s.Contract G ∧ F k = G k)
    (hl : LiftsOn (fun z : Stem a.a × KV 4 => F z.1 z.2)
      {z | ∀ i, IntK (z.1.x i)}) :
    s.Contract F where
  call := {
    setUp := {
      lift := hl
      fit := by
        intro c r x
        obtain ⟨_,h,e⟩ := lookup (c,r,x)
        rw [e]
        exact h.call.setUp.fit
      shape := by
        intro c r x
        obtain ⟨_,h,e⟩ := lookup (c,r,x)
        rw [e]
        exact h.call.setUp.shape ..
    }
    fare := by
      intro k
      obtain ⟨_,h,e⟩ := lookup k
      rw [e]
      exact h.call.fare
  }
  sample hcell := by
    intro k u q i hy hz hv
    by_cases hd : k.r.node.date.val = 0
    · have zero (x) : F (k.shift q x) = 0 := by_contra fun ne => date _ ne hd
      simp only [zero, Pi.zero_apply, mul_zero]
      exact .const _
    · obtain ⟨_,h,e⟩ := lookup k
      simpa only [shift_today _ _ hd hy, e] using h.sample hcell k u q i hy hz hv

lemma sum_contract {a : Jar b} {s : Show a} {I : Type} {t : Finset I}
    {f : I → Kick a.a} (h : ∀ i ∈ t, s.Contract (f i)) :
    s.Contract (∑ i ∈ t, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Show.Contract.add) .zero h

lemma price_kflip {a : Atlas b} {p} {F : Kick a} (h : Price p F) : Price p F.flip :=
  fun k z i => (h k.flip z i).conj

lemma kick_flip_sum {a : Atlas b} {I : Type} (t : Finset I) (f : I → Kick a) :
    Kick.flip (∑ i ∈ t, f i) = ∑ i ∈ t, Kick.flip (f i) :=
  map_sum Kick.flipLinear _ _

lemma found {a : Atlas b} {I : Type} [Fintype I] {f : I → Kick a} {k}
    (h : (∑ i, f i) k ≠ 0) : ∃ i, f i k ≠ 0 := by
  by_contra! hn
  exact h (by rw [Finset.sum_apply]; exact Finset.sum_eq_zero (fun _ _ => hn _))

end

/-- The firing order associated with each play. -/
def order : Play b.page j → Kick o.a
  | .star d p => r.stars d.val p
  | .wage n sign i => bif sign then (r.trigger n i).flip else r.trigger n i

variable [GenericTheory]

lemma trigger_contract (h : r.Authorized) :
    (stage o j).Contract (r.trigger n i) :=
  assemble (fun k hk => by rw [(r.trigger_today n i hk).1.1]; exact r.grant.pos.ne')
    (r.trigger_at n i h) (r.trigger_lifts n i)

lemma order_contract (h : r.Authorized) (g) :
    (stage o j).Contract (r.order g) := by
  rcases g with ⟨d,p⟩|⟨n,_|_,i⟩
  · exact r.grant.stars.good d.property p
  · exact r.trigger_contract n i h
  · exact (r.trigger_contract n i h).flip

lemma wage_today {sign k} (h : r.order (.wage n sign i) k ≠ 0) : OnDay o j k := by
  cases sign
  · exact r.trigger_today n i h
  · have := r.trigger_today n i (k := k.flip) (Kick.flip_ne.mp h)
    exact this

lemma order_fresh {g k} (h : r.order g k ≠ 0) : j ≤ k.r.node.date.val := by
  cases g with
  | star d p =>
    obtain ⟨⟨_,e⟩,-⟩ := r.grant.stars.night d.property (i := p) h
    rw [e]
    exact d.property
  | wage => exact (r.wage_today _ _ h).1.1.ge

open Finset

lemma ignite_eq :
    ignite o j r.esc = ∑ n, ∑ sign, ∑ i, r.order (.wage n sign i) := by
  let start := ∑ n : Node b.page, if n.Active j then ounces o n (r.esc n).1 else 0
  have hs : start = ∑ n, ∑ i, r.trigger n i := by
    unfold start
    rw [← sum_filter, sum_subtype _ (p := fun n : Node b.page => n.Active j)
      (F := inferInstance) (by simp)]
    simp_rw [r.ounces_eq]
  change start + Kick.flip start = _
  rw [hs, kick_flip_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [kick_flip_sum, Fintype.sum_bool, add_comm]
  rfl

lemma spark_eq :
    spark o j r.stars r.esc = ∑ g, r.order g := by
  rw [spark, r.ignite_eq, Play.sum, orderStars,
    sum_subtype _ (p := fun d : Date b.page => j ≤ d.val) (by simp)]
  rfl

lemma ignite_contract (h : r.Authorized) :
    (stage o j).Contract (ignite o j r.esc) := by
  rw [r.ignite_eq]
  exact sum_contract fun _ _ => sum_contract fun _ _ =>
    sum_contract fun _ _ => r.order_contract h _

lemma ignite_support {k} (h : ignite o j r.esc k ≠ 0) : OnDay o j k := by
  rw [r.ignite_eq] at h
  obtain ⟨_,h⟩ := found h
  obtain ⟨_,h⟩ := found h
  obtain ⟨_,h⟩ := found h
  exact r.wage_today _ _ h

lemma spark_contract (h : r.Authorized) :
    (stage o j).Contract (spark o j r.stars r.esc) := by
  rw [r.spark_eq]
  exact sum_contract fun _ _ => r.order_contract h _

lemma spark_support {k} (h : spark o j r.stars r.esc k ≠ 0) :
    j ≤ k.r.node.date.val := by
  rw [r.spark_eq] at h
  obtain ⟨_,h⟩ := found h
  exact r.order_fresh h

omit [GenericTheory] in
lemma ignite_pair : (ignite o j r.esc).Pair (ignite o j r.esc) :=
  Kick.pair_add_flip
    (∑ n : Node b.page, if n.Active j then ounces o n (r.esc n).1 else 0)

omit [GenericTheory] in
lemma spark_pair : (spark o j r.stars r.esc).Pair (spark o j r.stars r.esc) := by
  rw [← Kick.flip_pair, spark, Kick.flip_add, Kick.flip_pair.mpr r.ignite_pair]
  congr 1
  rw [orderStars, kick_flip_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [kick_flip_sum]
  exact sum_congr rfl fun p _ => Kick.flip_pair.mpr (r.grant.stars.self (mem_filter.mp hd).2 p)

end Round

/-! ### Payment scale

Book inequalities for launch, debt and Taylor pricing. We use that
even one thousandth of a payment unit divided by the order dominates
the secondary costs.
-/

section
omit [E.Size] [Place.Socket]

omit [Forecast] [Zoom] in
lemma order_real : 40000 ≤ (Rung.order : ℝ) := by exact_mod_cast order_big

omit [Forecast] [Zoom] in
lemma order_pos : 0 < (Rung.order : ℝ) := lt_of_lt_of_le (by norm_num) order_real

/-- Positivity of the book clock. Parameter `j` to specialize the pricing
lemmas. -/
structure Scale (b : Book) (j : ℕ) : Prop where
  positive : 0 < b.f

namespace Scale

variable (h : Scale b j)
include h

lemma bill_pos : 0 < b.bill j := mul_pos h.positive (Rung.fee_pos ..)

lemma pay_mono : Monotone (b.pay j) :=
  fun _ _ hxy => mul_le_mul_of_nonneg_right hxy h.bill_pos.le

lemma tiny : b.f ≤ b.tiny := by
  eprice [h.positive]

lemma tiny_pay : (Rung.order + 6 : ℝ) * b.tiny ≤ b.pay j 0.001 := by
  unfold Book.pay Book.bill
  calc
    _ ≤ 0.001 * (b.f * (b.page.v 233.5 : ℝ)) := by eprice [h.positive]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Rung.seed_le ..) h.positive.le) (by norm_num)

lemma tiny_pos : 0 < b.tiny := lt_of_lt_of_le h.positive h.tiny

lemma tiny_cards : -b.tiny ≤ -4*b.d + -b.i 3 := by
  eprice [h.positive]

lemma tiny_simple : 6 * b.tiny ≤ b.pay j 0.001 :=
  le_trans (mul_le_mul_of_nonneg_right (by linarith only [order_real]) h.tiny_pos.le)
    h.tiny_pay

lemma one : b.f ≤ b.pay j 1 :=
  le_trans h.tiny (le_trans (by linarith only [h.tiny_pos,h.tiny_simple])
    (h.pay_mono (by norm_num : (0.001 : ℝ) ≤ 1)))

lemma pay_six : 6 * b.f ≤ b.pay j (0.001 / Rung.order) := by
  have hf : 6 * b.f ≤ b.tiny := by eprice [h.positive]
  refine le_trans hf ?_
  unfold Book.pay
  rw [div_mul_eq_mul_div, le_div_iff₀ order_pos, mul_comm b.tiny]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) h.tiny_pos.le) h.tiny_pay

lemma foam {x y : ℝ} (hxy : x + 0.001 ≤ y) :
    b.pay j (1 + x / Rung.order) ≤ b.pay j (1 + y / Rung.order) - 6 * b.f := by
  rw [le_sub_iff_add_le]
  calc
    _ ≤ b.pay j (1 + x / Rung.order) + b.pay j (0.001 / Rung.order) :=
      add_le_add le_rfl h.pay_six
    _ = b.pay j (1 + (x + 0.001) / Rung.order) := by unfold Book.pay; ring
    _ ≤ _ := h.pay_mono (by gcongr)

lemma debt : b.pay j (Rung.order - 1 + 0.37) ≤
    -b.tiny + (b.pay j (Rung.order - 1 + 0.38) - b.tiny) := by
  have := h.tiny_simple
  unfold Book.pay at *
  linarith only [this, h.bill_pos]

lemma residual : b.pay j 1.998 ≤ b.pay j 1.999 - b.tiny := by
  have := h.tiny_simple
  unfold Book.pay at *
  linarith only [this, h.bill_pos]

lemma allowance {n : ℕ} (hn : n ≤ Rung.order + 1) :
    ((n:ℝ)+1)*b.f + 3*b.tiny ≤ b.pay j 0.001 := by
  calc
    _ ≤ ((n:ℝ)+1)*b.tiny + 3*b.tiny := by gcongr; exact h.tiny
    _ ≤ (Rung.order+6 : ℝ)*b.tiny := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ h.tiny_pos.le
      exact_mod_cast (by omega : n+1+3 ≤ Rung.order+6)
    _ ≤ _ := h.tiny_pay

lemma charge {n : ℕ} (hn : n ≤ Rung.order) (w : ℝ) :
    b.pay j (w - 0.001) ≤ b.pay j w - ((n:ℝ)+1)*b.f - 3*b.tiny := by
  have := h.allowance (Nat.le_succ_of_le hn)
  unfold Book.pay at *
  linarith only [this]

lemma charge_delta {n : ℕ} (hn : n ≤ Rung.order) (w d : ℝ) :
    b.pay j (w - 0.001 + d) ≤ b.pay j d + b.pay j w - ((n:ℝ)+1)*b.f - 3*b.tiny := by
  have := h.charge hn w
  unfold Book.pay at *
  linarith only [this]

lemma remainder (s : Side) :
    b.pay j (s.limit Rung.order) ≤
      ((Rung.order+1 : ℕ) : ℝ) * b.pay j 1 -
      (((Rung.order+1 : ℕ) : ℝ)+1)*b.f - 3*b.tiny := by
  refine le_trans (h.pay_mono (s.limit_le _)) ?_
  have := h.allowance le_rfl
  unfold Book.pay at *
  push_cast at *
  linarith only [this, h.bill_pos]

end Scale

def Play.orderCost : Play b.page j → ℝ
  | .star .. => b.pay j (1 + 0.259 / Rung.order)
  | .wage n _ i => freight b (n.val.ray i)

lemma freight_today (n : Act b.page j) (i) :
    freight b (n.val.ray i) = b.pay j
      (1 + (if (n.val.ray i).Fragile then 0.18 else 0.38) / Rung.order) :=
  congrArg (fun day => b.pay day
    (1 + (if (n.val.ray i).Fragile then 0.18 else 0.38) / Rung.order)) n.property.1

lemma Play.firing (h : Scale b j) (g : Play b.page j) :
    b.pay j (1 + 0.17 / Rung.order) ≤ g.orderCost := by
  cases g with
  | star => exact h.pay_mono (by gcongr; norm_num)
  | wage n _ i =>
    rw [orderCost, freight_today]
    exact h.pay_mono (by gcongr; split <;> norm_num)

lemma Play.heating (h : Scale b j) (g : Play b.page j) :
    b.pay j ((Letter.play g).fund.cost Rung.order) ≤ g.orderCost - 6 * b.f := by
  cases g with
  | star => exact h.foam (by norm_num)
  | wage =>
    rw [orderCost, freight_today, Letter.fund]
    split <;> exact h.foam (by norm_num)

end

namespace Round

variable [GenericTheory] (r : Round o j)

lemma order_cost (g) : Price g.orderCost (r.order g) := by
  rcases g with ⟨d,p⟩|⟨n,_|_,i⟩
  · exact r.grant.stars.price d.property p
  · exact r.trigger_price n i
  · exact price_kflip (r.trigger_price n i)

lemma ignite_price (h : Scale b j) :
    Price (b.pay j (1 + 0.17 / Rung.order)) (ignite o j r.esc) := by
  rw [r.ignite_eq]
  exact .sum fun _ _ => .sum fun _ _ => .sum fun _ _ =>
    (r.order_cost _).mono (Play.firing h _)

lemma spark_price (h : Scale b j) :
    Price (b.pay j (1 + 0.17 / Rung.order)) (spark o j r.stars r.esc) := by
  rw [r.spark_eq]
  exact .sum fun _ _ => (r.order_cost _).mono (Play.firing h _)

/-! ### Aggregating the matching investment -/

open Finset

lemma ouncesDebt_eq (n : Act b.page j)
    (lift : ∀ i, LiftsPacket (r.payment n i)) :
    ouncesDebt o n.val (r.esc n.val).2 = ∑ i, r.stake n i := by
  refine sum_congr rfl fun i _ => ?_
  rw [stake, tab_prod (lifts_visible _ (lift i))]
  refine tab_congr fun s => ?_
  split
  · rename_i hs
    exact tab_congr fun t => by simp only [visible, payment, ite_eq_left hs]
  · rename_i hs
    exact (tab_zero fun t => by simp only [visible, payment, ite_eq_right hs, ite_self]).symm

lemma cash_eq (lift : ∀ n i, LiftsPacket (r.payment n i)) :
    r.cash = both (∑ n, ∑ i, r.stake n i) := by
  unfold cash invest
  rw [← sum_filter, sum_subtype _ (p := fun n : Node b.page => n.Active j)
    (F := inferInstance) (by simp)]
  simp_rw [fun n => r.ouncesDebt_eq n (lift n)]
  rfl

omit [GenericTheory] in
lemma cash_real : companion r.cash = r.cash := by
  simp only [cash, invest, flip_add, companion_twice]
  exact add_comm _ _

lemma stake_price (h : Scale b j) (mass : Price (-b.tiny) (tabCard (Tx o)))
    (n i) (lift : LiftsPacket (r.payment n i))
    (hp : ∀ x, OK n x → Price (b.pay j (Rung.order - 1 + 0.38) - b.tiny)
      (r.payment n i x)) :
    Price (b.pay j (Rung.order - 1 + 0.37)) (r.stake n i) := by
  refine (price_tab mass (lifts_visible _ lift) ?_).mono h.debt
  intro x
  rw [visible]
  split
  · by_cases hx : OK n x
    · exact hp x hx
    · rw [r.payment_ineligible n i hx]
      exact .zero
  · exact .zero

lemma cash_price
    (lift : ∀ n i, LiftsPacket (r.payment n i))
    (hp : ∀ n i, Price (b.pay j (Rung.order - 1 + 0.37)) (r.stake n i)) :
    Price (b.pay j (Rung.order - 1 + 0.37)) r.cash := by
  rw [r.cash_eq lift]
  have h : Price (b.pay j (Rung.order - 1 + 0.37)) (∑ n, ∑ i, r.stake n i) :=
    .sum fun _ _ => .sum fun _ _ => hp _ _
  exact h.add (price_flip h)

lemma cash_choke (lift : ∀ n i, LiftsPacket (r.payment n i))
    (hc : ∀ n i x, OK n x → ∀ {a z}, r.payment n i x a z ≠ 0 → Age.Choke o.a j z.2)
    {a z} (h : r.cash a z ≠ 0) : Age.Choke o.a j z.2 := by
  by_contra hn
  have small (n i) : r.stake n i a z = 0 := by
    refine tabInt_zero fun x => ?_
    rw [visible]
    split
    · by_cases hx : OK n x
      · exact by_contra fun ne => hn (hc n i x hx ne)
      · rw [r.payment_ineligible n i hx]
        rfl
    · rfl
  apply h
  rw [r.cash_eq lift]
  let f := ∑ n, ∑ i, r.stake n i
  have hf : f a z = 0 := by simp only [f, Finset.sum_apply, small, sum_const_zero]
  change f a z + (f a z).map star = 0
  simp [hf]

end Round

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Appraiser
