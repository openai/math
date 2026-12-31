module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac.Receipts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Spire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.ScopeGlass.Supply
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.OreSeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.CollierFulcrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnLaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Critical responses on a calibrated market

Verification that an actual era gives the profile, probe and
receipt conditions of the extension argument.

* Geometry and placement tests put us in the stencil solver.
* Collier, Fuse and parcel laws give the multilinearity,
  regularity and packet conditions.
* Ore veins give the pilot comparison and the recovery input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- We often have function spaces with many curried arguments.

set_option synthInstance.maxSize 2048

@[expose] public section
noncomputable section

open ZoomCalc Ultra Place
open scoped ZoomCalc.Tablet Classical

open Engine Engine.Kiln
open Function

section

variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Socket]
variable {b : Book}
variable {o : Office b} {n : Node b.page} {t : Taylor.Ticket} {U : Set (Session o.a)}

open Tensor Engine.Kiln.Collier

/-! ## Slots into launches and debts

These transport the roster linearity laws to the two kinds of tensor
extension (missing and revenue).
-/

section

variable {a : Atlas b} {p : PS a} {X R A : Type} [Reps X R] [Add A] [SMul KC A]
variable {bl : Box (PS a) X} {d : Collier.Desk A} {g : (X → KC) → A}

structure Send (bl : Box (PS a) X) (p : PS a) (d : Collier.Desk A) (g : (X → KC) → A) : Prop where
  legal {f} : Fit bl p f → d.legal (g f)
  mul (f) (z : KC) : g (z • f) = z • g f
  tab (I : Tablet) {f : I → X → KC} : Lifts (uncurry f) → (∀ j, Fit bl p (f j)) →
    d.queue I (g ∘ f) ∧ g (fun x => ∫ᶻ j, f j x ∂tabZ I) = d.sum I (g ∘ f)

theorem Send.rack {F} (h : Send bl p d g) (l : Line d (lodging o n) F) :
    Rack bl p (fun f => F (g f)) where
  mul hf z := by rw [h.mul, l.smul (h.legal hf)]
  tab I f lf hf := by
    obtain ⟨ok, eq⟩ := h.tab I lf hf
    rw [eq]
    exact l.tab I (fun i => h.legal (hf i)) ok

omit [Socket] in
theorem Send.slot {s F} (h : Send bl p d g) (l : Line d (debt o n s) F) (x c) :
    Slot bl p (fun f => F (g f) x c) where
  mul hf z := by rw [h.mul, l.smul (h.legal hf)]; rfl
  tab I f lf hf := by
    obtain ⟨ok, eq⟩ := h.tab I lf hf
    rw [eq, l.tab I (x := g ∘ f) (fun i => h.legal (hf i)) ok]
    exact integralZ_apply ..

end

variable {p : PS o.a}

omit [Socket] in
theorem send_debt (β) :
    Send (layout o.a n).X p (debt o n p.1) (debit o.a β) where
  legal hg := FitsX.ready hg β
  mul := debit_mul o.a β
  tab I _ lg _ := ⟨debit_lift _ β lg, debit_tab _ I β _⟩

variable [FrameTheory]

omit [Socket] in
theorem send_issue [ArcTheory] [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]
    (h : Tune o n t U) (hp : p ∈ till U) (i α) :
    Send ((layout o.a n).Y i) p (launch b n.date.val) (issue t n p i α) where
  legal hf := tender t hf α
  mul := issue_smul t n p i α
  tab _ _ lf hf := ⟨h.lift_launch (.const p) (fun _ => hp) hf lf α, issue_tab t α lf hf⟩

/-! ## Collier regularity -/

variable (o n U t)

/-- Input laws at an active market. -/
structure Market : Prop extends Tune o n t U where
  hours : Hours o
  stock : Fuse.Stock o
  parcel : Kiln.Span o

namespace Market

variable {o n U t}
variable {u : Packet b.page}
variable (m : Market o n t U) (h : Incumbent o n.date.val u)
include m h

theorem roster (hp : p ∈ till U) : Roster o u n p.1 p.2 :=
  m.hours.shift h (m.admit hp) p.2

theorem wages (hp : p ∈ till U) : Fuse.Wages o n p.1 p.2 u :=
  m.stock.wages p.2 (m.admit hp)
    ⟨⟨h.cabin, h.met, h.tt, h.host⟩, h.off, h.crop, h.price.mono (by eprice [b.yr.pos])⟩

theorem windowTab (I : Tablet) {p : I → PS o.a} (lp : Lifts p) (hp : ∀ j, p j ∈ till U) :
    Collier.Window o u n I (fun j => (p j).1) (fun j => (p j).2) :=
  m.hours.window I h (fun j => m.admit (hp j)) lp.fst lp.snd

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem liftingW (e α d c) :
    LiftingW (layout o.a n) (till U) e ((net o n t u).askW e α d c) where
  lifts I _ _ lp hp lf hf :=
    (LiftsOn.const _).mul (((m.windowTab h I lp hp).w e (fun j => tenders t (hf j) α)
      (fun k => m.lift_launch lp hp (fun j => hf j k) (lf k) _)).2 d |>.apply c)

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem liftingK (i β c) :
    LiftingK (layout o.a n) (till U) i (fun p x _ => (net o n t u).askK i β c p x) where
  lifts I _ _ _ lp hp _ lg _ hg :=
    (LiftsOn.const _).mul (((m.windowTab h I lp hp).k i (fun j => FitsX.ready (hg j) β)
      (debit_lift _ β lg)).1.apply c)

theorem tidyW (e α d c) :
    TidyW (layout o.a n) (till U) e (layout o.a n).X ((net o n t u).askW e α d c) where
  fit hp hf :=
    ready_iff.mp ((((m.wages h hp).WM e d (tenders t hf α)).draft.apply c).smul ((ink o.a) ^ 2))
  slow hf _ l hp X := by
    obtain ⟨s, v, k, rfl⟩ := l
    have pl : (tracks o.a).plot (fun z => (s, update v k z)) := ⟨_, _, _, rfl⟩
    have sh := m.hours.shine h (m.admit (hp (0 : b.cup.set))) v k
    exact Delicious.mul (.const _) ((sh.w e
      (fun z => tenders t (fun i => (hf i).fit (s, update v k z)) α)
      (fun i => m.slow_launch hp pl (fun _ => (hf i).fit _) (fun y => (hf i).slow y pl) _)).2 d X c)

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem tidyK (i β c) :
    TidyK (layout o.a n) (till U) i (layout o.a n).X
      (fun p X _ => (net o n t u).askK i β c p X) where
  fit hp _ hg :=
    ready_iff.mp ((((m.wages h hp).DM i (FitsX.ready hg β)).draft.apply c).smul ((ink o.a) ^ 2))
  slow _ hg _ l hp X := by
    obtain ⟨s, v, k, rfl⟩ := l
    have pl : (tracks o.a).plot (fun z => (s, update v k z)) := ⟨_, _, _, rfl⟩
    have sh := m.hours.shine h (m.admit (hp (0 : b.cup.set))) v k
    refine Delicious.mul (.const _) ((sh.k i
      (fun z => FitsX.ready (hg.fit (s, update v k z)) β) ?_).1 X c)
    intro z α
    simp only [debit_entry]
    exact Delicious.mul (.const _) (hg.slow z pl)

section
variable [GenericTheory] [IntegrationTheory]

theorem clean : (net o n t u).Clean U where
  setup := m.setup
  lift := m.basket.lift
  wedge e α d c := by
    refine (m.liftingW h e α d c).fill d ?_ ?_
    · intro p f g hp hf hg X
      dsimp only [net]
      rw [flash_update, (m.roster h hp).skip e (tenders t hf α) (tender t hg _)]
    · intro p f hp hf X k hk
      simp only [net, flash_update]
      exact ((send_issue m.toTune hp _ _).slot
        ((m.roster h hp).wm e (tenders t hf α) (Ne.symm hk)) X c).cmul _
  debt i β c :=
    (m.liftingK h i β c).fill (fun _ _ _ _ => rfl)
      (fun hp _ X => ((send_debt β).slot ((m.roster h hp).dm i) X c).cmul _)
  formW e α d c := (m.tidyW h e α d c).fill d
  formK i β c := (m.tidyK h i β c).fill

theorem returns : (revenue o n t u).Clean U where
  setup := m.setup
  lift := m.basket.lift
  rad hp hf α d := by
    simp only [revenue, flash_update]
    exact (send_issue m.toTune hp _ _).rack ((m.roster h hp).ws _ (tenders t hf α) d)
  left hp hg i α β := (send_issue m.toTune hp i α).rack ((m.roster h hp).ks i (FitsX.ready hg β))
  right hp hf α β := (send_debt β).rack ((m.roster h hp).ksDebt _ (tender t hf α))
  lw I _ e _ lp hp lf hf α :=
    ((m.windowTab h I lp hp).w e (fun j => tenders t (hf j) α)
      (fun k => m.lift_launch lp hp (fun j => hf j k) (lf k) _)).1
  lk I _ i _ _ lp hp lf lg hf hg α β :=
    ((m.windowTab h I lp hp).k i (fun j => FitsX.ready (hg j) β)
      (debit_lift _ β lg)).2 (fun j => tender t (hf j) α) (m.lift_launch lp hp hf lf α)

theorem station : Station o n t U u where
  toTune := m.toTune
  clean := m.clean h
  returns := m.returns h
  debt hp _ _ hg hg' i := ((m.roster h hp).dm i).add hg hg'
  wage hp _ _ hg hg' _ hf i := ((m.roster h hp).ksDebt i hf).add hg hg'

end

/-! ### Bounds -/

omit m h [E.Size] [Socket] [FrameTheory] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem prepay (b : Book) : 0 ≤ wear b := mul_nonneg (Nat.cast_nonneg _) (dpos b).le

omit h [ArcTheory] [TransferTheory] [FilterTheory] in
theorem prepaid {q} {g : XT → KC} (pg : Price q g) (β) : Price (q - wear b) (debit o.a β g) :=
  price_pi_iff.mpr fun _ => debit_price (pg.apply _) m.scale β

omit h [ArcTheory] [TransferTheory] [FilterTheory] in
theorem paid : Price (wear b) (ink o.a ^ 2) :=
  (m.scale.price.pow 2).mono (by push_cast; linarith only [prepay b])

theorem fast : (net o n t u).Fast U (-b.tiny) where
  w {p e} _ hp hf pf α d c X :=
    let pm := ((m.hours.scale h h (by rw [sub_self]; exact Price.zero (p := 0))
      (m.admit hp) p.2).w e (tenders t hf α) (m.price_flash hp hf pf α)).2.left
    (m.paid.mul (((pm.apply d).apply X).apply c)).mono (by linarith only [prepay b])
  k {p} _ _ hp hg pg i β c X :=
    let pm := ((m.hours.scale h h (by rw [sub_self]; exact Price.zero (p := 0))
      (m.admit hp) p.2).k i (FitsX.ready hg β) (m.prepaid pg β)).1.left
    (m.paid.mul ((pm.apply X).apply c)).mono (by linarith only)

theorem lip {u' r} (h' : Incumbent o n.date.val u') (gap : Price r (u - u')) :
    (net o n t u).Close (net o n t u') U (r - b.tiny) where
  w {p e} _ hp hf pf α d c X := by
    have pm := ((m.hours.scale h h' gap (m.admit hp) p.2).w e
      (tenders t hf α) (m.price_flash hp hf pf α)).2.gap
    dsimp only [net]; rw [← mul_sub]
    exact (m.paid.mul (((pm.apply d).apply X).apply c)).mono (by linarith only [prepay b])
  k {p} _ _ hp hg pg i β c X := by
    have pm := ((m.hours.scale h h' gap (m.admit hp) p.2).k i
      (FitsX.ready hg β) (m.prepaid pg β)).1.gap
    dsimp only [net]; rw [← mul_sub]
    exact (m.paid.mul ((pm.apply X).apply c)).mono (by linarith only)

end Market

/-! ## Working the packet codec -/

/-- Resources on pilot packets. -/
structure Cabinet : Prop extends Market o n t U where
  pos : 0 < n.date.val
  clasp : Clasp o
  licence : Licence o
  mine : Ore.Mine o n

namespace Cabinet

variable {o n t U}
variable (c : Cabinet o n t U)
include c

theorem latch : Latch o (.wage n.date.val true) :=
  c.clasp.latch (Age.wage_valid c.pos (Nat.le_of_lt_succ n.date.isLt) true) rfl

theorem cache : Cache o n U where
  clasp := c.clasp
  latch := c.latch
  right hs := (c.stock.license (c.admit hs)).right
  closed _ _ :=
    { zero := Packs.zero c.latch
      add := Packs.add c.latch
      mul z _ hf := Packs.smul c.latch hf z
      tab _ _ lf hf := Packs.tab c.latch hf lf }

theorem pilot : Incumbent o n.date.val 0 where
  cabin := c.latch.zero
  met :=
    ⟨c.latch.zero.has, c.latch.zero.symm,
      fun _ => by rw [Pi.zero_apply, Clock.osc_zero]; exact .zero⟩
  tt := by simp
  host := by simp
  off := by simp
  real := by simp
  crop h := (h (by simp)).elim
  price := .zero

omit c [Zoom] [E.Size] [Socket] [FrameTheory] in
theorem prior {m : Menu} {n : Node m} (pair : n.kind = .pair) :
    ∃ r arm, n.prev? = some (r, arm) := by
  cases n using Node.cases with
  | root j => cases j <;> cases pair
  | kid => exact ⟨_, _, rfl⟩

theorem funds (loom : n.kind = .loom) (hp : p ∈ till U) : Funds o n p where
  ws hf := (c.parcel.parcel (c.admit hp) _).loom loom hf
  ks hf hg := (c.parcel.parcel (c.admit hp) _).owed loom hf hg
  liftW I _ hf lf e :=
    ((c.windowTab c.pilot I (.const p) (fun _ => hp)).w e hf lf).1
  liftK I _ _ hf hg lf lg i :=
    ((c.windowTab c.pilot I (.const p) (fun _ => hp)).k i hg lg).2 hf lf

theorem taste {s} (hs : s ∈ U) (v k) : Taste o n s (fun z => update v k z) where
  ws hf sf e :=
    ((c.hours.shine c.pilot (c.admit hs) v k).w e hf sf).1
  ks hf hg sf sg i :=
    ((c.hours.shine c.pilot (c.admit hs) v k).k i hg sg).2 hf sf

theorem scales : Scales o n.date.val :=
  c.licence.scales c.pos (Nat.le_of_lt_succ n.date.isLt)

theorem patch {f} (hf : Folio o n U f) : Folio o n U (libra o.rig ∘ f) where
  lift := c.scales.lifts (fun p => (hf.pack p).cabin) hf.lift
  pack p := by
    by_cases hp : p ∈ till U
    · exact c.licence.libra_packs (c.cache.right hp) (hf.pack p)
    · rw [comp_apply, hf.off hp, c.scales.zero]; exact Packs.zero c.latch
  off hp := by rw [comp_apply, hf.off hp, c.scales.zero]

variable [ArcTheory] [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]

theorem pair (h : n.kind = .pair) : ∃ r, Note o n U t r := by
  obtain ⟨r, arm, e⟩ := prior h
  exact ⟨r,
    { toCache := c.cache
      toStation := c.station c.pilot
      prev := ⟨arm, e⟩
      title := fun hs => (c.stock.license (c.admit hs)).title_parent e
      lift := ((c.mine.lifts h).mono (fun _ hs => c.basket.eligible hs)).ofK
      ne := fun hs => (map_ne_zero _).mpr (c.mine.low h (c.basket.eligible hs)).ne_zero
      cover := fun hs _ he _ hf =>
        (c.parcel.parcel (c.admit hs) _).feature h e he (tenders t hf _) }⟩

theorem loom (h : n.kind = .loom) : Counter o n U t where
  toCache := c.cache
  toStation := c.station c.pilot
  funds := c.funds h
  taste := c.taste
  lib := c.patch
  add hf hg := c.scales.add hf.cabin hg.cabin
  mul hf z := c.scales.smul z hf.cabin
  bianchi hf := c.scales.bianchi hf.cabin
  sum hf hg := c.scales.div_add hf.cabin hg.cabin
  linear {p} hp _ hf X ha := by
    obtain ⟨_, success⟩ := c.mine.chest (wager o n p X.2) (c.basket.eligible hp)
    exact success.linear hf X.1 ha

end Cabinet

/-! ## Placement of the stencil problems -/

open Wage ScopeGlass Taylor Symbol

variable [Boards] [Ingot] [Touch.Battery] [Spire]
variable {o n U t}

omit [Forecast] [Zoom] [E.Size] [Socket] in
theorem stocks {j k} {m : Strip j k} (hm : m.Proper) :
    ∃ T, Wages (tempest k) Spire.H T ∧ ∃ C ≤ c 16, Tickets Rung.freq Spire.H Spire.ticket T C := by
  cases hm with
  | loom => exact ⟨_, Spire.loom_wages, Spire.loom_tickets⟩
  | pair => exact ⟨_, Spire.square_wages, Spire.square_tickets⟩

omit [Socket] in
theorem scheme (su : Supply n U) : Scheme o n U Spire.ticket Spire.H := by
  intro k m hm
  obtain ⟨T, w, C, l, r⟩ := stocks hm
  have h := su.ready m hm
  have stamp (q : Dept U) : (stall n m U).stamp q = die o n (file q) m := (su.stamp m q).symm
  exact ⟨stall n m U, T,
    { wins := w _ _ h
      proper := hm
      pos := Spire.pos
      intercept := fun q i X => by rw [stamp, intercept]
      mend := fun hw hg pw pg i α β p z ne =>
        (Spire.mend_supp T h hw hg pw pg i α β p z ne).1.1
      pay := fun hw hg hh pw pg ph μ ν p X ne =>
        (Spire.pay_supp T h hw hg hh pw pg ph μ ν p X ne).1 },
    stamp,
    fun q => r _ _ (su.joint m hm (file q) q.1.2) (cstrict b l)⟩

/-! ## Putting the laws together -/

variable [GenericTheory]
variable [Wicket] [RailTheory]

omit [E.Size] [Socket] [FrameTheory] [Boards] [Ingot] [Touch.Battery] [Spire] [Wicket] in
theorem fluent (a : Atlas b) : Fluent (tracks a) := by
  intro J f lf p _ hf
  exact Delicious.integral_finite (b.flows_cup (fpos b)) (fun j _ => hf j)
    (fun z => ((LiftsOn.const (p z)).pair LiftsOn.id).post lf)

variable [FocusTheory]

omit [Socket] in
theorem tune {r} {s : Sprite b r} (hr : Seal o.a s)
    (pos : 0 < n.date.val) (kind : n.kind = .loom ∨ n.kind = .pair)
    (bu : Basket o.g n U) :
    Supply n U ∧ Tune o n Spire.ticket U := by
  have su := FocusTheory.supply hr kind (fun _ h =>
    ⟨(bu.eligible h).works, (bu.eligible h).fits.pos.ne'⟩)
  obtain ⟨_, _, _, _, cre⟩ := hr.cred
  refine ⟨su,
    { basket := bu
      admit := fun hs => ⟨pos, ⟨rfl, kind⟩, bu.eligible hs⟩
      scale := ?_
      quote := fun p hp i => ⟨su.read p hp i, su.mark p hp i, su.ref _ hp, Spire.fee⟩
      setup := su.setup (fluent o.a)
      diet := Delicious.limit (b.flows_cup (fpos b))
      lift_ref := ((LiftsOn.id.fst.fst).post cre.read.s).apply n
      lift_knob := su.knobs_lifts
      slow := su.knobs_slow
      see := fun i _ _ _ hs => su.knobs_see hs i }⟩
  rw [ink, Ward.ink, pow_mul]
  exact (cre.tariff.dilation.pow Rung.freq).ofK

variable [BadgeTheory] [IntegrationTheory] [ArcTheory] [TransferTheory] [FilterTheory]
variable (o n)

theorem store {r} {s : Sprite b r} (hr : Seal o.a s)
    (fee : 0 ≤ handle o ∧ handle o ≤ b.tiny)
    (hrs : Hours o) (st : Fuse.Stock o) (sp : Kiln.Span o)
    (cl : Clasp o) (li : Licence o)
    (pos : 0 < n.date.val) (kind : n.kind = .loom ∨ n.kind = .pair)
    (mi : Ore.Mine o n) (U) (bu : Basket o.g n U) :
    Store o n U Spire.ticket Spire.H := by
  obtain ⟨su, t⟩ := tune hr pos kind bu
  obtain ⟨_, sq, cut, _, cre⟩ := hr.cred
  obtain ⟨_, small, suit⟩ := Spire.suitable
  have cab : Cabinet o n Spire.ticket U := ⟨⟨t, hrs, st, sp⟩, pos, cl, li, mi⟩
  exact
    { toStation := cab.station cab.pilot
      mine := mi
      badge := BadgeTheory.prints cre sq cut n
      job := fun hs => (bu.eligible hs).works
      ticket := ⟨_, suit, small⟩
      DM_scale := fun hp _ hd i => ((cab.roster cab.pilot hp).dm i).smul hd
      KS_scale := fun hp _ _ hd hf i => ((cab.roster cab.pilot hp).ksDebt i hf).smul hd
      kind := kind
      pilot := cab.pilot
      limit := Spire.bound
      size := fee
      scheme := scheme su
      station := fun hu => cab.station hu
      fast := fun hu => cab.fast hu
      lip := fun hu hv => cab.lip hu hv
      pair := cab.pair
      loom := cab.loom }

end

open Symbol ScopeGlass

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Charter]

theorem makeTheory [Block] [Touch.Battery] [FrameTheory] [G.Head.Flute]
    [Boards] [Quill] [Wicket] [Ingot] [Geo.Camera] [G.Bank] [Calder]
    [Archery] [KilnLaw] [OreVein] [ClaspTheory] [Spire]
    [FocusTheory] [BadgeTheory] [RailTheory] [Tensor.Theory]
    [SW.Theory] [GenericTheory] [IntegrationTheory]
    [ArcTheory] [TransferTheory] [FilterTheory] : Theory where
  desk _ {i} _ o h n pos kind := by
    have g := h.package.guide
    obtain ⟨s, _, cred⟩ := g.sprite
    have hr : Seal o.a s := ⟨⟨_, rfl, rfl, rfl, cred⟩, g.time_low, g.slow_price⟩
    refine assurance (store o n hr ?_ (KilnLaw.hours h) (KilnLaw.stock h) (KilnLaw.span h)
      h.clasp h.licence pos kind (OreVein.mine h n pos kind))
    rw [handle, g.width]
    change _ ∧ _ ≤ i.y.f * i.menu.v 222.28
    constructor <;> eprice [i.y.pos]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Elastic.WageMac.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac
