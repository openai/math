module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Caravan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Wage session (F D5, D8)

The active aperture of an admitted wage session is at a node, not just
in the seat chart. There we really do have all the charges of each
transaction edge present, and can also read out a reverse leg
(individually or on an edge), through the calibrated anchor of the slot.

Here:
* Slot geometry and payment identities in the posed pen frame.
  In particular the raw momentum (through uncapped digit data) and
  slot momentum **agree exactly**. For an edge we apply the invoice
  identity through this aperture.
* Zero-charge Ward identities and the proper pieces of the wage transaction
  laws, reducing to clearance in anchors here as for stars and cuts.
* Feature payment and its normalization at a previous ray.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {o : Office b}

open Elastic Elastic.Taylor Elastic.Taylor.Oven Trade

namespace Wager

variable {n : Node b.page} (w : Wager o n)

/-- Licensed wage session with booth and pilot samples. -/
structure Fair : Prop where
  admit : Admitted o.toJar n w.s
  valid : w.showtime.Valid
  dress : Dress o
  pin : Pin o w.pod
  owed (i) : w.pod.Title (n.ray i) (-(w.spoke i).x)
  contract (i) {f} (h : Tender b n.date.val f) : w.showtime.Contract (w.tap i f)
  oar : w.Oar

abbrev pay := w.s.pay n w.t

/-! ## Slot aperture -/

omit [Socket] in section

theorem apr_top (x) : w.apr (Forge.top x) = x := by
  funext i
  fin_cases i
  · change x 0 - w.room.ν * 0 = x 0; rw [mul_zero, sub_zero]
  · rfl
  · rfl

theorem top_in {x} (hx : x ∈ w.room.area) : Forge.top x ∈ w.pose.S :=
  show w.apr _ ∈ _ by rwa [apr_top]

theorem allow : w.showtime.program.Allows n :=
  .inr (.inr (Nat.lt_succ_self _))

theorem playstage : w.showtime.program.stage ≠ .idle := by
  change (Age.late 0 0 true).stage ≠ _
  decide

end

namespace Fair
variable {w} (h : w.Fair)
include h

theorem works : o.a.works w.s.cell n.job := h.pin.right.works

theorem kind : n.kind = .loom ∨ n.kind = .pair := h.admit.active.2

theorem not_cut : n.kind ≠ .cut := by rcases h.kind with e|e <;> rw [e] <;> decide

theorem not_star : n.kind ≠ .star := by rcases h.kind with e|e <;> rw [e] <;> decide

theorem sound : w.showtime.Sound := h.valid.sound

theorem fits : w.s.Fits n := h.admit.eligible.fits

theorem budget (i) : Budget o.a o.g w.showtime.program.level n.job (w.spoke i).x := by
  have p := (h.owed i).budget.neg
  rw [neg_neg] at p
  exact p

variable [FrameTheory] (g : Ground o)
include g

theorem patch {q} (hq : q ∈ w.pose.S) : q ∈ Glass.patch := by
  have wax : o.a.Wax w.s.cell n w.pod.width (o.a.bench q 0 0) := hq
  exact (o.a.qs_bench q 0 0) ▸
    wax.qs_patch g.atlas.toVenue h.works (pad_pos h.sound).le (q 0)

theorem reach {q} (hq : q ∈ w.pose.S) :
    w.pod.Reach (w.pose.d q) (w.pose.ξ q) (w.pose.p q) := by
  have link := Pose.link (a := w.pose) g (h.patch g hq)
  refine (h.pin.reach_iff link.pocket).mpr ?_
  change w.pod.Wax (o.a.booth w.pose.c w.pose.n.job _ (b.fly w.pose.sky _) _)
  rw [Pose.fly, Atlas.booth_eq_bench, link.unroll, link.time]
  exact hq

theorem reaches {q} (hq : q ∈ w.pose.S) : w.pod.Reaches (w.pose.d q) :=
  ⟨_,_,h.reach g hq⟩

theorem active {q} (hq : q ∈ w.pose.S) :
    w.showtime.Active (w.pose.d q) w.s.cell n.job :=
  h.pin.active (h.reaches g hq)

theorem visit {q} (hq : q ∈ w.pose.S) : w.pose.Visit q := by
  have r := h.reach g hq
  exact ⟨h.patch g hq, h.pin.shutter r,
    r.beat ▸ (h.active g hq).slot.pulse.high (pulse_pos h.sound)⟩

theorem node {q} (hq : q ∈ w.pose.S) :
    o.a.OnNode w.s.cell
      ((o.a.lensAt w.s.cell).back (o.here w.s.cell (w.pose.d q))) w.showtime.program.pad n :=
  (h.pin.active_iff.mp (h.reaches g hq)).2

theorem height {q} (hq : q ∈ w.pose.S) :
    Fuzzy b.stepup (b.ann.level (w.pose.d q).2.2) := by
  have loc : o.Point w.s.cell (w.pose.d q) (w.pose.r q) := (h.visit g hq).point g
  have e := (g.atlas.lit w.s.cell).right
    (by rw [g.atlas.y_eq]; exact (h.active g hq).slot.window)
  rw [(g.geo.seating.seated loc).level, ← e]
  exact tall g h.works (pad_pos h.sound) (pad_top h.sound) (h.node g hq)

theorem speak {r x} (hr : r ∈ n.wing) (vis : r.Visible x) (ne : x ≠ 0)
    (budget : Budget o.a o.g w.showtime.program.level n.job x)
    {q} (hq : q ∈ w.pose.S) :
    w.showtime.Speaks (w.pose.d q) (w.s.cell,r,x) := by
  obtain ⟨job, allow⟩ : r.node.job = n.job ∧ w.showtime.program.Allows r.node := by
    rcases hr with e|⟨_,e⟩
    · rw [e]; exact ⟨rfl,w.allow⟩
    · exact ⟨Caravan.prev_job e, Program.allows_prev w.allow e⟩
  refine ⟨?_,vis,ne,?_,rfl,allow,?_⟩
  · exact (show w.showtime.Active _ _ r.node.job from job.symm ▸ h.active g hq)
  · exact (show Budget _ _ _ r.node.job _ from job.symm ▸ budget)
  · exact (g.geo.layout.node n h.works (pad_pos h.sound) (h.node g hq)).1 r hr

theorem speak_owed (i) {q} (hq : q ∈ w.pose.S) :
    w.showtime.Speaks (w.pose.d q) (w.s.cell,n.ray i,-(w.spoke i).x) :=
  h.speak g (.inl rfl) (h.owed i).visible (h.owed i).ne
    (h.owed i).budget hq

theorem speaks (i) {q} (hq : q ∈ w.pose.S) : w.showtime.Speaks (w.pose.d q) (w.spoke i) :=
  h.speak g (.inl rfl) ((n.ray i).visible _) (w.s.cap_pay_ne _ rfl) (h.budget i) hq

theorem speak_old {r arm} (p : n.prev? = some (r,arm)) {q} (hq : q ∈ w.pose.S) :
    w.showtime.Speaks (w.pose.d q) (w.s.cell,r,w.s.parent) :=
  h.speak g (.inr ⟨_,p⟩) (h.fits.pair p).2 (h.fits.pair p).1 h.admit.eligible.parent hq

omit [Socket] h in
theorem apr_disc (w : Wager o n) (r : ℝ) (q) :
    Set.MapsTo w.apr (disc r q) (disc r (w.apr q)) := by
  have nv : High 0 w.room.ν :=
    (g.atlas.clear.price.price.pow 3).high (by eprice [b.yr.pos])
  intro p hp
  rw [mem_disc] at hp
  rw [mem_disc, high_pi_iff]
  intro i
  fin_cases i
  · change High _ (p 1 - w.room.ν * p 0 - (q 1 - w.room.ν * q 0))
    rw [sub_sub_sub_comm, ← mul_sub]
    exact (hp.apply 1).sub ((nv.mul (hp.apply 0)).mono (zero_add _).ge)
  · exact hp.apply 2
  · exact hp.apply 3

theorem wide : ScopeGlass.Wide b w.room.area :=
  ScopeGlass.scene_wide g.atlas.toVenue h.works

theorem day : w.pose.Day w.showtime where
  place := h.visit g
  wide hq _ hp := (h.wide g).wide _ hq (apr_disc g w _ _ hp)
  sound := h.sound
  admit := h.dress.admit h.valid
  silk := h.dress.silk h.valid
  active := h.active g

theorem clear [ArcTheory] [Pane.Factory] : w.pose.Clear w.showtime (wash b) :=
  Pose.clear g (h.day g).toMatinee h.sound

end Fair

/-! ## Bounded digits -/

omit [Request] [Design] [Forecast] [Size] [Socket] in
theorem box (p : ℝ) (x : (J.Zed.floor (mon p)).set) : Price p x.val.val :=
  Price.of_abs_le (Price.mon p)
    (by rw [abs_of_pos (mon_pos p), ← J.Zed.val_abs]; exact J.Zed.le_floor.mp x.property)

omit [Size] [Socket] in section

theorem vault (x : b.vault.set) : Price (-b.i 4) x.val.val :=
  (box _ x).mono (by eprice [b.yr.pos])

theorem cash_price {a : Atlas b} (s : Session a) : Price (-b.i 4) s.cash :=
  vault _

theorem parent_small {a : Atlas b} (s : Session a) : Bazaar.Small b s.parent :=
  fun i => ⟨s.int_parent i, vault (s.2.2 i)⟩

end

omit [Socket] in
theorem pay_small : Bazaar.Small b w.pay := by
  intro i
  refine ⟨Session.int_pay .., ?_⟩
  unfold pay Session.pay Session.fill
  split
  · split
    · exact Price.one.mono (by eprice [b.yr.pos])
    · exact cash_price _
    · exact (box _ (w.t _)).mono (by eprice [b.yr.pos])
    · exact Price.zero
  · exact (parent_small _ _).2

/-! ## The two samples and their phases -/

def caravan (e : Edge n.kind) (f : Part → Spark) : Caravan o where
  toPose := w.pose
  showtime := w.showtime
  sample := w.edgePack e f
  edge := e
  x := w.pay
  L := f

abbrev parent (r : Ray b.page) := w.pose.ray r w.s.parent
abbrev carry (e : Edge n.kind) := (n.ask e).carry w.pay
abbrev full (e : Edge n.kind) := ∑ i, w.leg (dims.hit e i)

omit [Socket] in section

theorem stamp_leg (i) : w.stamp i = (w.leg i).key := rfl

theorem rent_cash : w.rent = w.pose.cash w.s.cash := rfl

theorem carry_zero {e} (he : ¬ dims.Feature e) : w.carry e = 0 := by
  rw [carry, Ask.carry, Ask.copy?, ite_eq_right he]
  rfl

end

namespace Fair
variable {w} (h : w.Fair)
include h

theorem brake {e} (he : ¬ dims.Feature e) (f) :
    (w.caravan e f).Brake :=
  ⟨h.not_cut,w.carry_zero he⟩

variable {e : Edge n.kind} {r : Ray b.page} {arm}

theorem carry (he : dims.Feature e) (p : n.prev? = some (r,arm)) :
    w.carry e = r.put w.s.parent := by
  have copy : (n.ask e).copy? = some r := by
    rw [Ask.copy?, ite_eq_left he]
    change n.prev?.map Prod.fst = some r
    rw [p]; rfl
  rw [Wager.carry, Ask.carry, copy]
  change r.put (w.s.pay n w.t) = _
  ext j : 1
  rw [Ray.put_apply, Ray.put_apply, h.fits.pays_parent _ p, (h.fits.pair p).2.eq]

theorem roll (he : dims.Feature e) (p : n.prev? = some (r,arm)) (f) :
    ¬ (w.caravan e f).Brake := by
  intro br
  have z := (h.carry he p).symm.trans br.2
  have z' := congrFun z r
  rw [Ray.put_apply, ite_eq_left rfl, (h.fits.pair p).2.eq] at z'
  exact (h.fits.pair p).1 z'

variable [FrameTheory] (g : Ground o)
include g

theorem festive (e) {f} (tender : ∀ i, Tender b n.date.val (f i)) :
    (w.caravan e f).Festive where
  toDay := h.day g
  valid := h.valid
  stage := w.playstage
  cut h' := (h.not_cut h').elim
  else_mac _ := rfl
  nugget := (h.oar.edge e tender).gemmed.toNugget
  head := w.s.pay_head n w.t
  dated := h.fits.dated w.t
  small := w.pay_small
  works := h.works
  contract i := h.contract _ (tender i)
  release i :=
    ⟨_, .inr ⟨_,le_rfl,rfl⟩, (h.oar.edge e tender).release i⟩
  speaks i := h.speaks g (dims.hit e i)

section
variable [Wire] [ArcTheory]

theorem payment (e) :
    w.full e = w.rent + w.pose.bill (w.carry e) := by
  have ca : (w.caravan e 0).cash = w.s.cash := w.s.pay_cash n w.t
  have m := (w.caravan e 0).payment g (h.day g).toMatinee h.works h.not_cut
  rw [ca] at m
  exact m

theorem single (he : ¬ dims.Feature e) : w.full e = w.rent := by
  rw [h.payment g _, w.carry_zero he, map_zero, add_zero]

theorem plus (he : dims.Feature e) (p : n.prev? = some (r,arm)) :
    w.full e = w.rent + w.parent r := by
  rw [h.payment g _, h.carry he p,
    w.pose.bill_put (Caravan.prev_job p) (h.fits.pair p).2]
end

omit h [Socket] in
theorem jingle (w : Wager o n) : Price 0 (w.pose.jingle w.s.cash) :=
  w.pose.jingle_price g (((cash_price w.s).mul g.atlas.tariff.cash_price).mono
    (by eprice [b.yr.pos]))

end Fair

omit [Socket] in
theorem bill (i) : w.pose.bill (w.spoke i).page = w.leg i :=
  w.pose.bill_put rfl ((n.ray i).visible _)

/-! ## Exact calibration -/

abbrev booth (i) := Flint.bench o.a w.s.cell (n.ray i) (w.spoke i).x
abbrev foyer (r) := Flint.bench o.a w.s.cell r w.s.parent

omit [Socket] in
theorem booth_note (i) {q} (hq : q ∈ w.pose.S) :
    (w.leg i).hz q = (w.booth i q).p :=
  Set.indicator_of_mem hq _

namespace Fair
variable {w} (h : w.Fair) [FrameTheory] (g : Ground o)
include g h

theorem metric {q} (hq : q ∈ w.pose.S) :
    w.room.g (w.apr q) = Flint.metric o.a w.s.cell q := by
  have e : Atlas.tile (w.apr q) =
      T.Glide.slide (-q 0) (-(w.room.ν * q 0)) q := by
    funext i
    fin_cases i
    · exact (add_neg_cancel (q 0)).symm
    · exact sub_eq_add_neg ..
    · exact (add_zero _).symm
    · exact (add_zero _).symm
  change Flint.metric o.a w.s.cell (Atlas.tile (w.apr q)) = _
  rw [e]
  exact (g.atlas.lit w.s.cell).slide_metric (h.patch g hq) _ _

theorem old (r) {q} (hq : q ∈ w.pose.S) :
    w.old r q = w.foyer r q :=
  congrArg (fun M => Bench.mk M _) (h.metric g hq)

theorem axial [ArcTheory] [Pane.Factory] :
    w.pose.space.Axial w.room.toPatch where
  wide := ⟨_, fun _ => (h.day g).wide⟩
  up _ := w.top_in
  down _ hx := hx
  bg := ⟨fun _ hx =>
      congrArg (fun M : SW.Mat K => M.map KC.ofK) (h.metric g hx).symm,
    fun _ hx => ⟨_,(h.clear g).hol _ hx⟩⟩
  negative _ hx := Pose.negative g (h.patch g hx)
  lam := rfl

theorem rent : w.pose.space.Engraved w.room.toPatch w.rent.hz w.room.offset :=
  ⟨fun _ hx => Set.indicator_of_mem hx _,
    fun _ hx => ⟨_,w.pose.cash_stamp (h.day g).toMatinee _ hx⟩⟩

variable [ScopeGlass.LensTheory]

theorem fee (i q) : w.freq i (w.apr q) = (w.booth i q).p :=
  congrArg (fun r => Taylor.Rail.p r (w.apr q))
    ((ScopeGlass.LensTheory.focused g.atlas).cap w.s.cell (n.ray i) w.pay h.works).symm

theorem income (i) {q} (hq : q ∈ w.pose.S) :
    w.incoming i q = w.booth i q :=
  congrArg₂ Bench.mk (h.metric g hq) (h.fee g i q)

theorem freq (i) : w.pose.space.Engraved w.room.toPatch (w.leg i).hz (w.freq i) := by
  refine ⟨fun q hx => (w.booth_note i hx).trans (h.fee g i q).symm,?_⟩
  rw [← w.bill]
  exact fun _ hx => ⟨_,Pose.bill_stamp g (h.day g).toMatinee _ hx⟩

end Fair

/-- Label readouts needed at the slot. -/
structure Marks : Prop where
  straight (i q) (hq : q ∈ w.pose.S) : Pane.Straight (w.booth i q)
  owed (i q) (hq : q ∈ w.pose.S) :
    w.Reads q (w.view (n.ray i) (-(w.spoke i).x) q) (w.booth i q)
  old {r arm} (p : n.prev? = some (r,arm)) (q) (hq : q ∈ w.pose.S) :
    w.Reads q (w.view r w.s.parent q) (w.foyer r q)

omit [Request] [Design] [Forecast] [Size] [Socket] in
theorem lifts_top : Lifts Forge.top := by
  apply LiftsOn.pi
  intro i
  have h : Lifts (fun x : Pnt => x) := .id
  fin_cases i
  · exact LiftsOn.const 0
  · exact h.apply 0
  · exact h.apply 1
  · exact h.apply 2

omit [Request] [Design] [Forecast] [Size] [Socket] in
theorem lifts_read [Pane.Factory] {U : Set Pnt} {l : Pnt → Bench}
    (h : ∀ t ∈ U, Pane.Straight (l t))
    (g : LiftsOn (fun t => (l t).g) U) (p : LiftsOn (fun t => (l t).p) U)
    {y} (hy : LiftsOn y U) :
    LiftsOn (fun t => (l t).read (y t)) U := by
  have q : LiftsOn (fun t => (l t).q) U :=
    ((p.apply 0).inv fun t ht => (h t ht).ne).smul p
  obtain ⟨u,_,_,e⟩ := Pane.Factory.lifts_bench h g q
  have uc : LiftsOn (fun t => (l t).complexU) U :=
    .matrix fun i j => (u.entry i j).ofK
  refine LiftsOn.pi (fun i => ?_)
  have r : LiftsOn (fun t => EE.raise (l t).complexU ((l t).h i)) U :=
    (uc.mul (e.apply i)).mul uc
  exact .mul (.const _) (.sum fun j _ => .sum fun k _ => .mul (r.entry j k) (hy.entry j k))

namespace Fair
variable {w} (h : w.Fair) [FrameTheory] (g : Ground o)
include g

omit [Request] [Design] [Forecast] [Size] [Socket] [FrameTheory] [Zoom] g in
theorem lifts_fix₂ {A R B S C T D U : Type} [Reps A R] [Reps B S] [Reps C T] [Reps D U]
    (f : A → B → C → D) (hf : Lifts fun p : A × B × C => f p.1 p.2.1 p.2.2)
    (a b) : Lifts (f a b) :=
  let t : Lifts (fun x : C => (a,b,x)) := .pair (.const _) (.pair (.const _) .id)
  hf.comp t (fun _ _ => Set.mem_univ _)

omit [Socket] in
theorem lifts_graver (w : Wager o n) (i) : Lifts (fun q => (w.booth i q).p) := by
  have b := lifts_fix₂ o.a.bell g.atlas.bell w.s.cell ((n.ray i).put w.pay)
  exact b.congr fun _ _ => bell_put o.a w.s.cell (n.ray i) w.pay _

variable [Pane.Factory] [ScopeGlass.LensTheory]
include h

theorem lab (m : w.Marks) (i) {y} (hy : LiftsOn y w.room.area) :
    LiftsOn (w.room.lab (w.freq i) y) w.room.area := by
  let l := fun x => w.booth i (Forge.top x)
  have p := lifts_top.mono (Set.subset_univ w.room.area)
  have q : LiftsOn (fun x => (l x).p) w.room.area :=
    (lifts_graver g w i).comp p (fun _ _ => Set.mem_univ _)
  have t : LiftsOn (fun x => (l x).g) w.room.area :=
    (g.law w.s.cell).lifts_M.comp p (fun _ hx => h.patch g (w.top_in hx))
  refine (lifts_read (fun x hx => m.straight i _ (w.top_in hx)) t q hy).congr ?_
  intro x hx
  have e := h.income g i (w.top_in hx)
  rw [incoming, apr_top] at e
  rw [Patch.lab, e]

theorem stage [Wire] [ArcTheory] (m : w.Marks) : w.Stage where
  lab_lifts := h.lab g m
  axial := h.axial g
  freq := h.freq g
  rent := h.rent g
  sum _ := h.single g
  sum_old := h.plus g
  view i q hq := by rw [h.income g i hq]; exact m.owed i q hq
  old p q hq := by rw [h.old g _ hq]; exact m.old p q hq

end Fair

/-! ## Ward identities -/

theorem stripe {f} (hf : Packs o w.pod 0 f) :
    Stripe o w.showtime w.rent.key f where
  has := hf.cabin.has
  symm := hf.cabin.symm
  cart := CartInt.zero
  label hc ne := (hf.supp hc ne).1

namespace Fair

variable {w} (h : w.Fair)
variable [FrameTheory] [ArcTheory] [Pane.Factory] [ElemTheory] (g : Ground o)
include h g

theorem covering {f} (hf : Packs o w.pod 0 f) (k) :
    w.pose.space.Local (w.pose.take k w.rent f) :=
  let c : w.pose.Washed w.showtime (wash b) w.rent :=
    w.pose.cash_washed g (h.day g) (jingle g w)
  fun _ hx => ⟨_,(h.clear g).take_hol (w.stripe hf) c hx _⟩

variable [FourierTheory] [IntegrationTheory] [Forge.Smith]

theorem central [Cal.ZoomTheory] : w.Central :=
  let hp : w.pose.Bent w.rent := w.pose.cash_bent g (h.day g).toMatinee _
  { metro hf := h.covering g hf _
    dens hf := h.covering g hf _
    linear hf := (h.clear g).lin (w.stripe hf) hp
    div hf hd _ := (h.clear g).div (w.stripe hf) hp hd }

end Fair

/-! ## Debt and fresh leg -/

abbrev rentBack (i) := w.rent - w.leg i
abbrev roles (i) (z : Bool) := if z then w.rentBack i else w.leg i
abbrev receipt (i q) := w.view (n.ray i) (-(w.spoke i).x) q

structure Offer (i : Leg n.kind) (d : IOU) (f : Spark) : Prop where
  ready : w.pod.Ready d
  tender : Tender b n.date.val f
  paid (q) (hq : q ∈ w.pose.S) :
    KC.phase (-(w.rentBack i).phi q) •
        (lay o n w.s w.t i d).seats (w.pose.d q) (w.rentBack i).key =
      (o.vignette.view (w.pose.X q) (w.rentBack i).key.1).emit (w.atTV d (w.apr q))

/-- Tested equations on a two-player sample. -/
structure Clip (i : Leg n.kind) (d : IOU) (f : Spark) : Prop where
  test : (w.kBar i d f).HardTest w.room.w {false}
  slice (j q) (hq : q ∈ w.pose.S) :
    SW.Slice axis ((w.kBar i d f).y {j} q)
  four (q) (hq : q ∈ w.pose.S) :
    (w.booth i q).rest ((w.kBar i d f).F {true} q) = 0
  debt (q) (hq : q ∈ w.pose.S) :
    (w.booth i q).read ((w.kBar i d f).y {true} q) =
      w.atTV d (w.apr q)
  lab (q) (hq : q ∈ w.pose.S) (hr : q 3 = o.a.s w.s.cell n) :
    (w.booth i q).read ((w.kBar i d f).y {false} q) =
      f (mark o.a w.s.cell (n.ray i) (w.pose.ξ q) (w.pose.p q) (w.tv 1))

abbrev cast (e f price) := (w.caravan e f).cast price

/-- Recovery ingredients specific to the wage. -/
structure Box : Prop extends w.Marks where
  clip {i d f} (h : w.Offer i d f) : w.Clip i d f
  feature {e r a f} (he : dims.Feature e) (p : n.prev? = some (r,a))
    (hf : ∀ i, Tender b n.date.val (f i)) :
    (w.cast e f 0).Block Finset.univ (w.foyer r)

omit [Socket] in
theorem role_labels (i) :
    (fun z => (w.roles i z).key) = fun z => bif z then -w.stamp i else w.stamp i := by
  funext z; cases z
  · rfl
  · exact zero_sub _

namespace Fair

variable {w} (h : w.Fair) {i : Leg n.kind} {d : IOU} {f : Spark}
include h

theorem reciprocal (p : w.Offer i d f) : w.Reciprocal i d f :=
  h.oar.pair i p.ready p.tender

theorem nugget (p : w.Offer i d f) :
    Nugget o w.showtime (w.pairPack i d f) (fun z => (w.roles i z).key) :=
  w.role_labels i ▸ (h.reciprocal p).gemmed.toNugget

variable [FrameTheory] [ArcTheory] [ElemTheory] (g : Ground o)
include g

theorem printed (i) : w.pose.Printed w.showtime (wash b) (w.roles i) := by
  have s : w.pose.Posts w.showtime (w.spoke i).page :=
    fun _ hq => (h.speaks g i hq).entry
  have t := w.pose.return_printed g (h.day g) (jingle g w) s
  rw [w.bill] at t
  exact t

omit [ArcTheory] [ElemTheory] in
theorem mark (i) {x} (hx : x ∈ w.room.area) :
    Aurora.mark o.a w.s.cell (n.ray i) (w.pose.ξ (Forge.top x)) (w.pose.p (Forge.top x))
      (w.tv 1) = w.here i x :=
  w.pose.mark_eq g (h.patch g (w.top_in hx)) rfl (w.tv 1)

variable [Pane.Factory] [ScopeGlass.LensTheory]
variable [FourierTheory] [IntegrationTheory] [Forge.Smith]

theorem two (o' : w.Box) (p : w.Offer i d f) : w.Two i d f := by
  let a := w.kBar i d f
  have ne : ({false} : Finset Bool).Nonempty := Finset.singleton_nonempty _
  have pn := h.nugget p
  have pp := h.printed g i
  have pc := h.clear g
  have estimates : a.Estimates (wash b) := pp.estimates pc pn
  have clip := o'.clip p
  exact {
    hot := pp.hot pc pn
    equations := pp.equations pc pn
    slice := clip.slice
    four := fun q hq => by rw [h.income g i hq]; exact clip.four q hq
    debt := fun q hq => by rw [h.income g i hq]; exact clip.debt q hq
    primary := estimates.recover ne clip.test (by
      intro J j hn
      have t := Finset.card_lt_card j
      rw [Finset.card_singleton] at t
      exact (not_le.mpr t (Finset.card_pos.mpr hn)).elim)
    lab := fun x hx hr => by
      have e := clip.lab _ (w.top_in hx) hr
      rw [← h.income g i (w.top_in hx), h.mark g i hx, incoming, apr_top] at e
      exact e
  }

end Fair

/-! ## The two payments -/

omit [Socket] in
theorem normalize {r a} (p : n.prev? = some (r,a)) :
    w.s.normer n = -(2 * Flint.fee o.a w.s.cell r w.s.parent) / o.a.freq n ^ 3 := by
  rw [Session.normer, Session.scribe, p]; rfl

namespace Fair

variable {w} (h : w.Fair) [FrameTheory] (g : Ground o)
include h g

variable {e : Edge n.kind} {f : Part → Spark} {r : Ray b.page} {arm : Bool}

theorem out (e f price) {x} (hx : x ∈ w.room.area) :
    (w.cast e f price).out (Forge.top x) = w.pennon e f x :=
  Finset.sum_congr rfl (fun _ _ =>
    congrArg (fun c : KC => c • _) (Finset.prod_congr rfl
      (fun i _ => congrFun (congrArg (f i) (h.mark g (dims.hit e i) hx)) _)))

variable [Wire] [ArcTheory]

/-- Full momentum agrees up to the axial fee at an edge
paying a parent. -/
theorem fee_old (he : dims.Feature e) (p : n.prev? = some (r,arm))
    (f) (q) (hq : q ∈ w.pose.S) :
    Price (-b.i 51) ((w.caravan e f).bar.Hz Finset.univ q - (w.foyer r q).p) := by
  rw [Caravan.Hz_row]
  change Price _ ((w.full e).hz q - _)
  rw [h.plus g he p]
  have eq : (w.parent r).hz q = (w.foyer r q).p := Set.indicator_of_mem hq _
  rw [← eq]
  change Price _ (w.rent.hz q + _ - _)
  rw [add_sub_cancel_right, w.rent_cash, w.pose.cash_hz _ hq]
  intro i
  rw [Pi.single_apply]
  split
  · exact (jingle g w).mono (by eprice [b.yr.pos])
  · exact Price.zero

variable (c : Counter o)
include c

theorem pair (box : w.Box) (he : dims.Feature e) (p : n.prev? = some (r,arm))
    (hf : ∀ i, Tender b n.date.val (f i)) (q) :
    (w.cast e f q).Pair r w.s.parent :=
  let t := h.festive g e hf
  { toHard := t.here.hard h.not_star (h.roll he p f) (c.cleared _ t) q
    prev := ⟨arm,p⟩
    small := parent_small _
    visible := (h.fits.pair p).2
    ne := (h.fits.pair p).1
    feature := he
    fee := h.fee_old g he p f
    block := by
      have hp := box.feature he p hf
      exact ⟨hp.full,hp.four,hp.read⟩ }

variable [Pane.Factory] [FourierTheory] [IntegrationTheory] [Forge.Smith] [ScopeGlass.LensTheory]

theorem fresh (he : ¬ dims.Feature e) (hf : ∀ i, Tender b n.date.val (f i)) :
    w.New e f := by
  let t := h.festive g e hf
  have hm := c.cleared _ t
  exact {
    hot := t.here.hot g
    equations := t.here.equations g
    solves := fun _ ne hi =>
      hm.solve (Caravan.ride_small ne (by simpa only [Flint.Cast.univ,Finset.card_univ]))
    slice := fun _ hn hp => hm.full hn hp (t.here.no_pole h.not_star hn hp)
    four := fun i x hx => by
      rw [h.income g _ hx]
      exact (hm.co i (h.brake he f)).four x hx
    lab := fun i x hx => by
      rw [h.income g _ hx]
      exact (hm.co i (h.brake he f)).read x hx
  }

theorem verified [ElemTheory] [Cal.ZoomTheory] (box : w.Box) (fl : Flint.Works o.a) :
    w.Verified where
  stage := h.stage g box.toMarks
  central := h.central g
  two _ {_ _} hd hf paid := h.two g box ⟨hd,hf,paid⟩
  new he hf := h.fresh g c he hf
  old {e r a f q} he hr hf price x hx := by
    have here := h.festive g e hf
    have read := fl.reads (w.cast e f q) (c.bright _ here price)
    rw [w.normalize hr, h.old g _ (w.top_in hx), ← h.out g e f q hx]
    exact read.old (h.pair g c box he hr hf q) _ (w.top_in hx)

end Fair
end Wager

/-! ## Size of the normalization -/

namespace Mark

section
omit [Size] [Socket]

omit [Zoom] in
theorem parent {m : Menu} {n : Node m} (k : n.kind = .pair) :
    ∃ r a, n.prev? = some (r,a) := by
  cases n using Node.cases with
  | root j => cases j <;> cases k
  | kid r a _ _ => exact ⟨r,a,rfl⟩

theorem rate (n : Node b.page) :
    0 ≤ Flint.rate b n ∧ Flint.rate b n ≤ rubbing b / 8 := by
  have d : (n.date.val : ℝ) ≤ Rung.steps b.page := by
    exact_mod_cast Nat.lt_succ_iff.mp n.date.isLt
  constructor <;>
    eprice [b.yr.pos, d, Nat.cast_nonneg (α := ℝ) n.date.val, Rung.steps_bound b.page]

theorem room (b : Book) : b.i 15 ≤ rubbing b / 8 := by
  eprice [b.yr.pos]

end

open scoped ZoomCalc.Tablet

variable (fl : Flint.Works o.a) {n : Node b.page}
include fl

omit [Socket] in
theorem lifts (k : n.kind = .pair) :
    LiftsOn (fun s : Session o.a => s.normer n) {s | s.Eligible o.g n} := by
  obtain ⟨r,a,p⟩ := parent k
  have self : LiftsOn id {s : Session o.a | s.Eligible o.g n} := .id
  have d : LiftsOn (fun s : Session o.a => (s.cell,s.parent)) {s | s.Eligible o.g n} :=
    (Session.lifts_cell self).pair (Session.lifts_parent self)
  have t : LiftsOn (fun s : Session o.a => s.scribe n) {s | s.Eligible o.g n} := by
    refine ((fl.fee_lifts r).comp d (fun _ _ => Set.mem_univ _)).congr ?_
    intro s _
    change _ = s.scribe _
    rw [Session.scribe, p]
    rfl
  exact (LiftsOn.mul (.const _) t).neg.div (.const _) (fun _ _ => pow_ne_zero _ (fl.freq n).ne_zero)

omit [Socket] in
theorem value (k : n.kind = .pair) {s : Session o.a} (h : s.Eligible o.g n) :
    Low (rubbing b) (s.normer n) ∧ Price (-rubbing b) (s.normer n) := by
  obtain ⟨r,a,p⟩ := parent k
  obtain ⟨z,v⟩ := h.fits.pair p
  have works : o.a.works s.cell r.node.job := (Caravan.prev_job p).symm ▸ h.works
  obtain ⟨hi,lo⟩ := fl.fee works (Wager.parent_small s) v z
  have two : ExactPrice 0 (2:K) := by
    simpa only [map_ofNat] using ExactPrice.real (c := 2) (by norm_num)
  have n3 := (fl.freq n).pow 3
  rw [Nat.cast_ofNat] at n3
  rw [Session.normer, Session.scribe, p]
  have u := room b
  obtain ⟨a,d⟩ := rate n
  obtain ⟨a',d'⟩ := rate r.node
  exact ⟨
    ((two.low.mul lo).neg.div n3.price n3.ne_zero).mono (by linarith only [u,a,d,a',d']),
    ((two.price.mul hi).neg.div n3.low).mono (by linarith only [u,a,d,a',d'])⟩

theorem mine (chest : ∀ w : Wager o n, w.s.Eligible o.g n → ∃ Y, w.Success Y) :
    Mine o n where
  chest := chest
  lifts := lifts fl
  lifts_inv k := (lifts fl k).inv fun _ h => (value fl k h).1.ne_zero
  low k _ h := (value fl k h).1
  price k _ h := (value fl k h).2

end Mark

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore
