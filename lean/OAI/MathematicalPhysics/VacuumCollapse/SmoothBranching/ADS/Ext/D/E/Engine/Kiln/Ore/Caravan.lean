module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Flint.Flint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Glove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Mint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineClimate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Through one coherent transaction (F D5, D7–8, D10)

* The source spark and the bar of payments (one angle per subset).
* Codes charged to the proper pieces. Their recognitions follow from
  the common head digit, and invoice accounting explains their sums.
* Geometric accounting in the harder case of making the transition
  to a G label. Here the pilot estimates are applied after establishing
  the momentum preparation *also at the slower scale*.

* When an edge is exposed, get a whole pose, with clearance for every leaf.
* In a secular transition listen on a spot. There the current is entirely
  due to the metric correction unless every leaf (of the edge we are
  preparing to charge to) is present together at that pulse. Conversely,
  if the full-charge metric correction reaches some point, then at least
  at **some** pulse all the leaves are there. This analysis uses the wafer
  and full support information; in particular it works after slots are
  combined at a single Cartesian frequency.
* Thus for the transition's pre-correction bills (`Mint`) and for
  the star estimates (`Night`) we reduce to the recovery of solves
  (`Counter`) through these exposed positions.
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

/-- A pose, one show, one edge, one chit (repeated with visibility).
We will launch each spark at that leg only. -/
structure Caravan (o : Office b) extends Pose o where
  showtime : Show o.toJar
  sample : Sample b.page Part
  edge : Edge n.kind
  x : Chit b.page K
  L : Part → Spark

namespace Caravan

variable (t : Caravan o)

abbrev ask := t.n.ask t.edge
abbrev ray := t.ask.hit
abbrev key := leg t.c t.ask t.x
abbrev chip (i : Part) := (t.ray i).cap t.x
abbrev leaf (i : Part) := (t.ray i).put t.x

abbrev leg (i : Part) := t.toPose.ray (t.ray i) (t.chip i)
abbrev lane (I : Finset Part) := ∑ i ∈ I, t.leaf i
abbrev row (I : Finset Part) := ∑ i ∈ I, t.leg i
abbrev code (I : Finset Part) := (t.row I).key.1
abbrev full := t.row Finset.univ
abbrev bar := t.toPose.bar t.sample t.leg
abbrev cash := t.x (t.n.date, .cash)
abbrev mark (i : Part) (q : K4) :=
  Aurora.mark o.a t.c (t.ray i) (t.ξ q) (t.p q) (t.tv 1)

def cast (price : Part → ℝ) : Flint.Cast o.a where
  toBar := t.bar
  c := t.c
  ask := t.ask
  x := t.chip
  f i q := t.L i (t.mark i q)
  price := price

/-- The arrival hypothesis, for calculating local payments. -/
structure Here : Prop extends t.Day t.showtime where
  nugget : Nugget o t.showtime t.sample (fun i => (t.leg i).key)
  works : o.a.works t.c t.n.job
  head : t.x (t.n.date, .head) = 1
  dated : t.n.Dated t.x
  small : Bazaar.Small b t.x
  post (i) : t.Posts t.showtime (t.leaf i)

section
omit [Socket]

theorem bill_leaf (i) : t.bill (t.leaf i) = t.leg i := by
  have eq : t.leaf i = (t.ray i).put (t.chip i) := by
    ext s : 1
    rw [leaf, Ray.put_apply, Ray.put_apply, ((t.ray i).visible t.x).eq]
  rw [eq, t.bill_put rfl ((t.ray i).visible t.x)]

theorem row_lane (I) : t.row I = t.bill (t.lane I) := by
  simp only [row, lane, map_sum, bill_leaf]

theorem code_rect (I) : (t.code I).1 = rect (t.lane I) := by rw [code, row_lane]; rfl

theorem code_erase (i) :
    t.code (Finset.univ.erase i) = t.full.key.1 - (t.leg i).key.1 := by
  have h := Finset.sum_erase_eq_sub (f := t.leg) (Finset.mem_univ i)
  exact congrArg (fun x => x.key.1) h

theorem visible (i) : (t.ray i).Visible (t.chip i) := Ray.visible _ _
end

namespace Here

variable {t} (h : t.Here)
include h

theorem chip_head (i) : t.chip i (t.n.date,.head) = 1 :=
  (ite_eq_left (show (t.ray i).Sees (t.n.date,.head) from ⟨le_rfl,trivial⟩)).trans h.head

theorem chip_ne (i) : t.chip i ≠ 0 := fun e =>
  zero_ne_one ((congrFun e _).symm.trans (h.chip_head i))

theorem chip_small (i) : Bazaar.Small b (t.chip i) :=
  Fund.Has.cap (F := Fund.fixed _ _) h.small _

theorem posts (I) : t.Posts t.showtime (t.lane I) :=
  Pose.Posts.sum h.toDay I (fun i _ => h.post i)

theorem piece [Wire] {I} (hne : I.Nonempty) (hp : I ≠ Finset.univ) :
    (t.code I).1 ≠ 0 ∧
    ((t.code I).Single ↔ I.card = 1 ∨ (Iᶜ.card = 1 ∧ t.ask.carry t.x = 0)) ∧
    ((t.code I).Pole ↔ t.n.kind = .star ∧ (I = dims.half ∨ I = dims.halfᶜ)) :=
  Wire.law.piece_edge t.ask t.x h.dated (h.head.trans_ne one_ne_zero) I hne
    (by rw [Finset.nonempty_iff_ne_empty]; simpa using hp) (t.code_rect _)

variable [FrameTheory] (g : Ground o)
include g

theorem clear [ArcTheory] [Pane.Factory] : t.Clear t.showtime (wash b) :=
  Pose.clear g h.toMatinee h.sound

theorem printed [ArcTheory] : t.Printed t.showtime (wash b) t.leg := by
  simpa only [bill_leaf] using h.toDay.printed g h.post

section
variable [ArcTheory] [Pane.Factory] [FourierTheory] [IntegrationTheory]

theorem hot : t.bar.Hot (wash b) :=
  (h.printed g).hot (h.clear g) h.nugget

variable [Forge.Smith]

theorem equations : t.bar.Equations :=
  (h.printed g).equations (h.clear g) h.nugget

theorem estimates : t.bar.Estimates (wash b) :=
  (h.printed g).estimates (h.clear g) h.nugget

theorem bright {price} (pr : ∀ i, Price (price i) (t.L i))
    (lead : ∀ i q, q ∈ t.S → Price (price i + b.i 13)
      (t.bar.y {i} q - SW.writeTT ((t.cast price).lot i q).h (t.L i (t.mark i q)))) :
    (t.cast price).Bright where
  works := h.works
  patch _ hq := (h.place hq).patch
  hot := h.hot g
  math := h.estimates g
  bg _ _ := rfl
  x := h.chip_small
  visible := t.visible
  head := h.chip_head
  note _ _ hq := Set.indicator_of_mem hq _
  launch i _ _ := pr i _
  lead := lead

end

theorem jingle : Price 0 (t.jingle t.cash) :=
  t.jingle_price g ((h.small _).2.mul g.atlas.tariff.cash_price |>.mono (by eprice [b.yr.pos]))

end Here

theorem Hz_row (I) : t.bar.Hz I = (t.row I).hz :=
  (Pose.Row.hz_sum ..).symm

section
omit [Size] [Socket]

omit [Zoom] in
theorem prev_job {m : Menu} {n : Node m} {r arm} (p : n.prev? = some (r,arm)) :
    r.node.job = n.job := by
  cases n using Node.cases <;> cases p; rfl

variable [Wire]

theorem owned_invoice {m : Menu} (r : Ask m) (x : Chit m K) :
    Slate.Owned (r.invoice x) r.node.job := by
  intro l hl
  rcases Wire.law.invoice_in r x l hl with h | ⟨_,h⟩
  · rw [h]
  · exact prev_job h

theorem copy_invoice {m : Menu} (r : Ask m) (x : Chit m K) (kind : r.node.kind ≠ .cut) :
    Slate.copy (r.invoice x) = 0 :=
  (Wire.law.wing_copy (Wire.law.invoice_in r x)
    (y := r.invoice x) (z := 0) (fun _ h => (h rfl).elim)
    ((Wire.law.rect_invoice r x).trans (map_zero rect).symm) kind).trans (map_zero _)

end

omit [Socket] in section

theorem full_bill (hy : t.ask.carry t.x = 0) :
    t.full = t.bill (t.ask.invoice t.x) := by
  rw [full, row_lane, Ask.invoice_eq, hy, sub_zero]

theorem payment [Wire] [ArcTheory] [FrameTheory] (g : Ground o)
    (m : t.Matinee) (w : o.a.works t.c t.n.job) (kind : t.n.kind ≠ .cut) :
    t.full = t.toPose.cash t.cash + t.bill (t.ask.carry t.x) := by
  have k : (t.bill (t.ask.invoice t.x)).key = 0 :=
    Prod.ext (wire_eq_zero.mpr (Wire.law.rect_invoice ..)) (copy_invoice _ _ kind)
  have e := t.bill_cash g m w (owned_invoice _ _) k
  rw [Wire.law.cash_invoice, Ask.invoice_eq, map_sub] at e
  rw [full, row_lane]
  exact sub_eq_iff_eq_add.mp e

end

end Caravan

/-! ## The transition

Treat D10 on an exposed cut slot, given the singleton leads, solves, and
slower-carrier calibration. The target G momentum must be computed at
its own scale, not the fast scale of a leaf. For this we use the *phase*
error on the invoice — with analytic width it gives a momentum error. -/

namespace Sun

open Elastic Elastic.Taylor Trade G.Head G.Lyre Band Band.Pre

variable (s : Sun o)

abbrev invoice := s.ask.invoice s.x
abbrev money := s.x (0,.cash)
abbrev pool := 2*K.pi * o.g.pool s.t.pool * s.z

def caravan (S : Set K4) (tv : TV) : Caravan o where
  c := s.c
  n := s.ask.node
  S := S
  tv := tv
  edge := s.ask.edge
  x := s.x
  L := s.L
  sample := s.sample
  showtime := s.showtime

omit [Socket] in section
theorem carry : s.ask.carry s.x = 0 := by
  rw [Ask.carry]
  rfl

theorem chip_eq : s.sample.grit o.rig Finset.univ = s.chip := rfl

namespace Right

variable {s} (h : s.Right)
include h

theorem target : s.t.copy s.x = s.spoke s.t.hue := by
  rw [spoke, Target.spoke, Pi.single_eq_same]
  change ((_,_),_) = _
  rw [h.order.knot, h.order.tick, h.order.mask]

variable [Wire]

theorem cut_eq : Slate.cut s.t s.invoice = s.x :=
  (Wire.law.cut_invoice ..).trans ((ite_eq_left rfl).trans h.order.dated.eq)

theorem copy : Slate.copy s.invoice = s.spoke := by
  rw [Wire.law.copy_owned (Caravan.owned_invoice s.ask s.x)]
  change (Pi.single s.t.hue (s.t.copy (Slate.cut _ s.invoice)) : G.Head.Score _ K) = _
  rw [h.cut_eq, h.target, spoke, Target.spoke, Pi.single_eq_same]

end Right

variable (S : Set K4) (tv : TV)

theorem full : (s.caravan S tv).full = (s.caravan S tv).bill s.invoice :=
  Caravan.full_bill _ s.carry

theorem full_key [Wire] (h : s.Right) : (s.caravan S tv).full.key = s.label := by
  rw [s.full]
  exact Prod.ext (wire_eq_zero.mpr (Wire.law.rect_invoice ..)) h.copy

theorem key_full : (s.caravan S tv).full.key = s.line Finset.univ := by
  rw [Caravan.full, Caravan.row, Pose.Row.key_sum]
  rfl

theorem line_full [Wire] (h : s.Right) : s.line Finset.univ = s.label :=
  (key_full s ∅ 0).symm.trans (s.full_key _ _ h)

end

/-- One exposed pose. -/
structure World (s : Sun o) (σ : Skin b.page) (S : Set K4) (tv : TV) : Prop where
  right : s.Right
  here : (s.caravan S tv).Here
  cal {q} : q ∈ S → Calibration s σ ((s.caravan S tv).p q)

namespace World
variable {s} {S : Set K4} {tv : TV} {σ : Skin b.page}
local notation "t" => s.caravan S tv

variable [FrameTheory]

/-- The G loan phase in the pose. -/
abbrev loan (s : Sun o) (g : Ground o) (p) :=
  g.sprite.speaks s.t.hue s.t.pool (s.spoke s.t.hue) p

variable (h : World s σ S tv) (g : Ground o)
include h g

theorem tone : g.sprite.Tone (o.a.y s.c) s.t.hue :=
  g.atlas.tone _ h.here.works

theorem pulse_price {q} (hq : q ∈ S) : Price 0 ((t).ξ q) := by
  have p := g.atlas.pulse s.c s.ask.node.job
  have p0 : Price 0 (o.a.pulse s.c s.ask.node.job) := by
    apply Price.of_abs_le Price.one
    rw [abs_of_nonneg (by linarith [p.1]), abs_one]
    linarith [p.2]
  change Price 0 (o.a.pulse (t).c (t).n.job) at p0
  simpa using (h.here.place hq).pulse.price.add p0

/-- Cash offset of this pose. -/
abbrev cash (s : Sun o) (S : Set K4) (tv : TV) :=
  (s.caravan S tv).toPose.cash s.money

theorem cash_p {q} (hq : q ∈ S) :
    Price (0.1*b.d)
      (s.money*b.mz*Atlas.unit b*(t).p q 1 - (cash s S tv).phi q) := by
  have hp := (h.here.place hq).patch
  have link := Pose.link (a := (t).toPose) g hp
  have e : s.money*b.mz*Atlas.unit b*(t).p q 1 - (cash s S tv).phi q =
      s.money * (b.mz*Atlas.unit b) * ((t).p q 1 - o.a.ax (t).c * q 0) := by
    rw [cash, (t).cash_phi g _ hp]
    unfold Pose.jingle Atlas.ax Touch.Chart.frequency Glass.C Atlas.unit
    ring
  rw [e]
  exact (((h.here.small (0,.cash)).2.mul g.atlas.tariff.cash_price).mul
    (link.drift (link.vert (h.pulse_price g hq))).2).mono (by
      have : -(b.i 4) + -(b.i 0) ≥ -(0.1*b.d) := by eprice [b.yr.pos]
      linarith only [this,g.atlas.tariff.d])

omit [Request] [Design] [Forecast] [Size] [Socket] [FrameTheory] g h in
private theorem split_hol {A B C : Type} [Arcs A] [Arcs B] [Arcs C]
    {f : A → B → C} {B₀ : Set B}
    (h : Hol (Function.uncurry f) (Set.univ ×ˢ B₀)) (x : A) :
    Hol (f x) B₀ :=
  h.comp ((Hol.const x).pair .id) (fun _ hy => ⟨Set.mem_univ _,hy⟩)

theorem loan_hol {q} (hp : q ∈ Glass.patch) :
    Hol (fun z => loan s g ((t).p z)) (disc 0 q) := by
  have p : Hol (t).p (disc 0 q) :=
    (split_hol (g.atlas.meter.hol_send (t).c) ((t).tv 0)).mono (Pose.patch_disc hp)
  exact ((h.tone g).hol s.t.pool (s.spoke s.t.hue)).comp p (fun _ hz =>
    (Pose.link (a := (t).toPose) g (Pose.patch_disc hp hz)).pocket)

theorem loan_dif [ArcTheory] {q} (hp : q ∈ Glass.patch) (v) :
    difZ (fun z => loan s g ((t).p z)) q v =
      difZ (loan s g ∘ (o.a.lensAt s.c).port) ((t).r q) v := by
  have hi : HolAt (t).r q :=
    ⟨0, (Pose.r_hol g).mono (Pose.patch_disc hp)⟩
  have ho : HolAt (loan s g ∘ (o.a.lensAt s.c).port) ((t).r q) := by
    have hr := Pose.r_patch (a := (t).toPose) g hp
    refine ⟨0, ((h.tone g).hol ..).comp ?_ ?_⟩
    · exact (g.atlas.lit s.c).hol.mono (Pose.patch_disc hr)
    · intro z hz
      rw [← g.atlas.y_eq]
      exact (g.atlas.lit s.c).into (Pose.patch_disc hr hz)
  have e : (fun z => loan s g ((t).p z)) =ᶠ[nhdsZ q]
      (fun z => (loan s g ∘ (o.a.lensAt s.c).port) ((t).r z)) :=
    ⟨0, fun z hz => (congrArg _ (Pose.port g (Pose.patch_disc hp hz))).symm⟩
  rw [difZ_congr e, ho.difZ_comp hi, Pose.r_dif g hp]

omit g [FrameTheory] in
theorem posted : (t).Posts (t).showtime s.invoice := by
  have z : s.invoice = (t).lane Finset.univ := by
    rw [invoice,Ask.invoice_eq,s.carry,sub_zero]
    rfl
  rw [z]; exact h.here.posts _

theorem full_hol {q} (hq : q ∈ S) :
    Hol (t).full.phi (disc 0 q) := by
  rw [s.full]
  refine (((Pose.split (g.atlas.hol (t).c) s.invoice).mono (Set.subset_univ _)).add
    (.const ((t).tv 0 * o.a.timer (t).c s.invoice))).congr ?_
  intro z hz
  have link := Pose.link (a := (t).toPose) g (Pose.patch_disc (h.here.place hq).patch hz)
  symm
  exact (((g.atlas.receipt h.here.works).ticket (h.posted.owned hq)).listen ..).trans
    (by rw [link.unroll, link.time])

variable [Wire]

theorem full_fee {q} (hq : q ∈ S) :
    Price (0.1*b.d) ((t).full.phi q - (cash s S tv).phi q - loan s g ((t).p q)) := by
  have e := (g.atlas.change h.here.works (h.posted.owned hq)).price
    (Pose.price_slate (h.posted.back h.here.toDay hq)) (h.pulse_price g hq)
    _ (Pose.link g (h.here.place hq).patch).pocket
  have l : Atlas.loan g.sprite (t).n.job s.invoice = loan s g := by
    change g.sprite.speaks _ _ (s.t.copy _) = _
    rw [h.right.cut_eq, h.right.target]
  have z : o.a.theme (t).c 0 ((t).ξ q) ((t).p q) = 0 := by simp [Atlas.theme, Atlas.note]
  rw [Atlas.tip, Wire.law.rect_invoice, z, sub_zero, Wire.law.cash_invoice, l,
    sub_right_comm] at e
  rw [sub_right_comm, s.full]
  rw [← sub_add_sub_cancel _ (s.money*b.mz*Atlas.unit b*(t).p q 1) _]
  exact e.add (h.cash_p g hq)

theorem momentum [ArcTheory] {q} (hq : q ∈ S) :
    Price 0 ((t).full.hz q -
      fun i => difZ (loan s g ∘ (o.a.lensAt s.c).port) ((t).r q) (Pi.single i 1)) := by
  have f : (t).Bent (t).full := by rw [s.full]; exact h.posted.bent g h.here.toDay
  have z : (t).Bent (cash s S tv) := (t).cash_bent g h.here.toMatinee _
  have hp := (h.here.place hq).patch
  have a := h.loan_hol g hp
  have d := ((h.full_hol g hq).sub ((t).cash_hol g s.money hp)).sub a
  have b0 : Price 0 ((cash s S tv).hz q) := by
    rw [cash, (t).cash_hz _ hq]
    intro i; rw [Pi.single_apply]; split
    · exact h.here.jingle g
    · exact Price.zero
  intro i
  rw [Pi.sub_apply, ← sub_add_sub_cancel _ ((cash s S tv).hz q i) _, ← add_sub_assoc, add_sub_right_comm]
  have pi : Price 0 (Pi.single i 1 : K4) := by
    intro j; rw [Pi.single_apply]; split
    · exact Price.one
    · exact Price.zero
  have p := ((d.mono (disc_anti (wash_pos b).le)).price_difZ_disc
    (fun _ hz => h.full_fee g (h.here.wide hq hz)) mem_disc_self pi).mono
      (show 0 ≤ _ by eprice [b.yr.pos])
  rw [((f.hol q hq).sub (z.hol q hq)).difZ_sub ⟨_,a⟩, (f.hol q hq).difZ_sub (z.hol q hq),
    f.grad q hq, z.grad q hq, h.loan_dif g hp] at p
  exact (by simpa using p : Price 0 _).add (b0 i)

omit [Size] [Socket] [Wire] [FrameTheory] h g in section

theorem cane_large (b : Book) : 10 * (b.d * Design.c 9.8) ≤ cane b := by eprice [b.yr.pos]

theorem cane_small (b : Book) : cane b ≤ (Rung.freq*b.d)/2 := by eprice [b.yr.pos]

end

variable [ArcTheory]

abbrev κ (s : Sun o) (σ : Skin b.page) (S : Set K4) (tv : TV) (q) :=
  s.scale σ ((s.caravan S tv).p q)

local notation "k" => κ s σ S tv

theorem hz_eye {q} (hq : q ∈ S) :
    Price (b.d * Design.c 9.8)
      ((k q)⁻¹ • (t).bar.Hz Finset.univ q - s.eye σ ((t).p q)) := by
  have hp := (h.here.place hq).patch
  have loan := ((h.cal hq).loan _ (h.tone g) _
    (Pose.r_patch (a := (t).toPose) g hp) (Pose.port (a := (t).toPose) g hp)).2
  rw [(t).Hz_row]
  refine Price.sub_trans ?_ loan
  rw [← smul_sub]
  exact (((h.cal hq).scale.inv.price).smul (h.momentum g hq)).mono
    (by linarith [cane_large b, show 0 ≤ b.d * Design.c 9.8 by eprice [b.yr.pos]])

theorem cut_cast (fl : Flint.Works o.a) {pr} (hard : ((t).cast pr).Hard) :
    ((t).cast pr).Cut (cane b) k where
  toHard := hard
  cut := rfl
  blank i q _ := h.right.white i _
  high := le_trans (by eprice [b.yr.pos]) (cane_large b)
  scale _ hq := (h.cal hq).scale
  slow q hq := by
    have e := fl.freq s.ask.node
    rw [Flint.rate, show s.ask.node.date.val = 0 from rfl, Nat.cast_zero, zero_add, one_mul] at e
    exact ((h.cal hq).scale.price.div e.low).mono (by
      linarith only [cane_small b, show b.i 12 - b.i 16 ≤ Rung.freq*b.d/2 by eprice [b.yr.pos]])
  fee _ hq := Price.sub_trans ((h.hz_eye g hq).mono (by eprice [b.yr.pos]))
    ((h.cal hq).eye.mono (by eprice [b.yr.pos]))

abbrev costPhase (s : Sun o) (g : Ground o) (S : Set K4) (tv : TV) (q) :=
  KC.phase ((s.caravan S tv).full.phi q - loan s g ((s.caravan S tv).p q) - s.pool)
abbrev tagPhase (s : Sun o) (S : Set K4) (tv : TV) (q) :=
  KC.phase ((cash s S tv).phi q - s.pool)

local notation "γ" => costPhase s g S tv
local notation "χ" => tagPhase s S tv

omit [ArcTheory] in
theorem price_phase {q} (hq : q ∈ S) : Price (0.1*b.d) (χ q - γ q) := by
  apply Price.phase_sub
  rw [sub_sub_sub_cancel_right, ← neg_sub]
  rw [sub_right_comm ((t).full.phi q)]
  exact (h.full_fee g hq).neg

omit [Wire] [ArcTheory] in
theorem fee_phase {q} (hq : q ∈ S) :
    γ q * KC.phase (-(t).full.phi q) = o.dyeG ((t).d q) s.spoke := by
  have hp := (h.here.place hq).patch
  have loan := ((h.cal hq).loan _ (h.tone g) _
    (Pose.r_patch (a := (t).toPose) g hp)
    (Pose.port (a := (t).toPose) g hp)).1
  apply mul_right_cancel₀ (show KC.phase (World.loan s g ((t).p q)) ≠ 0 from by simp)
  change _ = o.dyeG (s.seat 0 0 ((t).p q)) s.spoke * _
  unfold costPhase
  rw [← KC.phase_add, ← KC.phase_add]
  refine Eq.trans ?_ loan.symm
  congr 1
  unfold Sun.pool
  simp only [neg_mul]
  abel

abbrev current (s : Sun o) (σ : Skin b.page) (S : Set K4) (tv : TV) (q) :=
  KC.ofK (κ s σ S tv q / s.n ^ 3) • (s.caravan S tv).bar.pre Finset.univ q

local notation "F" => current s σ S tv

section
variable [Pane.Factory] [FourierTheory] [IntegrationTheory] [Forge.Smith] [Cal.ZoomTheory]

theorem ink_eq {q} (hq : q ∈ S) :
    s.ink σ (tv 1) ((t).ξ q) ((t).p q) = γ q • F q := by
  have hp : (t).bar.pre Finset.univ q = (t).take .density (t).full s.pre q :=
    (h.here.printed g).pre_eq (h.here.clear g) h.here.nugget Finset.univ_nonempty hq
  rw [current, hp, Pose.take, smul_comm, smul_smul (γ q), h.fee_phase g hq,
    s.full_key _ _ h.right, smul_smul]
  have sky : Sky.rest (tv 1) = (t).sky := by funext i; fin_cases i <;> rfl
  unfold Sun.ink Sun.seat
  rw [sky]
  rfl

end

theorem restore_trans {price q} (hq : q ∈ S)
    (p0 : Price (price - b.i 11) (F q))
    (p1 : Price (price + cane b / 2)
      (F q *ᵥ (t).bar.k (k q) Finset.univ q)) :
    Price (price + b.d * Design.c 9.7) (F q *ᵥ (KC.ofK ∘ s.eye σ ((t).p q))) := by
  have d : Price (b.d * Design.c 9.8)
      ((t).bar.k (k q) Finset.univ q - KC.ofK ∘ s.eye σ ((t).p q)) := by
    intro i
    simpa [Forge.Bar.k, Forge.cvec] using (h.hz_eye g hq i).ofK
  have e := p0.mulVec d
  rw [Matrix.mulVec_sub] at e
  have r : b.d * Design.c 9.7 + b.i 11 ≤ b.d * Design.c 9.8 := by eprice [b.yr.pos]
  have t0 : b.d * Design.c 9.7 ≤ 5 * (b.d * Design.c 9.8) := by eprice [b.yr.pos]
  rw [← sub_sub_cancel (F q *ᵥ (t).bar.k (k q) Finset.univ q) (F q *ᵥ (KC.ofK ∘ s.eye σ ((t).p q)))]
  exact (p1.mono (by linarith only [t0,cane_large b])).sub (e.mono (by linarith only [r]))

omit [Request] [Design] [Size] [Socket] [Wire] [FrameTheory] [Forecast] [ArcTheory] g h in
private theorem diff_scale (x : KC) (M) : diff (x • M) = x • diff M := by
  funext i
  fin_cases i
  · exact (mul_sub ..).symm
  · exact mul_left_comm ..

omit [ArcTheory] in
theorem restore_pair {pr} (bright : ((t).cast pr).Bright)
    {q} (hq : q ∈ S) (tag : Price (-b.i 11) s.pair)
    (fee : Price ((∑ i, pr i) + 100*b.i 11)
      ((2:KC) • diff (F q) +
        (∏ i, ((t).cast pr).color i q) • (KC.ofK ∘ s.pair))) :
    Price ((∑ i, pr i) + 100*b.i 11)
      ((2:KC) • diff (γ q • F q) +
        s.drop (tv 1) ((t).ξ q) ((t).p q) • (KC.ofK ∘ s.pair)) := by
  let z := ∏ i, ((t).cast pr).color i q
  have pz : Price (∑ i, pr i) z := Price.prod (fun i _ => bright.launch i q hq 0)
  have col : Price (-b.i 11) (KC.ofK ∘ s.pair) := fun i => (tag i).ofK
  have ep := ((h.price_phase g hq).mul pz).smul col
  have pc : Price 0 (γ q) := Price.phase _
  have bill := pc.smul fee
  rw [zero_add, smul_add, smul_comm _ (2:KC), ← diff_scale, smul_smul (γ q) z (KC.ofK ∘ s.pair)] at bill
  have r : 100*b.i 11 ≤ 0.1*b.d + -b.i 11 := by eprice [b.yr.pos]
  have out := bill.add (ep.mono (by linarith only [r]))
  rw [add_assoc, ← add_smul, ← add_mul, add_sub_cancel] at out
  exact out

theorem bill [Pane.Factory] [FourierTheory] [IntegrationTheory]
    [Forge.Smith] [Cal.ZoomTheory] (fl : Flint.Works o.a)
    {pr} (bright : ((t).cast pr).Bright) (hard : ((t).cast pr).Hard)
    {q} (hq : q ∈ S) :
    Bill s σ pr (tv 1) ((t).ξ q) ((t).p q) := by
  have read := fl.reads _ bright
  obtain ⟨p,u,l⟩ := read.cut (h.cut_cast g fl hard) q hq
  have pc : Price 0 (γ q) := Price.phase _
  constructor <;> rw [h.ink_eq g hq]
  · exact (((h.here.equations g).pre_symm Finset.univ_nonempty q hq).smul _).smul _
  · exact (pc.smul p).mono (le_of_eq (zero_add _).symm)
  · rw [Matrix.smul_mulVec]
    exact (pc.smul (h.restore_trans g hq p u)).mono (le_of_eq (zero_add _).symm)
  · exact h.restore_pair g bright hq (read.priceTag rfl) l

end World
end Sun

/-! ## Payment on the proper pieces -/

namespace Caravan

open Elastic Elastic.Taylor Elastic.Taylor.Oven Flint.Cast

variable (t : Caravan o)

/-- Edge not paying a slower hard ticket. -/
def Brake : Prop := t.n.kind ≠ .cut ∧ t.ask.carry t.x = 0

/-- Pieces where we expect to solve all equations. -/
def Ride (I : Finset Part) : Prop :=
  I.Nonempty ∧ I ≠ univ ∧ (t.Brake → I.card + 2 ≤ univ.card)

abbrev seat (i) := (t.cast 0).lot i
abbrev freq := (t.cast 0).n

/-- The recovered hard equations through proper channels (including
gauge data in the pole case). -/
structure Cleared : Prop where
  solve {I} (h : t.Ride I) : t.bar.Solves I
  full {I} (hn : I.Nonempty) (hp : I ≠ univ) (ax : ¬(t.code I).Pole) :
    (t.cast 0).Full I
  virtual {I} (h : mid I) : t.bar.Virtual (b.i 35) t.freq I
  gauge {I q} (h : mid I) (pole : (t.code I).Pole) (hq : q ∈ t.S) :
    ∃ r, Price (b.i 12) (t.bar.k t.freq I q - r) ∧
      SW.Slice ((t.bar.g q)⁻¹ *ᵥ r) (t.bar.y I q)
  co (i) (brake : t.Brake) :
    (t.cast 0).Block (univ.erase i) (t.seat i)

section
omit [Size] [Socket] [Zoom] [Forecast]

theorem many : 4 ≤ univ.card := by
  rw [univ, Finset.card_univ, ZMod.card]
  exact le_trans (by decide) dims.big

theorem mid_ne {I} (h : mid I) : I.Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide) h.1)

theorem proper {I : Finset Part} (h : I.card + 2 ≤ univ.card) : I ≠ univ :=
  fun e => (Nat.not_succ_le_self univ.card) (by rw [e] at h; exact (Nat.le_succ _).trans h)

theorem erase_ne (i : Part) : (univ.erase i).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i)]
  exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) many)

theorem erase_proper (i : Part) : univ.erase i ≠ univ :=
  fun e => Finset.notMem_erase i univ (e.symm ▸ Finset.mem_univ i)

end

variable {t}

omit [Socket] in section

theorem ride_small {I} (hne : I.Nonempty) (small : I.card + 2 ≤ univ.card) : t.Ride I :=
  ⟨hne, proper small, fun _ => small⟩

theorem ride_mid {I} (h : mid I) : t.Ride I :=
  ride_small (mid_ne h) h.2

theorem ride_one (i) : t.Ride {i} :=
  ride_small (Finset.singleton_nonempty _) (by rw [Finset.card_singleton]; exact le_trans (by decide) many)

theorem Ride.sub {I J} (h : t.Ride I) (ne : J.Nonempty) (sub : J ⊆ I) :
    t.Ride J :=
  ⟨ne, fun e => h.2.1 (le_antisymm (Finset.subset_univ _) (e ▸ sub)),
    fun brake => (Nat.add_le_add_right (Finset.card_le_card sub) _).trans (h.2.2 brake)⟩

end

namespace Here

variable (h : t.Here) [Wire]
include h

theorem mid_not_single {I} (m : mid I) : ¬(t.code I).Single := by
  intro e
  rcases (h.piece (mid_ne m) (proper m.2)).2.1.mp e with a | ⟨a,_⟩
  · have := m.1; omega
  · rw [Finset.card_compl] at a
    have b : I.card + 2 ≤ Fintype.card Part := by simpa [univ] using m.2
    omega

theorem ride_single {I} (r : t.Ride I) (hi : 2 ≤ I.card) (e : (t.code I).Single) :
    t.n.kind = .cut ∧ ∃ i, I = univ.erase i := by
  rcases (h.piece r.1 r.2.1).2.1.mp e with a | ⟨a,carry⟩
  · omega
  obtain ⟨i, he⟩ := Finset.card_eq_one.mp a
  refine ⟨Classical.byContradiction fun ne =>
    h.mid_not_single ⟨hi,r.2.2 ⟨ne,carry⟩⟩ e, i, ?_⟩
  rw [← compl_compl I, he]
  ext; simp [univ]

theorem no_pole (kind : t.n.kind ≠ .star) {I} (hn : I.Nonempty) (hp : I ≠ univ) :
    ¬(t.code I).Pole :=
  fun e => kind ((h.piece hn hp).2.2.mp e).1

theorem hard (kind : t.n.kind ≠ .star) (nb : ¬t.Brake) (cl : t.Cleared) (pr) :
    (t.cast pr).Hard where
  solves _ hn hp := cl.solve ⟨hn,hp,fun br => (nb br).elim⟩
  full _ hn hp := cl.full hn hp (h.no_pole kind hn hp)

variable [FrameTheory] [ArcTheory] (g : Ground o)
include g

theorem payment_zero (br : t.Brake) : t.full = t.toPose.cash t.cash := by
  rw [t.payment g h.toMatinee h.works br.1, br.2, map_zero, add_zero]

theorem cheap (br : t.Brake) {q} (hq : q ∈ t.S) :
    Price (-b.i 51) (t.bar.Hz univ q) := by
  rw [t.Hz_row]
  change Price _ (t.full.hz q)
  rw [h.payment_zero g br, t.cash_hz _ hq]
  intro i; rw [Pi.single_apply]; split
  · exact (h.jingle g).mono (by eprice [b.yr.pos])
  · exact Price.zero

theorem star (cl : t.Cleared) (br : t.Brake) (pr) : (t.cast pr).Star where
  cheap _ := h.cheap g br
  virtual _ := cl.virtual
  block i :=
    let u := cl.co i br
    ⟨u.full,u.four,u.read⟩

end Here
end Caravan

/-! ## Star and the half channel -/

namespace Moon

open Elastic Elastic.Taylor Trade Microwave Flint.Cast

variable (m : Moon o) (S : Set K4) (tv : TV)

def caravan : Caravan o where
  c := m.c
  n := m.ask.node
  S := S
  tv := tv
  edge := m.ask.edge
  x := m.x
  L := m.L
  sample := m.sample
  showtime := m.showtime

local notation "t" => m.caravan S tv
local notation "ℓ" => side dims

omit [Forecast] [Size] [Socket] [Zoom] in section

theorem mid_side (k) : mid (ℓ k) := by
  have big := dims.big
  rw [mid,univ,Finset.card_univ,ZMod.card,side]
  split
  · rw [dims.card_half]; omega
  · rw [Finset.card_compl,ZMod.card,dims.card_half]; omega

theorem side_maximal {j k} : ¬ℓ j ⊂ ℓ k := by
  intro h
  obtain ⟨i, hi⟩ := Caravan.mid_ne (mid_side j)
  have hk := h.1 hi
  have ne : ℓ j ≠ ℓ k := fun e => h.2 (ge_of_eq e)
  unfold side at *
  split at hi <;> split at hk
  · simp_all
  · exact Finset.mem_compl.mp hk hi
  · exact Finset.mem_compl.mp hi hk
  · simp_all

end

omit [Socket] in
theorem brake : (t).Brake :=
  ⟨by change Kind.star ≠ _; decide, by rw [Ask.carry]; rfl⟩

theorem sample_eq (pr) : ((t).cast pr).sample = flock o.a m.c m.d m.z := rfl

theorem pole_iff [Wire] (h : (t).Here) {I} (hn : I.Nonempty) (hp : I ≠ univ) :
    ((t).code I).Pole ↔ ∃ k, I = ℓ k := by
  rw [(h.piece hn hp).2.2, and_iff_right (show (t).n.kind = Kind.star from rfl), Fin.exists_fin_two]
  rfl

theorem incident [FrameTheory] (g : Ground o) (h : (t).Here) (pr k) :
    ((t).cast pr).sample.long (ℓ k) = 0 := by
  let l (i : Part) := o.a.lines m.c m.ask.node i
  let p := g.atlas.prepared m.ask.node h.works
  have sum (I) :
      (∑ i ∈ I, (l i).pilot • (l i).momentum) 0 = ((t).cast pr).sample.long I := by
    rw [Finset.sum_apply, Symbol.Sample.long]
    apply Finset.sum_congr rfl
    intro i _
    change (l i).pilot * 1 = (l i).pilot
    rw [mul_one]
  have full : ((t).cast pr).sample.long univ = 0 := by
    rw [← sum]
    exact congrFun (p.conserved m.ask.edge) 0
  have half : ((t).cast pr).sample.long dims.half = 0 := by
    rw [← sum]
    have e := (p.optic rfl).conserved
    rw [Bazaar.pilotHalf] at e
    change (∑ i : Part, if i ∈ dims.half then (l i).pilot • (l i).momentum else 0) 0 = 0 at e
    rw [← Finset.sum_filter] at e
    simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter] using e
  rw [side]
  split
  · exact half
  · have e : ((t).cast pr).sample.long dims.half + ((t).cast pr).sample.long dims.halfᶜ =
        ((t).cast pr).sample.long univ := Finset.sum_add_sum_compl ..
    rwa [half,full,zero_add] at e

theorem side_cast [Wire] [ArcTheory] [FrameTheory] (g : Ground o)
    (r : m.Right) (h : (t).Here) (cl : (t).Cleared) (pr k) :
    ((t).cast pr).Side (ℓ k) where
  toStar := h.star g cl (m.brake S tv) pr
  blank i q _ := r.white i _
  size := mid_side k
  long I := r.filament.tiny k I
  sq I := r.filament.sq k I
  incident := m.incident S tv g h pr k
  full I pos hi := by
    have hn : I.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide) pos)
    have hp : I ≠ univ := fun e => hi.2 (by rw [e]; exact Finset.subset_univ _)
    refine cl.full hn hp ?_
    rw [m.pole_iff S tv h hn hp]
    rintro ⟨j,rfl⟩
    exact side_maximal hi
  gauge _ _ := by
    apply cl.gauge (mid_side k)
    · rw [m.pole_iff S tv h (Caravan.mid_ne (mid_side k)) (Caravan.proper (mid_side k).2)]
      exact ⟨_,rfl⟩
    · assumption

abbrev weight (I q) := KC.phase (((t).row I).phi q)

theorem pen_y (I q) :
    m.pen I (tv 1) ((t).ξ q) ((t).p q) =
      m.weight S tv I q • (t).bar.y I q := by
  have eq : ((t).row I).key = m.label I := Pose.Row.key_sum ..
  change _ = _ • (t).take _ ((t).row I) _ q
  rw [weight, Pose.take, eq, smul_smul, ← KC.phase_add, add_neg_cancel,
    KC.phase_zero, one_smul]
  rfl

theorem glimmer_weight (pr I q) :
    ∏ i ∈ I, m.glimmer i (tv 1) ((t).ξ q) ((t).p q) =
      m.weight S tv I q * ∏ i ∈ I, ((t).cast pr).color i q := by
  unfold glimmer
  have phase (J : Finset Part) (f : Part → K) : KC.phase (∑ i ∈ J, f i) = ∏ i ∈ J, KC.phase (f i) := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, KC.phase_add, ih]
  rw [Finset.prod_mul_distrib, weight, Caravan.row, Pose.Row.phi_sum, Finset.sum_apply, phase]
  rfl

theorem pen_full (oar : m.Oar) (v ξ p) : m.pen univ v ξ p = 0 := by
  unfold pen
  rw [oar.full]
  have hz : Packet.seats (m := b.page) 0 = 0 := seat_zero
  simp [Form.toGlass, hz]

theorem gleam [Wire] [ArcTheory] [FrameTheory] (g : Ground o) (fl : Flint.Works o.a)
    (r : m.Right) (oar : m.Oar) (h : (t).Here) (cl : (t).Cleared)
    {pr} (br : ((t).cast pr).Bright) {q} (hq : q ∈ S) :
    m.Gleam pr (tv 1) ((t).ξ q) ((t).p q) where
  price {I} hn := by
    by_cases hp : I = univ
    · rw [hp, m.pen_full oar]; exact Price.zero
    rw [m.pen_y S tv]
    have p := (fl.reads _ br).price (h.star g cl (m.brake S tv) pr) I hn hp q hq
    exact ((Price.phase _).smul p).mono (le_of_eq (zero_add _).symm)
  slice {I} hn ord i := by
    by_cases hp : I = univ
    · rw [hp, m.pen_full oar]; rfl
    have c := cl.full hn hp ((m.pole_iff S tv h hn hp).not.mpr (not_exists.mpr ord)) q hq
    change SW.Slice _ ((t).bar.y I q) at c
    have e : (t).bar.y I q i 0 = 0 := by simpa [Oven.axis] using congrFun c.2 i
    rw [m.pen_y S tv, Matrix.smul_apply, e, smul_zero]
  half k := by
    rw [m.pen_y S tv, Matrix.smul_apply, smul_eq_mul, m.glimmer_weight S tv pr,
      mul_left_comm (KC.ofK _), ← mul_add]
    exact ((Price.phase _).mul
      ((fl.reads _ br).half (m.side_cast S tv g r h cl pr k) q hq)).mono
        (le_of_eq (zero_add _).symm)

end Moon
/-! ## Exposed positions and preparation for the counter -/

/-- Day credentials besides those in Ground. -/
structure Dress (o : Office b) : Prop where
  admit {s : Show o.toJar} : s.Valid → s.Admission
  silk {s : Show o.toJar} : s.Valid → Pose.Silk o s

/-- Retention setting releasing a primary of date `n`. -/
def Opened (n : Node b.page) (r : Ret) : Prop :=
  r = .wall ∨ ∃ j ≤ n.date.val, r = .mac (some j)

namespace Caravan
variable (t : Caravan o)

structure Loaded : Prop where
  valid : t.showtime.Valid
  stage : t.showtime.program.stage ≠ .idle
  cut : t.n.kind = .cut → t.sample.t = .wall
  else_mac : t.n.kind ≠ .cut → t.sample.t = .mac none
  nugget : Nugget o t.showtime t.sample (fun i => (t.key i).word)
  head : t.x (t.n.date, .head) = 1
  dated : t.n.Dated t.x
  small : Bazaar.Small b t.x
  works : o.a.works t.c t.n.job
  contract (i) : t.showtime.Contract (Pi.single (t.key i) (t.L i))
  release (i) : ∃ r, Opened t.n r ∧ Release o t.showtime t.sample r i
    (o.seed (Pi.single (t.key i) (t.L i)))

/-- A charged edge present on a pose. -/
structure Festive : Prop extends t.Loaded, t.Day t.showtime where
  speaks (i) {q} (hq : q ∈ t.S) : t.showtime.Speaks (t.d q) (t.key i)

end Caravan

/-- Proper solutions recovered, and response in the singleton channels. -/
structure Counter (o : Office b) : Prop where
  cleared (t : Caravan o) : t.Festive → t.Cleared
  bright (t : Caravan o) : t.Festive → ∀ {p : Part → ℝ},
    (∀ i, Price (p i) (t.L i)) → (t.cast p).Bright

namespace Caravan
variable {t : Caravan o}

omit [Socket] in
theorem key_page (i) : (t.key i).page = t.leaf i := by
  change (t.ray i).put (t.chip i) = (t.ray i).put t.x
  ext r : 1
  rw [Ray.put_apply, Ray.put_apply, (t.visible i).eq]

theorem Festive.here (h : t.Festive) : t.Here where
  toDay := h.toDay
  nugget := h.nugget
  works := h.works
  head := h.head
  dated := h.dated
  small := h.small
  post i := by
    rw [← key_page]
    exact fun _ hq => (h.speaks i hq).entry

theorem Loaded.festive (h : t.Loaded) (d : Dress o)
    (m : t.Matinee)
    (speaks : ∀ i, ∀ q ∈ t.S, t.showtime.Speaks (t.d q) (t.key i)) :
    t.Festive :=
  ⟨h, ⟨m, h.valid.sound, d.admit h.valid, d.silk h.valid,
      fun hq => (speaks 0 _ hq).active⟩,
    fun i _ hq => speaks i _ hq⟩

end Caravan

/-! ## Slot geometry -/

omit [Socket] in section

variable {s : Show o.toJar}

theorem pad_pos (hs : s.Sound) : 0 < s.program.pad :=
  lt_of_lt_of_le (by eprice [b.yr.pos]) hs.program.pad.1

theorem pad_top (hs : s.Sound) : s.program.pad ≤ 0.2*b.d :=
  hs.program.pad.2.trans (by eprice [b.yr.pos])

theorem pulse_pos (hs : s.Sound) : 0 < s.program.pulse :=
  lt_of_lt_of_le (by eprice [b.yr.pos]) hs.program.pulse.1

theorem pulse_top (hs : s.Sound) :
    s.program.pulse ≤ 0.2*b.d ∧ s.program.pulse ≤ b.band :=
  ⟨hs.program.pulse.2.trans (by eprice [b.yr.pos]),
    hs.program.pulse.2.trans (by eprice [b.yr.pos])⟩

variable [FrameTheory] (g : Ground o)
include g

/-- The floor is passed at node hits. -/
theorem tall {c n q w} (hw : o.a.works c n.job)
    (w0 : 0 < w) (wt : w ≤ 0.2*b.d)
    (h : o.a.OnNode c q w n) :
    Fuzzy b.stepup ((o.a.lensAt c).port q 2) := by
  have le : b.stepup ≤ 0.12 * b.δ^2 := by
    change 1e-19 * (1e-14 * b.δ^2) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  exact fun ε he => le.trans (((g.atlas.gap hw).tall rfl).trans
    ((g.geo.layout.born_node n hw w0 wt h).2.2.1 ε he))

theorem tall_edge {c a x d} (hs : s.Sound)
    (hit : ∀ i, s.Speaks d (leg c a x i)) :
    Fuzzy b.stepup (b.ann.level d.2.2) := by
  have body : s.Active d c a.node.job := (hit 0).active
  have win : o.here c d ∈ o.a.window c := body.slot.window
  obtain ⟨_,pr,_⟩ := g.geo.seating.center body.lit win
  have e : (o.a.lensAt c).port ((o.a.lensAt c).back (o.here c d)) = o.here c d :=
    (g.atlas.lit c).right (by rw [g.atlas.y_eq]; exact win)
  rw [(g.geo.seating.seated pr).level, ← e]
  have works := body.slot.works
  apply tall g works (pad_pos hs) (pad_top hs)
  have part (i) : (a.hit i).part = i := dims.part_hit _ _
  have ne : a.hit 0 ≠ a.hit 1 :=
    fun h => zero_ne_one ((part 0).symm.trans ((congrArg _ h).trans (part 1)))
  exact g.geo.layout.wing _ works (.inl rfl) (.inl rfl) ne
    (hit 0).hit.onRay (hit 1).hit.onRay

/-- Transfer hits through the cover. -/
theorem Pose.Visit.hear {a : Pose o} {q} (h : a.Visit q)
    (slot : s.program.Slot a.c a.n.job (a.ξ q) (a.p q))
    {r} (hit : s.program.Hit a.c a.n.job (a.p q) r)
    {x} (vis : r.Visible x) (ne : x ≠ 0)
    (budget : Budget o.a o.g s.program.level a.n.job x) :
    s.Speaks (a.d q) (a.c,r,x) := by
  have seat := g.geo.seating.seated (h.point g)
  refine ⟨?_,vis,ne,?_,?_⟩
  · change s.Active _ _ r.node.job
    rw [hit.job]
    exact ⟨h.lit,slot.works,slot.booked,seat.shutter,seat.window, (h.beat g).symm ▸ slot.pulse⟩
  · change Budget _ _ _ r.node.job _
    exact hit.job.symm ▸ budget
  · refine ⟨rfl,hit.allows,?_⟩
    change s.program.OnRay a.c r (o.here a.c _)
    rw [Program.OnRay, seat.intercept]
    exact hit.onRay

end

namespace Pose

omit [Socket] in section
variable [FrameTheory] (g : Ground o) {s : Show o.toJar} {a : Pose o}
include g

theorem intercept {q} (hq : q ∈ Glass.patch) (r) :
    o.a.intercept a.c r (a.r q) = o.a.intercept a.c r q := by
  obtain ⟨_,_,h⟩ := a.translate g
  simp [h q hq, Atlas.intercept, T.Glide.slide]

theorem mark_eq {q} (hq : q ∈ Glass.patch) {r} (hr : r.node.job = a.n.job) (v) :
    mark o.a a.c r (a.ξ q) (a.p q) v = tuple o.a a.c r q (a.tv 0) v := by
  rw [mark, hr, (a.link g hq).time, (a.link g hq).unroll]

/-- Recover pulse price by carrying a rail label to the zero slice. -/
theorem row_pulse (hs : s.Sound) {q} (hq : q ∈ Glass.patch) {r}
    (hr : o.a.works a.c r.node.job) (hj : r.node.job = a.n.job)
    (hp : Price (s.program.pulse + b.clock) (row o.a a.c r q)) :
    Price s.program.pulse (a.ξ q - o.a.pulse a.c a.n.job) := by
  let z := move o.a a.c r q (-(q 3))
  have zz : z 3 = 0 := by change q 3 + -q 3 * 1 = 0; simp
  have row : row o.a a.c r z = row o.a a.c r q :=
    congrFun (tuple_move _ _ _ _ _ 0 0) 1

  rw [← row, Aurora.row, zz, mul_zero, sub_zero, add_comm] at hp
  obtain ⟨hz,h⟩ := g.geo.move r hr hq hq.2.neg
  rw [hj] at h
  rw [← sub_sub_sub_cancel_left _ _ (a.ξ z)]
  exact (((a.link g hz).pulse (pulse_top hs).1).mpr hp).sub (h.price.mono (pulse_top hs).2)

theorem signal (hs : s.Sound) {F} (call : s.Call F)
    {q} (hq : q ∈ Glass.patch) (sh : b.Shutter (a.p q))
    {r} (hj : r.node.job = a.n.job) {x v}
    (ne : F (a.c,r,x) (mark o.a a.c r (a.ξ q) (a.p q) v) ≠ 0) :
    s.Speaks (a.d q) (a.c,r,x) := by
  have fit := call.setUp.fit (mt (congrFun · _) ne)
  rw [a.mark_eq g hq hj] at ne
  obtain ⟨p,d⟩ := (call.setUp.shape ..).support _ ne
  have fee := row_pulse g hs hq fit.works hj d
  have v₀ : a.Visit q := ⟨hq, sh, fee.high (pulse_pos hs)⟩
  exact v₀.hear g ⟨hj ▸ fit.works,hj ▸ fit.booked,sh,(a.link g hq).pocket,fee⟩
    ⟨hj,fit.allows,by
      change Price _ (o.a.intercept _ _ (a.r q))
      rw [a.intercept g hq]
      exact p⟩ fit.visible fit.ne (hj ▸ fit.budget)

theorem pulse_of_active (hs : s.Sound) {q} (hd : a.ξ q ∈ Set.Icc 0 1)
    (ha : s.Active (a.d q) a.c a.n.job) : High 0 (a.ξ q - o.a.pulse a.c a.n.job) := by
  have h := ha.slot.pulse.high (pulse_pos hs)
  simp only [d,Jar.beat,Jar.field,Jar.ring,sub_add_cancel,dial] at h
  have lo : Low 0 (0.2 : K) := by
    rw [show (0.2:K) = K.real 0.2 by norm_num; rw [map_ofNat, one_div]]
    exact (ExactPrice.real (by norm_num)).low
  have e := h.abs_lt lo
  rw [abs_of_pos (by norm_num : (0:K)<0.2), abs_lt] at e
  have bot := (g.atlas.pulse a.c a.n.job).1
  have floor : (a.ξ q).floor = 0 := by
    refine le_antisymm (le_of_not_gt fun hp => ?_) (IntK.zero.le_floor_iff.mpr hd.1)
    linarith only [e.1,bot,hd.2,IntK.zero.add_one_le (.floor _) hp]
  simpa only [floor, sub_zero] using h

end
end Pose

namespace Caravan
variable [FrameTheory]

theorem Loaded.disc {t : Caravan o} (h : t.Loaded) (d : Dress o) (g : Ground o)
    {q} (reg : t.S = disc (wash b) q) (visit : t.Visit q)
    (speaks : ∀ i, t.showtime.Speaks (t.d q) (t.key i)) :
    t.Festive :=
  h.festive d
    ⟨fun hq => visit.move g (reg ▸ hq),
     fun {x} hx => by rw [reg] at hx ⊢; exact (disc_eq hx).subset⟩
    (fun i _ hx =>
      ((visit.also g h.valid.sound (d.admit h.valid) (reg ▸ hx)).speaks).mp (speaks i))

omit [FrameTheory] [Socket] [Size] in
theorem small {x : Chit b.page K} (hx : CartInt x) (hp : Price (-b.i 3) x) :
    Bazaar.Small b x :=
  fun i => ⟨hx ⟨i,()⟩,(hp i).mono (by eprice [b.yr.pos])⟩

end Caravan

variable [FrameTheory]

omit [Socket] in
theorem box_pose (g : Ground o) {c p} (win : p ∈ o.a.window c) (job) (v ξ) :
    ∃ q ∈ Glass.patch, ∃ tv : Elastic.TV,
      v = tv 1 ∧ ξ = o.a.mark c job q ∧ p = o.a.send c (tv 0) q :=
  let h := g.atlas.meter.read job ξ win
  ⟨_,h.patch,![o.a.time c job ξ p,v],rfl,h.mark.symm,h.send.symm⟩

/-! ## Night -/

namespace Moon
variable {m : Moon o} (h : m.Right)
include h

omit [Socket] [FrameTheory] in
theorem Right.fit (i) :
    Spark.Fit m.showtime.program o.g m.showtime.widths m.c (m.ask.hit i) (m.key i).x :=
  (h.good i).call.setUp.fit (h.active i)

variable (g : Ground o) (oar : m.Oar)
include g oar

theorem loaded (S tv) : (m.caravan S tv).Loaded where
  valid := h.valid.showing g.atlas.tariff.f _
  stage := h.stage
  cut e := by cases e
  else_mac _ := rfl
  nugget := oar.nugget
  head := h.head
  dated := h.dated
  small := Caravan.small h.int oar.price
  works := (h.fit 0).works
  contract := oar.contract
  release i := ⟨_, .inr ⟨_, h.le, rfl⟩, oar.release i⟩

end Moon

/-- The exceptional-channel receipts follow. -/
theorem night [Wire] [ArcTheory] (g : Ground o) (d : Dress o) (ct : Counter o)
    (fl : Flint.Works o.a) (gr : Grain o Show.Valid) : Night o where
  gleam m h {_} price v {ξ p} ex := by
    obtain ⟨q,hq,tv,rfl,rfl,rfl⟩ := box_pose g ex.slot.window m.job v ξ
    let S := disc (wash b) q
    let t := m.caravan S tv
    have oar := gr.moon m h
    have l := Moon.loaded h g oar S tv
    have visit : t.Visit q :=
      ⟨hq,ex.slot.shutter,ex.slot.pulse.high (pulse_pos l.valid.sound)⟩
    have f := l.disc d g rfl visit (fun i =>
      let fit := h.fit i
      visit.hear g ex.slot (ex.hit i) fit.visible fit.ne fit.budget)
    exact m.gleam S tv g fl h oar f.here (ct.cleared t f) (ct.bright t f price) mem_disc_self

/-! ## Transition -/

open Band Band.Pre G.Head

namespace Sun
variable {s : Sun o}

omit [Socket] [FrameTheory] in section

theorem voice {d i}
    (h : (Pre.age.showing o.toJar).Speaks d (s.key i)) :
    s.showtime.Speaks d (s.key i) :=
  let t := h.active.slot
  ⟨⟨h.active.lit,t.works,⟨t.booked,rfl⟩,t.shutter,t.window,t.pulse⟩,
    h.visible,h.ne,h.budget,h.hit.job,h.hit.allows,h.hit.onRay⟩

theorem Right.works (h : s.Right) : o.a.works s.c (.cut s.t) :=
  ((h.good 0).call.setUp.fit (h.active 0)).works

end

structure Loaded (s : Sun o) : Prop where
  right : s.Right
  oar : s.Oar Show.Valid

namespace Loaded
variable (h : s.Loaded)
include h

omit [FrameTheory] in section

theorem caravan (S tv) : (s.caravan S tv).Loaded where
  valid := h.oar.legal
  stage := by change Stage.cut ≠ _; decide
  cut _ := rfl
  else_mac ne := (ne rfl).elim
  nugget := h.oar.nugget
  head := h.right.order.head
  dated := h.right.order.dated
  small := Caravan.small h.right.int h.oar.price
  works := h.right.works
  contract := h.oar.contract
  release i := ⟨_, .inl rfl,
    ⟨h.oar.nugget.fee _ _ (Finset.singleton_nonempty _) (.inl ⟨i,rfl,rfl⟩)⟩⟩

theorem call (i) : s.showtime.Call (s.tap i) :=
  (h.oar.contract i).call

theorem spoke_ne : (s.spoke s.t.hue).1 ≠ 0 := by
  rw [spoke, Target.spoke, Pi.single_eq_same]
  intro e
  have hz : s.t.embed s.k = 0 := congrArg Prod.fst e
  exact h.right.knot (s.t.embed_injective (hz.trans (map_zero _).symm))

variable [Wire]

theorem fare_key : ∃ i, ((s.key i).word.2 s.t.hue).1 ≠ 0 := by
  by_contra! z
  apply h.spoke_ne
  change (s.label.2 s.t.hue).1 = 0
  rw [← s.line_full h.right,line, Prod.snd_sum, Finset.sum_apply, Prod.fst_sum]
  exact Finset.sum_eq_zero (fun i _ => z i)

theorem light {p} (sh : b.Shutter p) (win : p ∈ o.a.window s.c) :
    s.spot p ∧ o.hard .cut (b.ann.pocketChart p) s.t.hue := by
  obtain ⟨i,ne⟩ := h.fare_key
  have lit := ((h.right.good i).call.fare (h.right.active i)).light sh win
  exact ⟨⟨win,sh,lit.soft _ (fun z => ne (congrArg Prod.fst z))⟩,lit.hard _ ne⟩

theorem cart : CartInt s.label := by
  rw [← s.line_full h.right]; exact h.oar.nugget.word _

theorem cart_spoke : CartInt s.spoke := fun i => h.cart (.inr i)

end

theorem reach [Wire] (g : Ground o) {v θ X}
    (wave : Packet.seats s.chip.y (Sky.rest v,θ,X) s.label ≠ 0) :
    Fuzzy b.stepup (b.ann.level X) ∧ o.hard .cut X s.t.hue ∧
    ∃ p, s.spot p ∧ b.ann.pocketChart p = X := by
  rw [← s.line_full h.right] at wave
  obtain ⟨θ',f⟩ := h.oar.full _ wave
  let d : SeatPoint := (Sky.rest v,θ',X)
  have hereSpeaks (i) : s.showtime.Speaks d (s.key i) := voice (f i)
  have ha := (hereSpeaks 0).active
  obtain ⟨_,hp,_⟩ := g.geo.seating.center ha.lit ha.slot.window
  have seat := g.geo.seating.seated hp
  have here : b.ann.pocketChart (o.here s.c d) = X := by
    refine seat.here.trans ?_
    obtain ⟨p,u,e⟩ := (show b.Lit X from ha.lit)
    change flight (Sky.rest v) X = X
    have fly : b.fly (Sky.rest v) p = p := by
      simp [Book.fly,Sky.rest,T.Glide.slide]
      ext i; fin_cases i <;> rfl
    rw [← e, ← g.geo.aperture.fly (g.geo.aperture.shutter u), fly]
  obtain ⟨spot,hard⟩ := h.light seat.shutter seat.window
  exact ⟨tall_edge g h.oar.legal.sound hereSpeaks, here ▸ hard, _, spot, here⟩

section
variable [Cal.ZoomTheory] [FourierTheory] [IntegrationTheory] [Wire]

theorem miss (g : Ground o) (dr : Dress o)
    {d : SeatPoint} (lit : b.Lit d.2.2)
    {i} (no : ¬ s.showtime.Speaks d (s.key i)) :
    s.pre.seats d s.label = 0 := by
  have seats : s.pre.seats = Packet.seats s.chip.F - (libra o.rig s.chip.y).seats :=
    seat_sub _ _
  rw [seats,Pi.sub_apply,Pi.sub_apply,sub_eq_zero,← s.line_full h.right]
  apply h.oar.nugget.miss g.valid (Finset.mem_univ i)
  intro J sub hi
  refine ⟨o.wide, ?_⟩
  intro z hz
  apply of_not_not
  intro ne
  have wave := voice (h.oar.wafer J ⟨i,hi⟩ sub.ne _ ne i hi)
  apply no
  have small : High o.wide ((d.1,d.2.1,z)-d) := .pair (by simp) (.pair (by simp) hz)
  exact ((dr.admit h.oar.legal).sturdy.wide lit small).speaks.mpr wave

variable (S : Set K4) (tv : Elastic.TV)
local notation "t" => s.caravan S tv

theorem off (g : Ground o) (dr : Dress o)
    {q} (hq : q ∈ Glass.patch) (sh : b.Shutter ((t).p q))
    {i} (no : ¬ s.showtime.Speaks ((t).d q) (s.key i)) (σ pr) :
    Bill s σ pr (tv 1) ((t).ξ q) ((t).p q) := by
  have zero := h.miss g dr ⟨_,sh,rfl⟩ no
  have e : s.seat (tv 1) ((t).ξ q) ((t).p q) = (t).d q := by
    rw [seat, show Sky.rest (tv 1) = (t).sky by funext i; fin_cases i <;> rfl]
  have ink : s.ink σ (tv 1) ((t).ξ q) ((t).p q) = 0 := by
    simp [Sun.ink, e, zero, Form.toGlass]
  have drop : s.drop (tv 1) ((t).ξ q) ((t).p q) = 0 := by
    unfold Sun.drop
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have tap : (s.tap i) (s.key i) = s.L i := Pi.single_eq_same ..
    rw [← tap]
    apply of_not_not
    intro nz
    exact no ((t).signal g h.oar.legal.sound (h.call i) hq sh rfl
      (fun e => nz (congrFun e 0)))
  constructor <;> rw [ink]
  · exact Matrix.isSymm_zero
  · exact Price.zero
  · rw [Matrix.zero_mulVec]; exact Price.zero
  · have z : diff 0 = 0 := by funext i; fin_cases i <;> simp [diff]
    rw [drop,zero_smul,z,smul_zero,add_zero]; exact Price.zero

end

theorem bill [Cal.ZoomTheory] [FourierTheory] [IntegrationTheory] [Wire] [Forge.Smith]
    [ArcTheory] [Pane.Factory]
    (g : Ground o) (d : Dress o) (ct : Counter o) (fl : Flint.Works o.a)
    {pr : Part → ℝ} (price : ∀ i, Price (pr i) (s.L i))
    {σ} (cal : ∀ p, s.spot p → Calibration s σ p)
    (v) {ξ} (dial : ξ ∈ Set.Icc 0 1) {p} (spot : s.spot p) :
    Bill s σ pr v ξ p := by
  obtain ⟨q,hq,tv,rfl,rfl,rfl⟩ := box_pose g spot.1 (.cut s.t) v ξ
  let S := disc (wash b) q
  let t := s.caravan S tv
  by_cases speaks : ∀ i, s.showtime.Speaks (t.d q) (s.key i)
  · have pulse := t.pulse_of_active g h.oar.legal.sound dial (speaks 0).active
    have f := (h.caravan S tv).disc d g rfl ⟨hq,spot.2.1,pulse⟩ speaks
    have w : World s σ S tv :=
      ⟨h.right,f.here,fun hx =>
        let u := f.place hx
        cal _ (h.light u.shutter (t.link g u.patch).pocket).1⟩
    have hard := f.here.hard (by intro e; cases e) (fun br => br.1 rfl) (ct.cleared t f) pr
    exact w.bill g fl (ct.bright t f price) hard mem_disc_self
  obtain ⟨i,no⟩ := not_forall.mp speaks
  exact h.off S tv g d hq spot.2.1 no σ pr

end Loaded
end Sun

omit [FrameTheory] [Socket] [Size] in
theorem tuple_lifts (a : Atlas b) (c r)
    {A R : Type} [Reps A R] {U : Set A} {q : A → K4} {u v : A → K}
    (l : LiftsOn q U) (lu : LiftsOn u U) (lv : LiftsOn v U) :
    LiftsOn (fun x => tuple a c r (q x) (u x) (v x)) U := by
  have mul z i := (LiftsOn.const (z : K)).mul (l.apply i)
  apply LiftsOn.pi; intro i
  fin_cases i
  · exact ((l.apply 2).sub (mul _ 3)).sub (.const _)
  · exact ((l.apply 1).sub (mul _ 0)).sub (mul _ 3)
  · exact lu
  · exact lv

omit [Socket] in
theorem mark_lifts (g : Ground o) {c p} (win : p ∈ o.a.window c) (r v) (U : Set K) :
    LiftsOn (fun ξ => mark o.a c r ξ p v) U := by
  have l : LiftsOn (fun ξ => (c,r.node.job,ξ,p)) U :=
    .pair (.const _) (.pair (.const _) (.pair .id (.const p)))
  exact tuple_lifts _ _ _
    (g.atlas.view.unroll.comp l (fun _ _ => win))
    (g.atlas.view.time.comp l (fun _ _ => Set.mem_univ _))
    (.const _)

omit [Socket] in
theorem Sun.Right.lifts {s : Sun o} (h : s.Right) (g : Ground o)
    (v) {p} (win : p ∈ o.a.window s.c) (U : Set K) :
    LiftsOn (s.drop v · p) U := by
  have l (ℓ) : LiftsOn (fun ξ => o.a.bar s.c (.cut s.t) ℓ ξ p) U :=
    g.atlas.view.bar.comp (f := fun ξ => (s.c,Job.cut s.t,ℓ,ξ,p))
      (.pair (.const s.c) (.pair (.const (Job.cut s.t))
        (.pair (.const ℓ) (.pair .id (.const p)))))
      (fun _ _ => win)
  have leg (i) : LiftsOn (fun ξ => s.L i (mark o.a s.c (s.ask.hit i) ξ p v)) U :=
    let j := (h.good i).call.setUp
    j.lift.comp (f := fun ξ => (s.key i, mark o.a s.c (s.ask.hit i) ξ p v))
      (.pair (.const (s.key i)) (mark_lifts g win _ _ _))
      (fun _ _ => (j.fit (h.active i)).budget.int)
  have prod (I : Finset Part) :
      LiftsOn (fun ξ => ∏ i ∈ I, s.L i (mark o.a s.c (s.ask.hit i) ξ p v) 0) U := by
    induction I using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact .const _
    | @insert i I hi ih =>
      simp only [Finset.prod_insert hi]; exact ((leg i).apply 0).mul ih
  exact (((l _).sub (.const _)).phase).mul (prod _)

/-- Pre-correction receipts follow from the counter. -/
theorem mint [Cal.ZoomTheory] [FourierTheory] [IntegrationTheory] [Wire] [Forge.Smith]
    [ArcTheory] [Pane.Factory]
    (g : Ground o) (d : Dress o) (ct : Counter o)
    (fl : Flint.Works o.a) (gr : Grain o Show.Valid) (σ) :
    Mint o Show.Valid σ := by
  have f (s : Sun o) (r : s.Right) : s.Loaded := ⟨r,gr.sun s r⟩
  exact
    { lifts := fun _ h v _ spot => h.lifts g v spot.1 _
      bill := fun s h _ pr => (f s h).bill g d ct fl pr
      reach := fun s h => (f s h).reach g
      «meta» := fun s h => ⟨(f s h).cart_spoke,h.works,(gr.sun s h).range⟩
      ticket := fun s h =>
        let a := gr.sun s h
        have two : 2 ≤ (Finset.univ : Finset Part).card :=
          le_trans (by decide) Caravan.many
        ⟨⟨_,a.legal,rfl,a.nugget.fee _ _ Finset.univ_nonempty (.inr ⟨two,rfl⟩)⟩,
          (a.nugget.met Finset.univ_nonempty).size⟩ }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore
