module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Policy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Wharf
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Taker
public import OAI.NumberTheory.Langlands.LatticeModifications.Skit
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StationLaw.Budget

/-! # Beacon spot at a standing station

Preparing to issue policies. Settlement at each perch
and satellite by instantiating an `Office` from a pair of
cleaving deposits and a wager from the Jubilee.
-/

@[expose] public section

noncomputable section

/-! ## Renovating the office -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane

open PIT Supply Wall Rees Kiosk Cleaver Cache Emission
open Probe ArithmeticGeometry.Langlands.Slot
open Mountain

set_option autoImplicit false

namespace Office

variable {ι : Type} {K : Ac.{0}} [Tensor K] {T : Theme ι}
variable {x : Years K T} {U : UFrame ι} {F G : Face} {m : T.Records} {p : x.Wide}
variable {r : Roster} {S : Wall.Shape r}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {D : Collar h p S}
variable {b : x.Buttons} {n : ℕ → ℕ} {M : Type}
variable {i j d : ℕ}
variable {o : Thermo ⟨i, j, F, G⟩}

variable (D) in
/-- This declaration is for a Collar and hence statutorily overseen by
the given venues: the *route* is not an additional choice. In applications
we use an award with literally these routes, so this definition
reduces to the identity. -/
abbrev deed (q : Award D.left D.right) : Award D.left D.right :=
  { q with
    left := { q.left with route := D.X.dir.old }
    right := { q.right with route := D.Y.dir.old } }

variable (D) in
/-- The renovated office. /- Not using `o.d`: we want a literal d for the gear. -/ -/
abbrev hall (o : Thermo ⟨i, j, F, G⟩) (d : ℕ) (q : Award D.left D.right)
    (B : Bourse D.left D.right D.dx.paint.bill.studio.heart M)
    (e : D.Receivers) (ag : Aglet ι) (t : ℚ) : Office (yrs := x) D.left D.right h M :=
  ⟨ag, _, B, D.A, d, deed D q, o.card.C, -t, e.fx, e.fy, e.θx, e.θy⟩

variable {q : Award D.left D.right}
variable {B : Bourse D.left D.right D.dx.paint.bill.studio.heart M}
variable {e : D.Receivers} {ag : Aglet ι} {t : ℚ}

theorem post
    {v : Arena S (x.machine m)} {p : Duo D.left D.right v}
    (cost : o.card.C = p.C) (mint : D.A.Good 1) (ok : e.OK)
    (covered : ∃ stamp, (h.kiosk ag).Payroll p B (deed D q) (-t) stamp ∧
      ∀ (z : ℍ) u, stamp z u = (h.vX.P.price (point D.H z)).fare (h.j.ob u)) :
    (hall D o d q B e ag t).Posted p :=
  ⟨cost, mint, fun _ hz => ok.1.shows hz, fun _ hz => ok.2.shows hz, covered⟩

variable [GeneralizedBooleanAlgebra M] [RoofLaw]
variable {τ : Mountain.Task M} {g : Grant M x U m}

theorem wire_hall
    (ready : o.Ready n) (pos : 0 < τ.a) (yray : o.Y.ray = D.J)
    (sat : o.Satellite h τ ag) (health : D.Y.Healthy)
    {w : D.Gears b n}
    (stock : w.Stock e)
    (clasp : Collar.Clasp e w (o.trolley h g τ ag) (o.trolley h g τ ag).hull B
      ((o.card.C + 1) * τ.a) τ.a) :
    Nonempty ((hall D o d q B e ag τ.label).Wire (o.trolley h g τ ag)
      τ.a τ.a (o.High τ) w.px w.py) := by
  have adm {z : ℚ} (hi : o.High τ z) :
      w.Admitted (o.trolley h g τ ag) ((o.card.C + 1) * τ.a) (mark w.py z) :=
    admitted (yrs := x) (y := D.right) (h := h) (py := w.py) ready pos yray sat health stock.2.1 hi
  refine ⟨clasp.pair, ?_, ?_, fun _ hi => clasp.hot _ (adm hi),
    fun _ hi => clasp.ty _ (adm hi)⟩
  · refine ⟨pos, le_rfl, stock.1, stock.2.1, clasp.both,
      clasp.validLeft, clasp.validRight, ?_⟩
    obtain ⟨_, _, l, r⟩ := stock.2.2
    exact ⟨_, _, l _, r _⟩
  · exact Call.glyph clasp.sx

/-- Canonical gearing of a renovated office. As X layout varies,
the Y wheel is unchanged. Hence also the whole Y glass is unchanged,
since all the accompanying proofs do not matter. -/
abbrev gearing (file : D.CanFile b n) (v : h.ValidAt b n) : D.Gears b n :=
  let got := file.2.2 _ _ (v.gx.choose_spec.ready (A := F) le_rfl)
    (v.gy.choose_spec.ready le_rfl)
  ⟨_, _, got.1, got.2⟩

lemma geared (file : D.CanFile b n) (v : h.ValidAt b n) :
    (gearing file v).Ready :=
  ⟨v.gx.choose_spec.ready le_rfl, v.gy.choose_spec.ready le_rfl⟩

end Office
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

/-! ## Credentials -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open CategoryTheory.Langlands

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane
open Lander Author Clearance Latitude Mountain Mandate BoxOffice
open PIT Probe

set_option autoImplicit false

open Supply Cache Cleaver Emission Rees

private lemma reaches_aux {F : Face} {B : Mountain.Beam F} {j g C : ℚ}
    (pos : 0 < j) (p : B.Positive) (cash : g < C * B.ray B.hub)
    {b : Cuisine.Tide.Bay F} (eq : b.hub = B.hub.val) (bound : b.bound = (g : ℝ) * j) :
    Reaches C j B.ray b := by
  unfold Reaches
  rw [eq, bound, Face.extend_val, mul_right_comm (C + 1 : ℝ)]
  apply mul_lt_mul_of_pos_right _ (by exact_mod_cast pos)
  have c : g < (C + 1) * B.ray B.hub := lt_trans cash
    (mul_lt_mul_of_pos_right (lt_add_one C) (p B.hub))
  exact_mod_cast c

section
open Teller Wall

/-- Read the invoice by a check whenever counting via any ticket.
Translating passbook to the logbook is justified by
feasibility in the check. -/
private lemma redeem
    [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {P : Counter S F} (D : Deposit (m.station U F) (x.wide p m) P)
    (H : F → ℚ) (r : Peak.Invoice P.dir)
    {f : D.berth.feasible} {θ} (check : D.Check f θ)
    {fee : (x.venue U .direct F m).C.Obj → ℂ}
    (counts :
      ∀ ⦃θ⦄,
        (x.scene U F m).Ticket .direct D.passbook.till.home
          P.dir.old D.passbook.seed 1 θ →
        ∀ Z,
          D.passbook.till.home.late (orthant _) P.dir.old
            (fun Y => r.read (fun s => D.passbook.till.register.pay s Y))
            (θ.h.obj Z) = fee Z) :
    (fun Z => ((D.post H).branch r).bill D.berth.mint.metal f (θ.h.obj Z)) = fee := by
  unfold Deposit.passbook at counts
  erw [Berth.passbook_eq _ _ _ f] at counts
  exact funext (counts check)

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V}
  {b : Album x U}
  [Serre.Available.{0}] [RoofLaw]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {a : Persona b y}

/-- One spot with credentials, laying out its street.
It awaits openings at any positive aperture and width label
and within any sound roles. -/
structure Spot (a : Persona b y) where
  D : Domain S.clock
  o : Thermo a.twin
  r : b.Streets
  H : Head a.site
  Ω : Worth.Mask S
  X : H.D.Rig
  Y : H.D.Rig
  j : Billboard H (a.layout o) Ω X Y
  px : H.Invoice false X
  py : H.Invoice true Y
  B : Board
  w : Budget
  δ : ℝ
  standing : a.Standing D o
  performer : a.Performer B
  coverage : (Iris.broadcast S B.c).Coverage
  pos : 0 < Worth.mass Ω Ω
  placed : Placed B D.μ w δ j.j px py

namespace Spot

variable (z : Spot a)

abbrev act := a.present z.j z.px z.py

abbrev perch := a.perch z.r

abbrev weathered := z.standing.weathered

abbrev task (q t : ℚ) : Mountain.Task (Worth.Mask S) := ⟨q, t, z.Ω⟩

abbrev meter := z.o.card.meter z.D

abbrev key := z.o.card.key z.D

variable (k : Knapsack)

abbrev satellite (t : ℚ) := z.o.Satellite (z.perch k) (z.task 1 t)

abbrev grant (q t : ℚ) := a.grant (z.task q t)

abbrev cart (q t : ℚ) := z.o.trolley (z.perch k) (z.grant q t) (z.task q t)

abbrev gift [MintLaw] (q t : ℚ) := z.o.gift (z.perch k) (z.grant q t) (z.task q t)

abbrev collar := Cleaver.collar (p := b.run.wide) a.van z.j.j (z.perch k)

abbrev award := z.act.award (z.perch k) z.D.μ z.w z.δ

abbrev duo := z.act.duo (z.perch k)

abbrev bourse := z.act.bourse (z.perch k)

/-- A desk collects the aperture-independent enrollment scrolls.
It also **chooses tickets**, again before specifying the aperture. -/
structure Desk where
  skit : z.act.Skit (z.perch k) z.D.μ z.w z.δ z.B
  file : (z.collar k).CanFile b.run.buttons (fun _ => S.clock.totalDim)
  e : (z.collar k).Receivers
  ok : e.OK

theorem staff [SkitLaw] [TakerLaw] (sound : k.Sound) : Nonempty (z.Desk k) := by
  have skit : z.act.Skit (z.perch k) z.D.μ z.w z.δ z.B :=
    SkitLaw.skit z.performer.active z.placed sound.toFits.cfg
      (.of_forall fun _ => ⟨sound.roles, sound.spare⟩)
  have equipped : (z.collar k).Equipped b.run.buttons (fun _ => S.clock.totalDim) :=
    ⟨skit.x, skit.y⟩
  have file := TakerLaw.file equipped
  obtain ⟨e, ok⟩ := file.1
  exact ⟨skit, file, e, ok⟩

omit [RoofLaw] in
lemma charter {q t : ℚ} (hq : 0 < q) :
    z.o.Charter b.run.buttons (fun _ => S.clock.totalDim) (z.grant q t) (z.task q t) :=
  z.standing.positive_charter _ hq z.pos

namespace Desk

variable {z k} (d : z.Desk k)

abbrev gear := Office.gearing d.file d.skit.validAt

abbrev office (t : ℚ) (ag : Aglet I) :=
  Office.hall (z.collar k) z.o S.clock.totalDim (z.award k) (z.bourse k) d.e ag t

include d

lemma stock : d.gear.Stock d.e :=
  d.file.2.1 d.gear d.e d.ok

lemma equipped :
    (z.collar k).Equipped b.run.buttons (fun _ => S.clock.totalDim) :=
  ⟨d.skit.x, d.skit.y⟩

lemma satellite (t : ℚ) : ∃ ag, z.satellite k t ag :=
  z.o.satellite (z.perch k) d.skit.validAt (z.task 1 t)

lemma valid : (z.perch k).Valid U := d.skit.validAt.layout

lemma permit {q t : ℚ} (hq : 0 < q) :
    z.o.Permit b.run.buttons (fun _ => S.clock.totalDim) (z.perch k)
      (z.grant q t) (z.task q t) :=
  ⟨(z.charter hq).license, d.valid⟩

variable {t : ℚ} {ag : Aglet I}

lemma aligned (q : ℚ) :
    (d.office t ag).Aligned z.o (z.grant q t) (z.task q t) z.meter := by
  refine ⟨rfl, rfl, z.weathered.degree, rfl, ?_, rfl⟩
  let u := S.clock.kappa 0 a.site.s.w
  let v := Worth.mass z.Ω z.Ω
  let w := (q : ℝ) ^ S.clock.totalDim
  change (u * v * w)⁻¹ = (v * u * w)⁻¹
  rw [mul_comm u v]

lemma posted [MintLaw] (sat : z.satellite k t ag) :
    (d.office t ag).Posted (z.duo k) := by
  refine Office.post rfl (Heart.master _).toGood d.ok ?_
  refine ⟨_, d.skit.payroll z.coverage z.weathered.sunny.pigment sat.1 sat.2, ?_⟩
  intro w u
  have eq : point (z.collar k).H (w : ℂ) = fun i => (w : ℂ) * ((z.collar k).H i : ℂ) := by
    ext i
    simp [point]
  rw [eq]
  rfl

end Desk

/-! ## Settlement -/

omit [RoofLaw] in
private lemma reaches {q : ℚ} (pos : 0 < q) :
    Reaches z.o.card.C q z.o.X.ray (z.o.strait q).left ∧
    Reaches z.o.card.C q z.o.Y.ray (z.o.strait q).right :=
  let w := z.weathered
  ⟨reaches_aux pos w.ready.x
      (w.ordered.wide_rat (w.sunny.red.left.base z.o.X.hub)) (w.ready.hub_left q) rfl,
    reaches_aux pos w.ready.y w.ready.cash (w.ready.hub_right q) rfl⟩

/-- Scroll repricing the collar at this aperture.
Its cart is literally the task Trolley. -/
abbrev scroll (q : ℚ) (ag : Aglet I) :
    Scroll (p := b.run.wide) a.van z.j.j (z.perch k) :=
  ⟨q, q, (z.o.strait q).left, (z.o.strait q).right, a.curtain, ag⟩

variable {z k}

namespace Desk

variable (d : z.Desk k)
lemma feeX (t : ℚ) (ag : Aglet I) {fx}
    (counts : a.Counts z.H false z.X (z.perch k).A z.px fx) :
    (d.office t ag).feeX = fx :=
  redeem (z.collar k).dx (z.collar k).H z.px d.ok.1 counts

lemma feeY (t : ℚ) (ag : Aglet I) {fy}
    (counts : a.Counts z.H true z.Y (z.perch k).B z.py fy) :
    (d.office t ag).feeY = fy :=
  redeem (z.collar k).dy (z.collar k).J z.py d.ok.2 counts

end Desk

variable [StationLaw]

namespace Desk

variable (d : z.Desk k)
variable {q t : ℚ} (hq : 0 < q)
variable {ag : Aglet I} (sat : z.satellite k t ag)
include d hq sat

lemma roll : (z.scroll k q ag).Roll := by
  have funded := StationLaw.funded
    ((z.charter (t := t) hq).listed d.valid) sat.1 z.Ω
  exact
    { wages := ⟨_, d.skit.wages⟩
      pay := ⟨_, _, d.skit.enrolled sat.1⟩
      quest := z.performer.shines q
      window := ⟨hq, le_rfl⟩
      reachesX := (z.reaches hq).1
      reachesY := (z.reaches hq).2
      layout := d.valid
      collateral := ⟨funded.ticket, funded.funds⟩ }

lemma wired [TakerLaw] :
    Nonempty ((d.office t ag).Wire (z.cart k q t ag) q q
      (z.o.High (z.task q t)) d.gear.px d.gear.py) := by
  obtain ⟨clasp⟩ := TakerLaw.issue (d.roll hq sat) d.equipped d.ok
    (Office.geared d.file d.skit.validAt)
  exact Office.wire_hall (τ := z.task q t) (g := z.grant q t)
    z.weathered.ready hq rfl sat d.skit.y.healthy d.stock clasp

end Desk

variable [MintLaw] [PricingAPI]
variable [CanvasLaw] [Shuttle.TicketLaw] [DayLaw] [CastLaw] [Price.Brody]
  [Forge.DialLaw] [StoveLaw] [FundingAPI] [Sweep.KiteAPI] [Mountain.CharterLaw] [TakerLaw]

theorem Desk.settled (d : z.Desk k) {q t ag} (hq : 0 < q)
    (sat : z.satellite k t ag) :
    (d.office t ag).Settled z.o (z.grant q t) (z.task q t) z.meter d.gear.py := by
  obtain ⟨wire⟩ := d.wired hq sat
  exact Office.settle (z.charter hq) d.valid sat (d.aligned q) (d.posted sat) wire

variable (z) [SkitLaw]

theorem right {q t : ℚ} (hq : 0 < q) :
    z.o.Right (b.crew z.r) U a.m (z.grant q t) (z.task q t) z.meter := by
  intro k sound
  obtain ⟨d⟩ := z.staff k sound
  obtain ⟨_, sat⟩ := d.satellite t
  exact ⟨(d.settled hq sat).unlocked, fun s => (d.settled hq s).flies⟩

theorem prices (k : Knapsack) {fx fy} (sound : k.Sound)
    (cx : a.Counts z.H false z.X (z.perch k).A z.px fx)
    (cy : a.Counts z.H true z.Y (z.perch k).B z.py fy)
    (t : ℚ) (v : (z.perch k).X.Obj) :
    ∃ (inp : ℂ → Fare) (score : Peak.Score),
      (∀ w : ℍ, inp w = ((z.o.dialX (z.perch k)).price w).fare v) ∧
      z.key.OK ∧ score.OK z.key inp (z.δ * z.w.margin (2 * S.clock.totalDim)) ∧
      ∀ q > (0 : ℚ),
        Prize (z.task q t) (z.o.High (z.task q t)) (z.gift k q t) fx fy v score := by
  obtain ⟨d⟩ := z.staff k sound
  obtain ⟨ag, sat⟩ := d.satellite t
  have top := d.settled (q := 1) one_pos sat
  rw [mul_comm z.δ]
  refine ⟨_, _, fun w => dite_eq_left w.im_pos, top.key, top.ok v, ?_⟩
  rw [← d.feeX t ag cx, ← d.feeY t ag cy]
  exact fun _ hq => (d.settled hq sat).prize v

end Spot
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
