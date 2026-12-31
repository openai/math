module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Thread
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Birth.VintageCamera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Calls
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportContracts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Now
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderLobby

/-!
# The private birth cabinets

Setting up the studio for private-disk passes (ADS `tprivate`).
We turn cameras into cabinets (data `Store.cab`, separately
for each pass). In particular this sets which pens are active,
and which slots can be programmed. Today's year. Mileage costs;
zero offset-width fee.

* `Store.Tender`: basic context including crossing credentials;
  lemmas for transition between the cabinets.
* `Store.Season`: credentials including opening and weather, for
  each pass. Consequences on the tape.
* `Store.Duty`: criteria for the short sector. Consequences towards `Season`.
* `Store.cabin`: the rescue installation for the first pass. Given
  `Season`, the claim it is fit reduces to three main tasks (`fit`):
  geometry of the private world (globe), the rescue booths, and the
  optical windows.
* `Open.pearly_window`, `pearl_ca`, `pearl_cb`: reducing recovery to
  drive and canvas conditions and testing the latter for C packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc

namespace D.Studio.Cabinet

variable [Request] [Design] [Forecast] [Zoom] (b : Cabinet)

abbrev wing (l : Year.Cell) (a : Sky) := ((b.lobby a).stave l).wing

end D.Studio.Cabinet

/-! ## Recovery criterion -/

namespace D.Studio.Cabinet
open T.Fill
variable [Request] [Design] [Forecast] [Block] (b : Cabinet)

/-- Drive derivative vanishes where issuing. -/
abbrev Pearly (a : Sky) :=
  Thread.Dry (b := b.toRoster) (fun l => b.wing l a)

/-- Canvas requirement in a region. -/
def Pearl (a : Sky) (U : Set K4) (l : Year.Cell) : Prop :=
  ∀ e z p, (b.wing l a e).hit z p ∈ U → ((b.lobby a).stave l).Face e z p →
    0.45 ≤ (b.wing l a e).canvas p

variable {b}
omit [Forecast] in
private lemma shade {x y : K} (h : SlotAperture.ShadeLE x y) : x - 0.1 < y := by
  by_contra! hy
  refine h ⟨1 / 10, by norm_num, ?_⟩
  rw [map_div₀, map_one, map_ofNat]
  karith [hy]

omit [Forecast] in
lemma pearly_face {s : Stave K} {e z p} (h : s.Face e z p) :
    0.5 ≤ (s.wing e).shine p.1 ∧ 0 < (s.wing e).canvas p := by
  constructor
  · exact le_of_lt (lt_trans (by karith) (shade h.shine))
  · exact lt_trans (by karith) (shade h.canvas)

lemma pearly_zero (b : Cabinet) (a) : b.Pearly a 0 := by
  intro _ _ w _ _ _
  exact difZ_const ..

variable [Pen.Press] [ArcTheory]

lemma Pearly.pale {a f} (h : b.Pearly a f)
    (hf : ∀ i x, HolAt (f i) x) {l U}
    (hm : ∀ e p, HolAt (b.wing l a e).chart.pos p)
    (k : b.Pearl a U l) {x} (hx : x ∈ U) (q d) :
    (b.snap a l).Pale q (b.ink f l) d x where
  clean e z p hp hs := le_trans (by karith) (k e z p (hp.symm ▸ hx) hs)
  test e z p hp hs j hj t := by
    unfold Pen.Snap.drive
    have dd := Thread.Dry.silent h l e z p (pearly_face hs).1 (k e z p (hp.symm ▸ hx) hs) j hj t
    rw [show (b.snap a l).stave.wing e = b.wing l a e from rfl]
    rw [dd, mul_zero]
    refine ⟨?_, .zero⟩
    rw [b.ink_lane]
    unfold Roster.field
    split
    · exact (hf _ _).comp ((hm _ _).comp ((HolAt.const _).pair HolAt.id))
    · exact ⟨0, .const _⟩

lemma Open.pearly_window [RawTheory] [Pen.Chief] [HaloTheory] (s : b.Open) {a f U q}
    (wide : Avg.Wide (b.y.x * c 75) U) (hq : q ≤ 0.99 * b.y.cap)
    (h : b.Pearly a f)
    (pearl : ∀ l ∈ b.cells, b.Pearl a U l ∨ q ≤ gain b.y l.rank) :
    b.studio.Window b.y b.j a f U q := by
  constructor
  rintro σ _ t rfl rfl fine
  have hol : ∀ i x, HolAt (t.f i) x := fun i x => ⟨_, (fine.f_uniform i).hol x⟩
  refine (s.window wide hq ?_).recover t rfl rfl fine
  refine fun l hl => (pearl l hl).imp_left (fun k x hx => Pearly.pale h hol ?_ k hx _ _)
  intro e p
  have n := (((s.firm.soil (b.leaf l hl)).stave ()).wing e).chart.pos.freeze t.sky
  exact ⟨_, n.hol p⟩

end D.Studio.Cabinet

namespace T.Fill.Birth

open Ultra Stage
open Stage.Scenario
open Silo D D.Studio
open Silo.Tabs Disk Disk.Silver

variable [Request] [Design] [Forecast] [Block]

/-- Coordinates of the installation, including a chart to be used
with our sleeve as its region. -/
structure Store where
  j : Center
  lamp : Lamp
  key : KMat 2 2
  camera : Camera
  frame : KMat 2 2
  chart : Ward.Space
  active : Ward.Tensor

variable [Bell] [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario] [Relay.Press] [Engine]

/-! ## Programs -/

def Pass.cells : Pass → Finset Year.Cell
| .ca | .ax => C
| .cb => full

omit [Bell] [AlmanacTables] in
lemma Pass.cells_C (p : Pass) : C ⊆ p.cells := by
  cases p
  · exact fun _ h => h
  · exact fun _ h => h
  · exact fun _ h => (Passport.mem_outer.mp h).1

abbrev roster (p : Pass) : Roster where
  y := today.year
  cells := p.cells
  ask a b := a ∈ C ∧ b.2.val = 0

lemma enabled_iff (p : Pass) (a b) : (roster p).enabled a b ↔ a ∈ C ∧ b.2.val = 0 :=
  ⟨fun h => h.2, fun h => ⟨p.cells_C h.1, h⟩⟩

def Pass.first : Pass → Year.Rank
| .ca | .ax => 3
| .cb => 0

lemma layers (p : Pass) : (roster p).Layers p.first 3 where
  order := by cases p <;> decide
  first {a} ha := by
    cases p
    · exact (Passport.mem_outer.mp ha).2
    · exact (Passport.mem_outer.mp ha).2
    · exact Nat.zero_le _
  funded hab := (Passport.mem_outer.mp hab.2.1).2

/-! ## The cabinets -/

namespace Store
variable [Aperture] [Vista] [Glide.Loop]
variable (r : Store)

abbrev pose (p : Pass) := r.camera.pose p r.key

abbrev wx (p : Pass) := p.wx r.j r.lamp

abbrev weak (p : Pass) := p.spwx r.j r.lamp

abbrev cab (p : Pass) : Cabinet where
  toRoster := roster p
  stand := .now
  j := p.first
  k := 3
  Λ := hall.lam
  toll := toll
  scene := (r.pose p).scene
  cue := {f | Cue (r.wx p) (Function.uncurry f)}

lemma venue (p : Pass) :
    (r.cab p).venue = Patch.complex (nom r.key) := rfl

lemma wing (p : Pass) a v :
    (r.cab p).wing a v = (r.camera a).wing p v := rfl

variable [Ridge] [Glide.Early] [D.Geo.Widget]

/-- Placement and camera credentials; we do not require activation
results yet. -/
structure Tender : Prop extends Home r.j where
  chalice : Chalice r.j r.lamp r.key
  fluid : silver.Fluid
  deck : r.camera.Loaded r.j r.lamp r.key

namespace Tender
variable {r} (h : r.Tender)
include h

lemma shot {a} (ha : a ∈ C) : (r.camera a).Shot r.j r.lamp r.key a := h.deck.shot ha

private def paint (s : Year.Cell → Stave K) (b : Year.Cell → K4 → K) (g : K4 → KMat 4 4) : Lobby K :=
  ⟨s, g, fun a => Pen.Glass.make (today.leaflet.tau a) g (s a) (b a)⟩

omit h [Ridge] [Glide.Early] [D.Geo.Widget] in
private lemma lobby_eq (p p' : Pass) (v v' : Sky)
    (hs : ∀ a, r.camera.stave p a v = r.camera.stave p' a v')
    (hb : ∀ a, r.camera.band p a v = r.camera.band p' a v')
    (hn : nom r.key v = nom r.key v') :
    (r.cab p).lobby v = (r.cab p').lobby v' := by
  have e := congr (congr (congrArg paint (funext hs)) (funext hb)) hn
  exact e

lemma start : (r.cab .ax).lobby 0 = (r.cab .ca).lobby 0 :=
  lobby_eq _ _ _ _ h.deck.start h.deck.start_band rfl

lemma finish : (r.cab .ax).lobby ![0, 0, 1] = (r.cab .cb).lobby 0 :=
  lobby_eq _ _ _ _ h.deck.finish h.deck.finish_band (by
    rw [nom_hue_zero, nom_hue_zero] <;> funext i <;> fin_cases i <;> rfl)

lemma current_lobby [RSky.Lamp] [Cast] [Stage.Hand] [NomNow] [Warden.Archive] [Warden.Now] (v : K) :
    (r.cab .cb).lobby 0 = current.lobby .full v := by
  have e : (current.ledger v).nom = nom r.key 0 := by
    rw [nom_hue_zero _ (by funext i; fin_cases i <;> rfl)]
    exact Warden.Now.zero h.age v
  have a := h.deck.actual h.toHome (current.ledger v) e
  have e := congr (congr (congrArg paint (funext fun l => (a l).1)) (funext fun l => (a l).2)) e.symm
  exact e

lemma pearl_ca {U} (hu : U ⊆ sleeve r.j r.lamp) (v) {l} (hl : l ∈ C) :
    (r.cab .ca).Pearl v U l := by
  intro e z p hx hs
  rw [wing] at hx ⊢
  have f := h.shot hl
  obtain ⟨g, c⟩ := Cabinet.pearly_face hs
  rw [f.hit] at hx
  by_contra! k
  exact f.danger .ca v e p (lt_of_lt_of_le (by karith) g) c ((k.trans (by karith)).ne) (hu hx)

lemma pearl_cb {U} (hu : ∀ x ∈ U, 0.5 * today.dial.Hdiam < ann.level x) (v) {l} (hl : l ∈ C) :
    (r.cab .cb).Pearl v U l := by
  intro e z p hx hs
  rw [wing] at hx ⊢
  have f := h.shot hl
  obtain ⟨g, c⟩ := Cabinet.pearly_face hs
  rw [f.hit] at hx
  by_contra! k
  have h := f.danger .cb v e p (lt_of_lt_of_le (by karith) g) c ((k.trans (by karith)).ne)
  exact not_lt_of_ge h (hu _ hx)

end Tender

/-! ## Certification: opening, facing, and special weather

We distinguish geometry probes (`wx`) and pass-specific propagation
probes (`weak`). Use the latter for movements, since with short chords
the customer may still need varying widths near the rim of the annulus.
-/

/-- Special weather on tape: test the propagation probes (fixed
predicate, a tape constant in degree). -/
abbrev tint (p : Pass) (f : Strip Unit (Fin 3)) := Cue (r.weak p) (f ())

abbrev tape (p : Pass) (σ : Type) : Tape σ Unit (Fin 3) := fun _ => r.tint p

structure Season : Prop extends r.Tender where
  ready (p) : (r.cab p).Open
  facing (p v i) : Ward.Lattice hall.mz i → (r.cab p).Facing v v i
  strong (p) : Potent (r.weak p)
  move (p) {E} : E ∈ (r.cab p).air.move → ∀ {f}, r.tint p f → r.tint p (Track.echo Prod.snd E f)
  hue (p) : p ≠ .cb → ∀ f ∈ (r.cab p).back, Hue (r.weak p) 0 f
  ribbon : ∀ f ∈ (r.cab .cb).back, silver.Ribbon f

namespace Season
variable {r} (H : r.Season)
include H

lemma sound (p) {σ : Type} {D : Set (MI σ)} (d : MI.Down D) :
    (r.cab p).air.Sound Prod.snd D (r.tape p σ) where
  down := d
  stable _ := (H.strong p).stable
  one := (H.strong p).valid.const _
  mul _ hf hg := (H.strong p).valid.mul hf hg
  signal hf := Cue.sub hf (p.spwx_sub ..)
  echo he _ f := H.move p he f
  translate := by
    obtain ⟨w, h⟩ := (H.strong p).translate
    exact ⟨w, fun _ hf => h hf⟩

variable [Pen.Press] [Pen.Chief]

lemma played (p) (σ : Type) [Finite σ] :
    (r.cab p).studio.Deck Prod.snd (r.tape p ((r.cab p).studio.Tag σ)) where
  mild := mild_sky
  sound := H.sound p (r.cab p).studio.down_domain
  wave _ := (H.strong p).valid.const _

omit [Pen.Press] [Pen.Chief] in
lemma lucid {F} (hf : F ∈ (r.cab .ca).back) : (site r.j r.lamp).Lucid F where
  sharp p hp := Lamp.cue_spectrum.mp ((H.hue .ca (by nofun) F hf).cue hp)
  hol a x _ hp := (H.hue .ca (by nofun) F hf).hol hp (a, x)

end Season

/-! ## Adding short chords

Here is what we require of them (`Duty`). The crew will use both
sectors to operate a cabinet (its opening claim); conversely to add
the movement credentials we need some regularity from such operation,
so we allow that part of duty be conditional on opening.
-/

abbrev short := Passport.inner full

abbrev faces (p : Pass) (a : Year.Cell) :=
  ∀ v i, Ward.Lattice hall.mz i →
      let s := r.camera.stave p a v; let b := r.camera.band p a v
      Passport.Facing (today.year.pen a 20000) (today.leaflet.ratio a) Set.univ i false true s s b b

structure Fast (a : Year.Cell) : Prop where
  facing : r.faces .cb a
  loyalχ i : Loyal (fun v z => ((r.camera a).glass .cb r.key a v).χ i z)
  loyalI i : Loyal (fun v z => ((r.camera a).glass .cb r.key a v).I i z)
  move (e m) : (r.cab .cb).Open → m.Legal toll.wide →
     ∀ {f}, Cue (r.weak .cb) f → Lifts ((r.camera a).op .cb e m f) → Cue (r.weak .cb) ((r.camera a).op .cb e m f)

structure Duty : Prop extends r.Tender where
  inner : ∃ c, Passport.Inner (r.wx .cb) toll (r.pose .cb) full ann occ 0 c
  fast {a} : a ∈ short → r.Fast a

namespace Duty
variable {r}

omit [Bell] [AlmanacTables] [Aperture] [Vista] [Glide.Loop] [Ridge] [Glide.Early] [Geo.Widget] in
lemma sector {p : Pass} {a} (ha : a ∈ p.cells) : a ∈ C ∨ p = .cb ∧ a ∈ short := by
  cases p
  · exact Or.inl ha
  · exact Or.inl ha
  · exact (Passport.inner_or_outer ha).elim (fun h => .inr ⟨rfl, h⟩) .inl

variable (H : r.Duty)
include H

lemma faces {p : Pass} {a} (ha : a ∈ p.cells) : r.faces p a := by
  rcases sector ha with h | ⟨rfl, h⟩
  · exact (H.shot h).facing p
  · exact (H.fast h).facing

lemma valid [Geo.Pair] (p : Pass) : (r.pose p).Valid (r.wx p) toll p.cells := by
  cases p
  · exact H.deck.valid _
  · exact H.deck.valid _
  · obtain ⟨_, h⟩ := H.inner; exact h.merge H.deck.outer

lemma seed {p : Pass} {f} (hf : (r.cab p).Seed f) :
    Dyed (r.wx p) 0 f ∨ p = .cb ∧ Loyal f := by
  cases hf with
  | chi a hh i =>
    rcases sector (p := p) hh with h | ⟨rfl, h⟩
    · exact Or.inl ((H.shot h).dyedχ p i)
    · exact Or.inr ⟨rfl, (H.fast h).loyalχ i⟩
  | inv a hh i =>
    rcases sector (p := p) hh with h | ⟨rfl, h⟩
    · exact Or.inl ((H.shot h).dyedI p i)
    · exact Or.inr ⟨rfl, (H.fast h).loyalI i⟩

variable [Glide.Cap] [Glide.Echo] [ArcTheory] [Forecast.Ready] [IntegrationTheory] [FourierTheory]

lemma seed_hue {p : Pass} {f} (hf : (r.cab p).Seed f) (l : Lifts (Function.uncurry f)) :
    Hue (r.weak p) 0 f ∨ p = .cb ∧ Loyal f := by
  refine (H.seed hf).imp_left (fun h => ?_)
  exact (h.hue l (p.valid _ _) (p.iso_wx _ _ H.toHome)).sub (p.spwx_sub ..)

variable [Pen.Press] [Pen.Chief] [CrewTheory] [ElemTheory]

lemma ribbon (h : (r.cab .cb).Open) {f} (hf : f ∈ (r.cab .cb).back) : silver.Ribbon f := by
  obtain ⟨w, u⟩ := h.backdrop.1
  refine H.toHome.weight.ribbon_pool (P := PA r.j r.lamp) H.fluid ?_ ?_ hf
  · intro g hg a x
    refine ⟨w, ?_⟩
    intro y hy my
    refine (u g (.seed hg)).hol (a, x) (show Arc (fun t => (a, y t)) from ⟨.const _, hy⟩) (fun t ht => ?_)
    exact High.pair (by rw [sub_self]; exact .zero) (mem_disc.mp (my ht))
  · exact fun g hg => (H.seed_hue hg (u g (.seed hg)).lifts).imp_right And.right

variable [AxK.Theory] [Glide.Loop.Layout] [HullTheory]

omit [Pen.Press] [Pen.Chief] [CrewTheory] in
lemma strong (p) : Potent (r.weak p) :=
  H.chalice.potent H.toHome H.fluid p

lemma hue {p} (h : (r.cab p).Open) (n : p ≠ .cb) {f} (hf : f ∈ (r.cab p).back) :
    Hue (r.weak p) 0 f := by
  obtain ⟨w, u⟩ := h.backdrop.1
  refine Hue.pool (w := w) (H.strong p) ?_ ?_ hf
  · exact fun g hg => (u g (.seed hg)).hol
  · exact fun g hg => (H.seed_hue hg (u g (.seed hg)).lifts).resolve_right (fun t => n t.1)

lemma move {p} (h : (r.cab p).Open) {E} (he : E ∈ (r.cab p).air.move) {f} (hf : r.tint p f) :
    r.tint p (Track.echo Prod.snd E f) := by
  have n := (h.mint.clear (β := Unit) mild_sky).2 E he
  obtain ⟨a, hha, e, m, hm, rfl⟩ := he
  change Cue _ ((r.camera a).op p e m (f ()))
  rcases sector (p := p) hha with ha | ⟨rfl, ha⟩
  · cases p
    · exact (H.shot ha).motion .ca (by nofun) e m hm hf
    · exact (H.shot ha).motion .ax (by nofun) e m hm hf
    · exact ((H.shot ha).splice e m hm).move (H.chalice.steep H.toHome) hf n
  · exact (H.fast ha).move e m h hm hf (n.good (f := f) (fun _ => hf.1) ())

theorem season (h : ∀ p, (r.cab p).Open)
    (face : ∀ p v i, Ward.Lattice hall.mz i → (r.cab p).Facing v v i) :
    r.Season where
  toTender := H.toTender
  ready := h
  facing := face
  strong := H.strong
  move p {_} he {_} hf := H.move (h p) he hf
  hue p n _ hf := H.hue (h p) n hf
  ribbon _ hf := H.ribbon (h _) hf

end Duty

/-! ## Installation for rescue -/

def globe : Patch.Globe where
  toSite := site r.j r.lamp
  cup := cup r.j
  space := {r.chart with region := region r.j}
  active := r.active
  frame := r.frame
  world := Ward.weatherMetric r.key Scenario.venue

open D.Studio.Rescue

omit [Block] [Bell] [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario] [Relay.Press] [Engine]
  [Aperture] [Vista] [Glide.Loop] [Ridge] [Glide.Early] [Geo.Widget] in
lemma many (m : Menu) : 1 < Pen.Print.size m := by
  unfold Pen.Print.size; eprice []

def zeroBatch : Fin (Pen.Print.size today.year.menu) :=
  ⟨0, Nat.zero_lt_one.trans (many _)⟩

omit [Relay.Press] [Engine] [Aperture] [Vista] [Glide.Loop] [Ridge] [Glide.Early] [Geo.Widget] in
lemma not_muted : Pen.muted (true, zeroBatch) = false := by
  have := (many today.year.menu).ne
  simp only [Pen.muted, zeroBatch, Bool.true_and]
  exact beq_eq_false_iff_ne.mpr this

variable [Pen.Press] [Pen.Chief]
abbrev bright := r.cab .ca
abbrev plain := r.bright.silent

def cabin : Patch.Cabin where
  toGlobe := r.globe
  year := today.year
  nom := nom r.key
  blank := r.plain.studio
  studio := r.bright.studio
  drive := r.bright.drive
  owner i a := r.bright.wing i.cell a i.wing
  ι := ↥C
  booth i := {
    wing := r.camera.booths i
    slots := r.bright.slots i false (false, zeroBatch) ∪
      r.bright.slots i false (true, zeroBatch)
    sync := r.bright.Facing }
  room := room

namespace Season
variable {r} (H : r.Season)
include H

omit [Pen.Press] [Pen.Chief] in
lemma fair : r.globe.Fair r.bright.air where
  cue h := Lamp.cue_spectrum.mp h
  move {_} he {g} h := Lamp.cue_spectrum.mp (H.move .ca he (f := fun _ => Function.uncurry g) (Lamp.cue_spectrum.mpr h))

lemma icy [CrewTheory] : r.globe.Icy r.plain.studio := by
  refine ⟨_, (H.ready .ca).silent.frost r.bright.silent_studio, fun a a' x hx => ⟨?_, ?_⟩⟩
  · intro l hl
    exact (H.shot hl).twin (v := a) (v' := a') rfl rfl rfl rfl hx
  · intros; rfl

lemma covered [RawTheory]
    (card : ∀ i, Card r.cabin.drive r.cabin.year 3 (r.cabin.booth i)) : r.cabin.Covered where
  housed h := H.chalice.room_inside h.2
  sheltered := H.deck.sheltered
  split := H.deck.split
  owner i m hm := by
    have em : m.cell = i.val ∧ m.wing = false := by
      rcases hm with h | h <;> exact ⟨h.1, h.2.1⟩
    change (fun a => r.bright.wing m.cell a m.wing) = _
    rw [em.1, em.2]
    rfl
  positions i a := ⟨_, ((((H.deck.valid .ca).each i.prop).quality.wing false).chart.pos.freeze a)⟩
  sync _ := H.facing .ca
  card := card

lemma fit [Entry] [Warden.RepairTheory] [AxK.Theory] [Forecast.Ready] [CrewTheory] [RawTheory]
    (g : r.globe.Ready)
    (card : ∀ i, Card r.cabin.drive r.cabin.year 3 (r.cabin.booth i))
    (plain : ∀ a, Patch.Wide r.globe.sleeve → r.plain.studio.Window today.year 3 a 0 r.globe.sleeve (70 * r.cabin.p))
    (lit : ∀ {a f U}, U ⊆ r.globe.sleeve → Patch.Wide U → r.cabin.Clean a f →
      r.bright.studio.Window today.year 3 a f U (70 * r.cabin.p)) :
    r.cabin.Fit where
  toReady := g
  year := by change _ ≤ today.x; rw [H.toHome.x]; eprice []
  near := H.toHome.near _
  blank := {
    silent := r.bright.silent_studio
    mint := by
      have e : r.plain.drive = ∅ := r.plain.drive_empty fun _ _ h => False.elim h.2
      exact Eq.mp (congrArg (r.plain.studio.Mint today.year 3) e) (H.ready .ca).silent.mint
    venue := rfl
    high := price_ofK_iff.mpr H.toHome.hall_lam
    weather := ⟨H.fair, fun a i hi => (H.ready .ca).silent.sync (by
      have v := H.facing .ca a i hi
      exact ⟨v.nom, v.cell⟩)⟩
    icy := H.icy
    window := plain }
  lit := {
    mint := (H.ready .ca).mint
    venue := rfl
    weather := ⟨H.fair, fun a i hi => (H.ready .ca).sync (H.facing .ca a i hi)⟩
    window := lit }
  link := r.bright.single_F_silent
  covered := H.covered card

end Season
/-- Dossier for the birth construction. -/
structure Admit : Prop extends r.Season where
  fit : r.cabin.Fit

end Store
end T.Fill.Birth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
