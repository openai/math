module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Hinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.PoleLiteracy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Route
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Spray

/-!
# Building polar kits

The polar *pen* uses a winding fan (see `Lode` and ADS rgeo):
we fire it charged with wall data as needed to tie the boundary at
its ends, one wall copy at a time. Along each chord we also manufacture a
pulse. Near the middle we detail this pulse with reference to *both*
wall profiles.

Here are the formulas and basic operations for working with them
in an era. `Batch` packages recurring hypotheses for such operations;
we'll secure these (with particular inputs and costs) in staging.
Then we turn to static argument at the waist: pulse shape and switching,
on through erasure claims (`Waist`).
Finally analyze widths and comparisons in an era.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VBrace ZoomCalc.Brace ZoomCalc.ZRead

section

open Ultra ZoomCalc Stage Silo ZoomCalc.Cart Set ZoomCalc.BigZ DSL
open scoped Matrix

section
variable [Zoom] {A : Type}

private theorem fixed_v [Arcs A] (f : K → V4 K → A) {v x u}
    (h : Hol (fun x => f x.1 x.2) (disc u (v, x))) : Hol (f v) (disc u x) :=
  h.comp ((Hol.const v).pair Hol.id) fun _ i => (by simp : High u (v-v)).pair i

private theorem fixed_lifts {X : Type} [Reps A X] (f : K → V4 K → A) {s : Set (V4 K)}
    (h : LiftsOn (fun x : K × V4 K => f x.1 x.2) {x | x.2 ∈ s}) (v) : LiftsOn (f v) s :=
  h.comp ((LiftsOn.const v).pair LiftsOn.id) fun _ i => i
end

/-! ## Pulse -/

namespace Pulse

section
variable {A : Type} [Field A]

def plain (o : Tools A) (η s : A) := o.rise (s/η + 0.5)

/-- Weight based on radius and impact. -/
def mask (o : Tools A) (z j : A) :=
  o.rise (10^3 * (0.35^2 - z^2)) *
    o.rise (10^5 * (0.011^2 - (j^2 - 0.063)^2))

def weight (o : Tools A) (c : V4 A) :=
  mask o (c 1) (c 2) * o.rise (10^6 * (0.005^2 - (c 3)^2))

variable (Z V : V4 A → V4 A) (i : Conduit A)

/-- Wall depth and a normalized version of its rate. -/
def depth (m) (c) := i.w m (Z c)
def rate (m) (c) := i.F m (Z c) ⬝ᵥ V c

def detail (o : Tools A) (η : A) (c : V4 A) :=
  Hinge.merge o.rise η (depth Z i false c) (depth Z i true c)
    (rate Z V i false c) (rate Z V i true c)

def make (o : Tools A) (η : A) (c : V4 A) :=
  Hinge.leanTo (weight o c) (detail Z V i o η c) (plain o η (c 3))

end
end Pulse

variable [Request] [Design] [Forecast]

def Fan.rawZ (F : Fan ℝ) (τ : ℝ) (c : V4 ℝ) :=
  F.bay.cap plain (Geod.Raw.Z τ F.raw (F.bay.param plain c))

def Fan.rawExtras (F : Fan ℝ) (τ : ℝ) (c : V4 ℝ) :=
  let z := Geod.Raw.ride τ F.raw (F.bay.param plain c)
  (z.2, Geod.vel F.g z)

def Fan.rawV (F : Fan ℝ) (τ : ℝ) (c : V4 ℝ) :=
  Render.difZ τ (F.bay.cap plain) (Geod.Raw.Z τ F.raw (F.bay.param plain c))
    (F.bay.unit plain • (F.rawExtras τ c).2)

/-! ## Kit formulas and assembly -/

def thread {A : Type} [Field A] (y : Almanac A) : A := y.width.wide ^ 2

variable [Grain] [Intake] [Lode]

def shell (p : Print) (l : Ledger ℝ) (b : Bool) : Shell ℝ :=
  ⟨capeRaw p.hall b, l.nom, Intake.raw p l b⟩

def castRaw (s : Shell ℝ) (y : Almanac ℝ) : Kit ℝ :=
  let τ := y.leaflet.tau cell
  let F : Fan ℝ := ⟨s.bay, s.g, Lode.box.raw τ s⟩
  ⟨y, F, Pulse.make (F.rawZ τ) (F.rawV τ) s.wall plain (thread y)⟩

def castK [Zoom] (s : Shell K) (y : Almanac K) : Kit K :=
  let F := Lode.box.fan s
  ⟨y, F, Pulse.make F.Z F.V s.wall gloss (thread y)⟩

@[instance_reducible] def makeYard : Yard where
  kitRaw p l b := castRaw (shell p l b) p.year
  kitK p l b :=
    let c := shadowCard p
    castK ⟨cape c.hall b, l.nom, Intake.zoom p l b⟩ c.year

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Pole.makeYard

/-! ## Batches -/

open Geod

variable [Zoom] [Block]

def display (y : Brochure) (b : Bool) : Lode.Display :=
  ⟨cape y.hall b, y.nom, supply y b⟩

variable [Yard]

/-- One successful run. The indices are the spin exponent,
nomination width, and two environmental parameters. -/
structure Batch (y : Brochure) (b : Bool) (β n : ℝ) (m E : K) : Prop where
  kitK (v) : kit y b v = castK ((display y b).shell v) y.slip.toAlmanac
  kitRaw : Yard.kitRaw = fun p l b => castRaw (shell p l b) p.year
  supplied : Supplied y b
  city : City y.hall b β
  firing : Lode.Firing Lode.box (K.real Grain.p) m E β
  profile (v) : Round.Profile m y.hall.s E (y.nom v)
  metric : UniformZ n (Function.uncurry y.nom)
  nonneg : 0 ≤ n
  coin : Price 0 (y.hall.d ^ s 610)
  penny : Price 0 (y.hall.d ^ s 620)
  sway (v w) : Lode.Changed ((display y b).shell v) ((display y b).shell w)
    (y.hall.d ^ s 610 * min 1 |w-v|)
  literate : Literate y
  yearLink : y.slip.toAlmanac.Link y.print.year
  bayLink : (cape y.hall b).Link (capeRaw y.print.hall b)
  fine : Fine (Lode.cost (β+n)) (y.print.year.leaflet.tau cell)
  wide : ExactPrice y.slip.fee.wide y.slip.width.wide
  positive : 0 < y.slip.fee.wide

/-! ## Coordinates and readings in a live fan -/

section
omit [Request] [Design] [Forecast] [Grain] [Intake] [Lode] [Block] [Yard]

namespace Rides

variable {t : ℝ} {w : Geod.Scale} {d : Guide K} {u : Coord K}
    (r : d.Ready t w u)
include r

theorem det [GenericTheory] : (d.g (d.ride u).1).det ≠ 0 := by
  obtain ⟨_, _, _, k, _⟩ := r.safe.tank
  refine (k.bounds (t := 1) ⟨zero_le_one, le_rfl⟩ ?_).det_ne
  rw [track_one]
  change size ((d.ride u).1 - (d.ride u).1) ≤ _
  rw [sub_self, size_zero]
  exact (mul_pos k.pos_r k.pos_x).le

variable [ShootAPI]

theorem ride : HolAt d.ride u := by
  simpa only [Guide.report, sub_add_cancel] using
    r.ride_fair.holAt.fst.add (HolAt.const (d.Z u, 0))

theorem pos : HolAt d.Z u := (ride r).fst

variable [ArcTheory]

theorem heading : d.heading u = Geod.vel d.g (d.ride u) :=
  ((ride r).difZ_fst _).trans (congrArg Prod.fst r.ride_time)

theorem hol : HolAt d.heading u := (pos r).holAt_difZ_const _

end Rides

end

def Kit.step (k : Kit ℝ) := k.year.leaflet.tau cell

def Kit.trackRaw (k : Kit ℝ) (c : V4 ℝ) :=
  (k.fan.rawZ k.step c, k.fan.rawV k.step c, k.fan.rawExtras k.step c)

/-- Link up to launching. -/
structure Kit.Manifest (k : Kit K) (r : Hy (Kit ℝ)) : Prop where
  year : k.year.Link r.year
  bay : k.fan.bay.Link r.fan.bay
  g : ZoomCalc.Models k.fan.g r.fan.g
  charge : k.fan.charge.Link r.fan.charge

namespace Kit

section
omit [Grain] [Intake] [Lode] [Block] [Yard]

variable {β w : ℝ} {k : Kit K}

/-- Underway, at this cost. -/
structure Live (k : Kit K) (β w : ℝ) : Prop where
  temper : Lode.Temper k.fan.bay β
  fire {c} : c ∈ cabin → Lode.Fires k.fan β w c (k.coord c)

namespace Live

variable (h : k.Live β w)
include h

local notation "F" => Kit.fan k
local notation "B" => Fan.bay (Kit.fan k)

section
variable {c : V4 K} (hc : c ∈ cabin)
include hc

theorem ready : (F).guide.Ready (Lode.cost w) Lode.unit (k.coord c) :=
  (h.fire hc).guide

theorem north : 0 < (B).orient (k.jump c) 3 := (h.fire hc).north

theorem jump : k.jump c = (B).cart gloss ((F).Z c) :=
  (h.temper.cart_cap _ (h.north hc)).symm

theorem zone : (F).Z c ∈ block := by
  rw [block, mem_ofPred]
  vbrace [cabin_box hc, (h.fire hc).line.val, show line c 1 = c 1 from rfl, a_line c]

theorem cone : k.jump c ∈ (B).cone :=
  h.jump hc ▸ h.temper.cart_in' (h.zone hc)

variable [ArcTheory] [ShootAPI]

theorem hol : HolAt (F).track c := by
  have j := h.ready hc
  have z := (h.fire hc).hol
  have p : HolAt k.coord c := ⟨0, (B).hol_param _⟩
  exact z.pair ((z.holAt_difZ_const _).pair
    (((Rides.ride j).snd.pair (Rides.hol j)).comp p))

theorem velocity [ElemTheory] :
    (F).V c = difZ ((B).cap gloss) (k.jump c)
      ((B).unit gloss • ((F).extras c).2) := by
  have g := Rides.pos (h.ready hc)
  let e : V4 K := ![0, 0, 0, 1]
  have d : Tip c e k.jump ((B).unit gloss • ((F).extras c).2) := by
    refine (((Tip.id c e).param _).through g).set ?_
    refine Eq.trans ?_ (g.difZ_dir_smul _ (0, 1))
    exact congrArg (difZ _ _) (by simp [Bay.dparam, e, Bay.dlabel, fireLabel])
  exact (d.through ⟨0, Bay.hol_cap (h.cone hc)⟩).val

end

variable {r : Hy (Kit ℝ)} (m : k.Manifest r)
include m

theorem guide (a u) : (F).guide.Models u r.fan.raw a := by
  refine ⟨fun _ _ _ l => m.bay.start trivial (m.bay.normLabel h.temper.toPositive trivial l),
    fun _ _ _ l => m.charge.lead trivial l, fun _ _ _ l => ?_, fun _ _ _ _ _ l => m.g trivial l⟩
  unfold Fan.guide Fan.raw Fan.guideAt
  dsimp only
  zread [m.charge.tilt trivial l, m.bay.s]
  exact h.temper.s.ne'

variable [ShootAPI] (tau : Fine (Lode.cost w) r.step)
include tau

theorem ride {c} (hc : c ∈ cabin) {c' : Hy (V4 ℝ)} (l : Reads c c') :
    Reads ((F).guide.ride (k.coord c))
      (Geod.Raw.ride r.step r.fan.raw (r.fan.bay.param plain c')) :=
  (h.ready hc).ride_reads (h.guide m _ _) tau (m.bay.param trivial l)

theorem jumpReads : ModelsOn k.jump r.jumpRaw cabin :=
  fun _ hc _ l => (h.ride m tau hc l).fst

theorem pos : ModelsOn (F).Z (r.fan.rawZ r.step) cabin :=
  fun _ hc _ l => m.bay.cap h.temper.toPositive (h.north hc).ne' (h.jumpReads m tau hc l)

variable [ArcTheory] [GenericTheory]

theorem extras : ModelsOn (F).extras (r.fan.rawExtras r.step) cabin := by
  intro c hc c' l
  have p := h.ride m tau hc l
  let z := (F).guide.ride (k.coord c)
  have g : Reads ((F).guide.g z.1) (r.fan.g (r.jumpRaw c')) := m.g trivial p.fst
  refine p.snd.pair ?_
  change Reads ((F).guide.heading (k.coord c)) (Geod.vel _ _)
  rw [Rides.heading (h.ready hc)]
  unfold Geod.vel
  zread [p]
  exact g.inv_mat (Rides.det (h.ready hc))

variable [ElemTheory] [TransferTheory] [FilterTheory]

theorem velocityReads : ModelsOn (F).V (r.fan.rawV r.step) cabin := by
  intro c hc c' l
  have atCap : ModelsOn ((B).cap gloss) (r.fan.bay.cap plain) (disc 0 (k.jump c)) := by
    refine (m.bay.cap h.temper.toPositive).mono fun _ hx => (Bay.cone_pos ?_).ne'
    rw [h.jump hc] at hx
    exact h.temper.cart_in (h.zone hc) (small_by hx (by zprice []) (by brace))
  obtain ⟨_, _, hr, hp, hd, _⟩ := show Fine _ _ from tau
  rw [h.velocity hc]
  exact atCap.render_difZ (Bay.hol_cap (h.cone hc)) hr hp hd hd.le
    (h.jumpReads m tau hc l) (m.bay.unit.smul (h.extras m tau hc l).snd)

theorem track : ModelsOn (F).track r.trackRaw cabin :=
  fun _ hc _ l => (h.pos m tau hc l).pair
    ((h.velocityReads m tau hc l).pair (h.extras m tau hc l))

end Live
end
end Kit

/-! ## Shifts -/

section
omit [Request] [Design] [Forecast] [Grain] [Intake] [Lode] [Block] [Yard]

def tvec3 (t : K) : Launch K := ![t, 0, 0]

theorem shift3 (l : Launch K) (t : K) :
    l + tvec3 t = ![l 0 + t, l 1, l 2] :=
  ext3 rfl (add_zero _) (add_zero _)

theorem cabin_shift {c} (hc : c ∈ cabin) (t : K) : c + tvec t ∈ cabin := by
  rw [shift4]; exact hc

namespace Bay
variable (B : Bay K)

theorem label_shift (l t) :
    B.label (l + tvec3 t) = B.label l + tvec3 t := by rw [shift3, shift3]; rfl

theorem normLabel_shift (l t) :
    B.normLabel (l + tvec3 t) = B.normLabel l + tvec3 t := by rw [shift3, shift3]; rfl

theorem start_shift (l t) :
    B.start gloss (l + tvec3 t) = B.start gloss l + tvec (bitSign B.south * t) := by
  unfold start
  rw [← B.cart_shift, shift3, shift4]; rfl

theorem param_shift (c t) :
    B.param gloss (c + tvec t) = B.param gloss c + (tvec3 t, 0) := by
  rw [shift4]
  unfold param
  simp only [Prod.mk_add_mk, add_zero, shift3]
  rfl

end Bay
end

namespace Batch

variable {y : Brochure} {b : Bool} {β n : ℝ} {m E : K}
    (h : Batch y b β n m E)
include h

local notation "B" => cape y.hall b
local notation "D" => display y b
local notation "k" => kit y b
local notation "η" => thread y.slip.toAlmanac

variable {v : K} {c : V4 K}

/-! ## Unpacking -/

theorem fan (v) : (k v).fan = Lode.box.fan ((D).shell v) := by rw [h.kitK]; rfl

theorem year (v) : (k v).year = y.slip.toAlmanac := by rw [h.kitK]; rfl

theorem bay (v) : (k v).fan.bay = B := by rw [h.fan]; rfl

theorem g (v) : (k v).fan.g = y.nom v := by rw [h.fan]; rfl

theorem pulse (v) :
    (k v).pulse = Pulse.make (k v).fan.Z (k v).fan.V (supply y b v) gloss η := by
  rw [h.kitK]; rfl

theorem paid : n ≤ β+n := le_add_of_nonneg_left h.city.beta

theorem base_nonneg : 0 ≤ β+n := h.nonneg.trans h.paid

theorem cost : β+n ≤ Lode.cost (β+n) :=
  le_mul_of_one_le_left h.base_nonneg (by norm_num)

theorem weight : ExactPrice (2 * y.slip.fee.wide) η := by
  unfold thread
  zprice [h.wide]

theorem thin : High y.slip.fee.wide η := by
  zprice [h.weight, h.positive]

theorem thread_pos : 0 < η := sq_pos_of_ne_zero (by zprice [h.wide])

theorem tiny [GenericTheory] : η ≤ 0.00000001 := by
  refine le_trans (le_abs_self _) ?_
  rw [← Sizes.scalar]
  exact small_by (h.thin.mono h.positive.le) (by zprice []) (by brace)

theorem joint : Lode.Joint D m E β (β+n) := by
  have met : UniformZ (β+n) (Function.uncurry y.nom) :=
    ⟨h.metric.lifts, fun x => (h.metric.hol x).mono (fun _ e => High.mono e h.paid)⟩
  have wet {x} (hx : x ∈ trench) (i v) :
      Hol ((D).normal i) (disc (β+n) (v, x)) :=
    (h.supplied.wet h.base_nonneg (fun _ _ => met.hol _) i x hx).snd.fst
  refine ⟨?_, met, fun i => (h.supplied.lifts i).snd.fst, wet⟩
  intro v
  refine ⟨h.city.toTemper, h.profile v, h.supplied.good v, le_add_of_nonneg_right h.nonneg,
    ⟨fixed_lifts (s := univ) y.nom met.lifts v, fun X => fixed_v y.nom (met.hol (v, X))⟩, ?_⟩
  exact fun {x} hx i => fixed_v (fun v => (supply y b v).F i) (wet hx i v)

theorem good (v) : Lode.Good (k v).fan (supply y b v) β (β+n) := by
  rw [h.fan]; exact h.firing.good (h.joint.ready v) rfl

theorem fire (v) (hc : c ∈ cabin) :
    Lode.Fires (k v).fan β (β+n) c ((k v).coord c) :=
  (h.good v).fires hc

theorem dry : Lode.Dry (fun v => (k v).fan.charge) (β+n) := by
  simp only [h.fan]; exact h.firing.dry h.joint rfl

theorem soaked : Soaked y b n :=
  fun _ _ hc => ⟨hc, h.nonneg, fun _ _ _ => h.metric.hol _, fun _ => h.metric.hol _⟩

theorem drift [GenericTheory] {z n'} (h' : Batch z b β n' m E)
    (hall : z.hall = y.hall) {v' d}
    (e : Lode.Changed ((D).shell v) ((display z b).shell v') d) (hc : c ∈ cabin) :
    size ((k v).fan.track c - (kit z b v').fan.track c) ≤ d := by
  have a := h.firing.drift (h.joint.ready v) rfl (h'.joint.ready v')
    (congrArg (cape · b) hall) e hc
  rw [h.fan, h'.fan]
  exact size_prod_le a.pos (size_prod_le a.vel a.extras)

/-! ## Links -/

theorem live (v) : (k v).Live β (β+n) :=
  ⟨h.bay v ▸ h.city.toTemper, h.fire v⟩

theorem manifest {l : Hy (Ledger ℝ)} (e : (y.ledger v).Link l) :
    (k v).Manifest (Yard.kitRaw y.print l b) := by
  rw [h.kitRaw, h.kitK]
  exact
    { year := h.yearLink
      bay := h.bayLink
      g := e.nom
      charge := h.firing.link (r := fun [_u : UIdx] => shell y.print l b) (h.joint.ready v) rfl
        ⟨h.bayLink, e.nom, h.supplied.link e⟩ h.fine }

theorem step (l : Hy (Ledger ℝ)) : Fine (Lode.cost (β+n)) (Yard.kitRaw y.print l b).step := by
  rw [h.kitRaw]; exact h.fine

section
variable [ShootAPI] [ArcTheory] [GenericTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem track :
    LiftsOn (fun x : K × V4 K => (k x.1).fan.track x.2) {x | x.2 ∈ cabin} :=
  h.literate.liftsOn (fun [_] l => (Yard.kitRaw y.print l b).trackRaw)
    (fun _ _ e => (h.live _).track (h.manifest e) (h.step _))

theorem lifts (v) : LiftsOn (k v).fan.track cabin :=
  fixed_lifts (fun v => (k v).fan.track) h.track v

theorem chamber (v) : Chamber (k v).fan where
  lifts := (h.lifts v).fst
  liftsV := (h.lifts v).snd.fst
  hol e := (h.fire v e).hol
  straight e := (h.fire v e).line
  direction e := (h.fire v e).direction

theorem lip [IntegrationTheory] (v) :
    SizeLip (1/(B).p^105) (k v).fan.track cabin := by
  have p : Brace.Initial 200 (B).p := h.city.p_small
  refine cabin_solid.lip (h.lifts v) (fun _ e => (h.live v).hol e)
    (fun c hc d hd => size_prod_le ?_ ?_)
  · rw [← ((h.live v).hol hc).difZ_fst]
    exact ((h.chamber v).z_dif hc d hd).trans (by brace [] p)
  · rw [← ((h.live v).hol hc).difZ_snd]
    refine size_prod_le ?_ ?_
    · rw [← ((h.live v).hol hc).snd.difZ_fst]
      exact ((h.chamber v).v_dif hc d hd).trans (by brace [] p)
    · rw [← ((h.live v).hol hc).snd.difZ_snd]
      exact ((h.fire v hc).extras_dif d hd).trans (by rw [h.bay]; brace [] p)

end

/-! ## Launching and the spray -/

theorem param (v c) : (k v).coord c = (B).param gloss c := by rw [Kit.coord, h.bay]

theorem launch (v l) : (k v).jump (withLast l 0) = (B).start gloss l := by
  rw [Kit.jump, h.param]
  unfold Guide.Z Guide.ride Guide.run
  simp only [Bay.param, fire_withLast, last_withLast, mul_zero, sail_zero]
  change (k v).fan.bay.start _ ((k v).fan.bay.normLabel ((B).label l)) = _
  rw [h.bay, h.city.normLabel_label]

theorem along_zero (v c) : (k v).jump (along c 0) = (B).start gloss (fireLabel c) := by
  rw [along, mul_zero, h.launch]

theorem foot_at (v l) (hl : l ∈ field) :
    (k v).fan.Z (withLast l 0) = foot gloss l := by
  change (k v).fan.bay.cap gloss ((k v).jump _) = _
  rw [h.launch, h.bay]
  apply h.city.cap_cart
  refine h.city.r_pos ?_
  change |l 1| ≤ _
  brace [hl.1]

omit [Request] [Design] [Forecast] [Grain] [Intake] [Lode] [Block] [Yard] h in
theorem foot_alley {l} (hl : l ∈ field) {i} (hu : l ∈ due i) :
    foot gloss l ∈ alley := by
  refine ⟨?_, ?_⟩
  · change |l 1| ≤ _
    brace [hl.1]
  · brace [a_foot l, hu.2]

theorem damp {u} (s : Wet y b v u c) :
    Hol (fun x => (k x.1).fan.table x.2) (disc u (v, fireLabel c)) := by
  simp only [h.fan]
  have g := (berth_cabin s.mem).1
  refine h.firing.damp h.joint rfl g ⟨s.nonneg, ?_, fun {i} hi => ?_⟩
  · have j := s.along (t := 0) ⟨le_rfl, zero_le_one⟩
    rw [h.along_zero] at j; exact j
  · exact (h.supplied.small s.nonneg s.bathed i _ (foot_alley g hi)).snd.fst

theorem sway_track [GenericTheory] (v v') (hc : c ∈ cabin) :
    size ((k v').fan.track c - (k v).fan.track c)
      ≤ y.hall.d ^ s 610 * min 1 |v'-v| := by
  rw [abs_sub_comm]
  exact h.drift h rfl (h.sway _ _) hc

theorem spray [ShootAPI] [ArcTheory] [GenericTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] : Spray y b β (β+n) :=
  ⟨h.bay, h.g, h.city,
    fun v _ hc => h.param v _ ▸ h.fire v hc,
    h.chamber, h.lip, h.coin,
    fun _ _ _ => h.sway_track _ _, h.damp⟩

/-! ## Comparing runs

Here we invoke the locality of the fan charge construction
*and* the locality of the geodesic flow. Both have
versions for time shifts. This will be used again for recovery.
-/

/-- For this readiness call we can enlarge the width fee. -/
theorem ready_more {u : ℝ} (un : β+n ≤ u) (v) (hc : c ∈ cabin) :
    (k v).fan.guide.Ready (Lode.cost u) Lode.unit ((B).param gloss c) := by
  rw [h.fan]
  have i := h.joint.ready v
  have j : Lode.Ready ((D).shell v) m E β u :=
    ⟨i.temper, i.profile, i.wall, i.base.trans un,
      ⟨i.metric.lifts, fun _ => (i.metric.hol _).mono (fun _ s => High.mono s un)⟩,
      fun hx a => (i.wide hx a).mono (fun _ s => High.mono s un)⟩
  exact ((h.firing.good j rfl).fires hc).guide

section
variable {z : Brochure} {n' : ℝ} {v' t : K}
    (h' : Batch z b β n' m E) (hall : z.hall = y.hall)
include h' hall

local notation "k'" => kit z b

/-- Hypotheses of the matching call: nominal agreement
throughout the chord prefix, and wall agreement at launch when due.
Conclusions cover launching and travel. -/
theorem follow [MatchAPI] (hc : c ∈ cabin)
    (nom : ∀ d ∈ Icc 0 1, ∀ᶠ X in nhdsZ ((k v).jump (along c d)),
      z.nom v' (X + tvec (bitSign b*t)) = y.nom v X)
    (wall : ∀ i, fireLabel c ∈ due i →
      ∀ᶠ x in nhdsZ (foot gloss (fireLabel c)),
        (supply z b v').F i (x + tvec t) = (supply y b v).F i x) :
    (k' v').fan.table (fireLabel c + tvec3 t) = (k v).fan.table (fireLabel c) ∧
    (k' v').jump (c + tvec t) = (k v).jump c + tvec (bitSign b*t) := by
  let dt := bitSign b * t
  let l := fireLabel c
  let a := (B).param gloss c
  let G := (k v).fan.guide
  let G' := (k' v').fan.guide
  have bay := congrArg (cape · b) hall
  have tau : ∀ᶠ u in nhdsZ l,
      (k' v').fan.table (u + tvec3 t) = (k v).fan.table u := by
    rw [h.fan, h'.fan]
    refine h.firing.same (h.joint.ready v) rfl (h'.joint.ready v') bay hc.1
      ⟨?_, fun i => wall _ i⟩
    have g := nom 0 ⟨le_rfl, zero_le_one⟩
    rw [h.along_zero] at g
    exact g
  obtain ⟨w, e⟩ := mem_nhdsZ.mp tau
  refine ⟨e (by simp [l]), ?_⟩

  -- Match inputs at a common width.
  let u := max (β+n) (β+n')
  let mot : Motion := ⟨1, tvec dt⟩
  have cond : mot.Match (Lode.cost u) G G' a (tvec3 t) := by
    refine ⟨by simp [mot], ?_, ⟨w+β, ?_⟩, ?_⟩
    · have f : 0 ≤ Lode.cost u :=
        mul_nonneg (by norm_num) (h.base_nonneg.trans (le_max_left ..))
      change Price _ (1 : Mat4 K)
      zprice [f]
    · intro x hx
      have g := h.city.normLabel (show High (w+β) (x-(B).label l) from hx)
      rw [h.city.normLabel_label] at g
      have launch := e g
      simp only [mem_ofPred] at launch
      rw [Fan.table, Fan.table, h.bay, h'.bay, bay, Bay.label_shift, h.city.label_normLabel] at launch
      have j := congrArg (fun x => x.2.1) launch
      dsimp only at j
      simp only [G, G', mot, Fan.guide, Fan.guideAt, h.bay, h'.bay, bay,
        Motion.pos, Matrix.one_mulVec]
      rw [Bay.normLabel_shift, Bay.start_shift, j]
      exact ⟨rfl, congrArg Prod.fst launch, rfl⟩
    · intro d hd
      have f := nom d hd
      rw [Kit.jump, h.param, Bay.param_along] at f
      obtain ⟨p, g⟩ := mem_nhdsZ.mp f
      refine ⟨p, fun x hx => ?_⟩
      change (k v).fan.g x = (1 : Mat4 K)ᵀ * (k' v').fan.g ((1 : Mat4 K) *ᵥ x + tvec dt) * 1
      rw [h.g, h'.g, Matrix.one_mulVec, Matrix.transpose_one, one_mul, mul_one]
      exact (g hx).symm

  -- Ride.
  have r := h'.ready_more (u := u) (le_max_right ..) v' (cabin_shift hc t)
  rw [bay, Bay.param_shift] at r
  have i := congrArg Prod.fst (cond.ride (h.ready_more (le_max_left ..) v hc) r a (by simp))
  rw [Kit.jump, Kit.jump, h.param, h'.param, bay, Bay.param_shift]
  simp only [Motion.phase, mot, Motion.pos, Matrix.one_mulVec] at i
  exact i

end

section
variable [MatchAPI] [GenericTheory]
variable {v' t : K}
    (time : inTime (y.nom v) (y.nom v') (bitSign b*t))

omit [Request] [Design] [Forecast] [Grain] [Intake] [Lode] [Block] [Yard] h [MatchAPI] in
theorem alley_disc {x} (hx : x ∈ alley) : disc 0 x ⊆ trench := by
  intro z hz
  have d : size (z-x) ≤ 0.001 := small_by hz (by zprice []) (by brace)
  rw [trench, mem_ofPred]
  have j : |a z ^ 2 - a x ^ 2| ≤ 0.01 := by
    rw [a, a, norm_sq, norm_sq]
    vbrace [hx.2, d]
  vbrace [hx.1, hx.2, d, j]

include time

theorem echo (hc : c ∈ cabin) :
    (k v').fan.table (fireLabel c + tvec3 t) = (k v).fan.table (fireLabel c) ∧
    (k v').jump (c + tvec t) = (k v).jump c + tvec (bitSign b*t) := by
  refine h.follow h rfl hc ?_ ?_
  · intro d hd
    have g : along c d ∈ cabin := by
      refine ⟨hc.1, ?_⟩
      change |c 3 * d| ≤ 2
      brace [hc.2, hd]
    refine mem_nhdsZ.mpr ⟨0, fun X hx => time _ ?_⟩
    have r := h.live v
    rw [r.jump g] at hx
    exact Bay.cone_facing (r.temper.cart_in (r.zone g)
      (small_by hx (by zprice []) (by brace)))
  · intro i hi
    refine mem_nhdsZ.mpr ⟨0, fun x hx => ?_⟩
    have e := h.supplied.echo time i x (alley_disc (foot_alley hc.1 hi) hx)
    exact congrArg (fun x => x.2.1) e

theorem echo_Z (hc : c ∈ cabin) :
    (k v').fan.Z (c+tvec t) = (k v).fan.Z c + tvec t := by
  change (k v').fan.bay.cap gloss ((k v').jump _) =
    (k v).fan.bay.cap gloss ((k v).jump c) + tvec t
  rw [(h.echo time hc).2, h.bay, h.bay, Bay.cap_shift]
  rw [show (B).south = b from rfl, bitSign_twice]

theorem echo_V [ArcTheory] (hc : c ∈ berth) :
    (k v').fan.V (c+tvec t) = (k v).fan.V c := by
  have a := berth_cabin hc
  let e : V4 K := ![0, 0, 0, 1]
  have i := ((Tip.id c e).add (.const (tvec t))).through
    (h.fire v' (cabin_shift a t)).hol
  have l := (Tip.ofHol (h.fire v a).hol e).add (.const (tvec t))
  rw [add_zero] at i l
  refine (i.congr ?_).val.symm.trans l.val
  exact mem_nhdsZ.mpr ⟨0, fun _ hx => h.echo_Z time (berth_disc hc hx)⟩

end
end Batch

end

/-!
# At the polar waist

Given a fan and trench, with launch and tangency, study the pulse
and motion along chords at the polarized seam. We give one-dimensional
switching and erasing arguments on this static picture. They will
also work with changing widths and if we compare against the wall
of a different day.
-/

section

open Ultra ZoomCalc Stage Silo ZoomCalc.Cart Set ZoomCalc.BigZ DSL
open scoped Matrix

variable [Zoom]

/-! ## Switch cutoffs -/

namespace Pulse
open Hinge

variable {z j s η : K} {c : V4 K}

local notation "r" => K.smoothTransition

theorem rise_needed {x : K} (h : r x ≠ 0) : 0 < x :=
  lt_of_not_ge fun e => h (K.smoothTransition.zero_of_nonpos e)

theorem cut_needed {x k d : K} (pk : 0 < k) (pd : 0 < d)
    (h : r (k * (d^2 - x^2)) ≠ 0) : |x| < d :=
  lt_of_pow_lt_pow_left₀ 2 pd.le (by
    rw [sq_abs]
    exact sub_pos.mp (pos_of_mul_pos_right (rise_needed h) pk.le))

/-- Around the seam incidence. -/
def fringe (z j : K) : Prop := |z| ≤ 0.35 ∧ |j| ∈ Icc 0.227 0.274

theorem mask_needed (h : mask gloss z j ≠ 0) : fringe z j := by
  obtain ⟨h, k⟩ := mul_ne_zero_iff.mp h
  unfold fringe
  refine ⟨(cut_needed (by brace) (by brace) h).le, ?_⟩
  have i := cut_needed (by brace) (by brace) k
  brace [i, K.sqrt_sq_eq_abs j]

theorem weight_needed (h : weight gloss c ≠ 0) :
    fringe (c 1) (c 2) ∧ |c 3| < 0.005 := by
  obtain ⟨p, q⟩ := mul_ne_zero_iff.mp h
  refine ⟨mask_needed p, ?_⟩
  exact cut_needed (by brace) (by brace) q

theorem mask_one (hz : |z| ≤ 0.30) (hj : |j| ∈ Icc 0.23 0.27) :
    mask gloss z j = 1 := by
  refine (congrArg₂ (· * ·) (K.smoothTransition.one_of_one_le ?_)
    (K.smoothTransition.one_of_one_le ?_)).trans (one_mul _)
  · brace [hz]
  · brace [hj, sq_abs j]

theorem weight_inner (h : |c 3| ≤ 0.004) :
    weight gloss c = mask gloss (c 1) (c 2) :=
  (congrArg₂ (· * ·) rfl (K.smoothTransition.one_of_one_le (by brace [h]))).trans (mul_one _)

private theorem mul_mem {x y : K} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    x*y ∈ Icc 0 1 := by brace [hx, hy]

theorem mask_mem (z j : K) : mask gloss z j ∈ Icc 0 1 :=
  mul_mem (rise_mem _) (rise_mem _)

theorem weight_mem (c) : weight gloss c ∈ Icc 0 1 :=
  mul_mem (mask_mem _ _) (rise_mem _)

theorem plain_mem (η s : K) : plain gloss η s ∈ Icc 0 1 :=
  rise_mem _

theorem plain_zero (hp : 0 < η) (h : s ≤ -η) : plain gloss η s = 0 :=
  K.smoothTransition.zero_of_nonpos (by
    have i : s/η ≤ -1 := (div_le_iff₀ hp).mpr (by simpa)
    brace [i])

theorem plain_one (hp : 0 < η) (h : η ≤ s) : plain gloss η s = 1 :=
  K.smoothTransition.one_of_one_le (by
    have i : 1 ≤ s/η := (le_div_iff₀ hp).mpr (by simpa)
    brace [i])

theorem plain_mono (hp : 0 < η) : Monotone (plain gloss η) :=
  fun _ _ h => K.smoothTransition.monotone
    (add_le_add (div_le_div_of_nonneg_right h hp.le) le_rfl)

end Pulse

/-! ## Wall depth controls -/

def plumb (x : V4 K) := put 0 0 (y x)

theorem plumb_tip (x v) : Tip x v plumb (plumb v) :=
  (Tip.const (0 : K)).build (.const 0) (Tip.id x v).tailY

namespace Conduit.GoodAt
variable {i : Conduit K} {B : Bay K} {m : Bool} {x : V4 K}
    (g : i.GoodAt B m x)
include g

theorem depth_close : |i.w m x - (a x - 0.25)| ≤ 0.00001 := by
  rw [← Sizes.scalar]; exact g.depth.val

theorem field_close : size (i.F m x - plumb x) ≤ 0.00001 := g.field.val

theorem field_size (hx : x ∈ trench) : size (i.F m x) ≤ 1 := by
  vbrace expanding [plumb] [hx.2, g.field_close]

variable [ArcTheory] [GenericTheory]

theorem field_dif (v) :
    size (difZ (i.F m) x v - plumb v) ≤ 0.00001 * size v := by
  have e : Error (i.F m) plumb x _ := g.field
  rw [← (plumb_tip x v).val]
  exact e.dif_bound g.hol_F (plumb_tip x v).hol v

theorem field_lip (v) (hv : size v ≤ 1) :
    size (difZ (i.F m) x v) ≤ 2 := by
  vbrace expanding [plumb] [g.field_dif v, hv]

omit [ArcTheory] [GenericTheory] in
theorem depth_lip (hx : x ∈ trench) (v) (hv : size v ≤ 1) :
    size (difZ (i.w m) x v) ≤ 40 := by
  obtain ⟨_, p, e⟩ := g.normal
  rw [e, Sizes.scalar]
  vbrace [p, g.field_size hx, hv]

end Conduit.GoodAt

/-! ## Waist data and chord notation -/

variable [Request] [Design] [Forecast]

structure Waist (k : Kit K) (i : Conduit K) (η : K) : Prop where
  chamber : Chamber k.fan
  wall : i.Good k.fan.bay
  pulse : k.pulse = Pulse.make k.fan.Z k.fan.V i gloss η
  η_pos : 0 < η
  tiny : η ≤ 1e-8
  foot_at {l} : l ∈ field → k.fan.Z (withLast l 0) = foot gloss l
  tangent {l m} : l ∈ field → l ∈ tie m →
    i.F m (foot gloss l) ⬝ᵥ k.fan.V (withLast l 0) = 0

namespace Waist

open Hinge Pulse

variable (k : Kit K) (i : Conduit K)

def safe (l : Launch K) (s : K) : Prop :=
  withLast l s ∈ cabin ∧ k.fan.Z (withLast l s) ∈ trench

def mark (l m s) := Pulse.depth k.fan.Z i m (withLast l s)
def slope (l m s) := Pulse.rate k.fan.Z k.fan.V i m (withLast l s)

section
variable {k i} {η : K} (h : Waist k i η)
include h
variable {l : Launch K} {s t : K}

omit [Request] [Design] [Forecast] h in
theorem cross (x v : V4 K) : plumb x ⬝ᵥ v = y x ⬝ᵥ y v := by
  simp [dotProduct, Fin.sum_univ_succ, plumb, y, put]

omit [Request] [Design] [Forecast] h in
theorem point_size (c : V4 K) : size (pointing c) ≤ 1 := by
  vbrace expanding [pointing] [omega_size (c 1)]

theorem speed {c} (hc : c ∈ cabin) : size (k.fan.V c) ≤ 2 := by
  vbrace [h.chamber.vel hc, point_size c]

omit [Request] [Design] [Forecast] h in
private theorem nearDot [GenericTheory] {f x z v q : V4 K} {s : K}
    (e : plumb z ⬝ᵥ q = s)
    (d : size (f - plumb x) ≤ 0.00001)
    (dx : size (x - z) ≤ 1/10^18)
    (r : size f ≤ 1)
    (p : size q ≤ 1)
    (dv : size (v - q) ≤ 1/10^18) :
    |f ⬝ᵥ v - s| ≤ 0.0001 := by
  have j : size (f - plumb z) ≤ 0.000011 :=
    (size_sub_le_size_sub_add_size_sub _ (plumb x) _).trans (by
      vbrace expanding [plumb] [d, dx])
  rw [← e]
  vbrace [r, j, p, dv]

theorem slope_close [GenericTheory] (hs : safe k l s) (m) : |slope k i l m s - s| ≤ 0.0001 := by
  let c := withLast l s
  let x := k.fan.Z c
  have e : plumb (line c) ⬝ᵥ pointing c = s := by
    rw [cross, line, pointing]
    simp only [y_put, add_dotProduct, smul_dotProduct, J_dot_self, omega_dot, smul_eq_mul,
      mul_zero, mul_one, zero_add, c, last_withLast]
  change |i.F m x ⬝ᵥ k.fan.V c - s| ≤ _
  have u := h.wall.point m x hs.2
  exact nearDot e u.field_close (h.chamber.err hs.1) (u.field_size hs.2)
    (point_size c) (h.chamber.vel hs.1)

local notation "e3" => (![0, 0, 0, 1] : V4 K)

omit [Request] [Design] [Forecast] h in
theorem lastTip (l s) : Tip s 1 (withLast l) e3 :=
  .vec4 (.const _) (.const _) (.const _) (.id ..)

variable [ArcTheory]

theorem travel (hs : safe k l s) :
    Tip s 1 (fun u => k.fan.Z (withLast l u)) (k.fan.V (withLast l s)) :=
  (lastTip ..).through (h.chamber.hol hs.1)

theorem mark_tip (hs : safe k l s) (m) :
    ∃ d ∈ Icc (1 : K) 8, Tip s 1 (mark k i l m) (d * slope k i l m s) := by
  have g := h.wall.point m _ hs.2
  obtain ⟨d, a, j⟩ := g.normal
  exact ⟨d, a, ((h.travel hs).through g.hol_w).set (j _)⟩

variable [ElemTheory] [GenericTheory]

theorem accel {c} (hc : c ∈ cabin) : size (difZ k.fan.V c e3) ≤ 1/10^18 := by
  have d := (h.chamber.direction hc).dif e3 (by
    exact size_pi_le zero_le_one (fun i => by fin_cases i <;> rw [Sizes.scalar] <;> norm_num))
  have v := (Tip.id c e3).point.val
  change difZ pointing c e3 = _ at v
  have r : size (difZ pointing c e3) ≤ 0 := by rw [v]; vbrace
  vbrace [r, d]

omit [ArcTheory] [ElemTheory] [GenericTheory] in
theorem square {c} (hc : c ∈ cabin) :
    plumb (k.fan.V c) ⬝ᵥ k.fan.V c ∈ Icc 0.999 1.001 := by
  have e : plumb (pointing c) ⬝ᵥ pointing c = 1 := by
    rw [cross, pointing, y_put, omega_dot]
  have d : |plumb (k.fan.V c) ⬝ᵥ k.fan.V c - 1| ≤ 0.001 := by
    rw [← e]
    vbrace expanding [plumb] [point_size c, h.chamber.vel hc]
  brace [d]

theorem slope_tip (hs : safe k l s) (m) :
    ∃ d ∈ Icc (0.99 : K) 1.01, Tip s 1 (slope k i l m) d := by
  have g := h.wall.point m _ hs.2
  refine ⟨_, ?_, ((h.travel hs).through g.hol_F).dot
    ((lastTip ..).through (h.chamber.hol_v hs.1))⟩
  let c := withLast l s
  have e : |difZ (i.F m) (k.fan.Z c) (k.fan.V c) ⬝ᵥ k.fan.V c -
      plumb (k.fan.V c) ⬝ᵥ k.fan.V c| ≤ 0.001 := by
    rw [← sub_dotProduct]
    vbrace [h.speed hs.1, g.field_dif (k.fan.V c)]
  vbrace [e, h.square hs.1, g.field_size hs.2, h.accel hs.1]

variable [IntegrationTheory]

omit [IntegrationTheory] [ArcTheory] [ElemTheory] [GenericTheory] in
theorem lifts {S : Set K} (w : ∀ s ∈ S, safe k l s) (m) :
    LiftsOn (mark k i l m) S ∧ LiftsOn (slope k i l m) S := by
  have c : LiftsOn (withLast l) S :=
    (show Lifts (fun z : Launch K × K => withLast z.1 z.2) from
      ⟨_, model_last⟩).comp ((LiftsOn.const l).pair LiftsOn.id) (fun _ _ => trivial)
  have z := h.chamber.lifts.comp c (fun s hs => (w s hs).1)
  have v := h.chamber.liftsV.comp c (fun s hs => (w s hs).1)
  refine ⟨(h.wall.lifts_w m).comp z (fun s hs => (w s hs).2), ?_⟩
  have j : Lifts (fun x : V4 K × V4 K => x.1 ⬝ᵥ x.2) :=
    ⟨fun x => x.1 ⬝ᵥ x.2, fun _ _ _ r => read_dot r.fst r.snd⟩
  exact j.comp (((h.wall.lifts_F m).comp z (fun s hs => (w s hs).2)).pair v)
    (fun _ _ => trivial)

theorem step (st : s ≤ t) (w : ∀ u ∈ Icc s t, safe k l u) (m) :
    ∃ r ∈ Icc (0.99 : K) 1.01, slope k i l m t - slope k i l m s = r * (t-s) := by
  rcases st.eq_or_lt with rfl | lt
  · exact ⟨1, by brace, by simp⟩
  choose! r p j using fun u hu => h.slope_tip (w u hu) m
  obtain ⟨u, hu, e⟩ := mean_valueZ lt (h.lifts w m).2
    (fun u hu => (j u (Ioo_subset_Icc_self hu)).dif)
  exact ⟨_, p u (Ioo_subset_Icc_self hu), e⟩

theorem sec (st : s ≤ t) (len : t-s ≤ 1) (w : ∀ u ∈ Icc s t, safe k l u) (m) :
    Sec (mark k i l m s) (mark k i l m t) (slope k i l m s) (slope k i l m t) := by
  choose! r p j using fun u hu => h.mark_tip (w u hu) m
  refine sec_of_dif st len (h.lifts w m).1 (fun u hu => (j u (Ioo_subset_Icc_self hu)).dif)
    (fun u hu => by brace [p u (Ioo_subset_Icc_self hu)]) ?_
  intro u hu v hv le
  obtain ⟨_, r, e⟩ := h.step le (fun x hx => w x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩) m
  rw [← sub_nonneg, e]
  exact mul_nonneg (by brace [r]) (sub_nonneg.mpr le)

end

end Waist

/-! ## Pulse shape -/

/-- Expanded set of labels where pulse may call on both wall profiles. -/
def cove : Set (V4 K) :=
  {c | |c 1| ≤ 0.36 ∧ |c 2| ∈ Icc 0.22 0.28 ∧ |c 3| ≤ 0.006}

section
omit [Request] [Design] [Forecast]

theorem cove_berth {c} (hc : c ∈ cove) : c ∈ berth := by
  rw [berth, mem_ofPred]
  brace [hc.1, hc.2]

theorem alley_trench {x} (hx : x ∈ alley) : x ∈ trench := by
  rw [trench, mem_ofPred]
  brace [hx.1, hx.2]

theorem Chamber.cove_alley {F : Fan K} (h : Chamber F) {c} (hc : c ∈ cove) : F.Z c ∈ alley := by
  have p := berth_cabin (cove_berth hc)
  rw [alley, mem_ofPred]
  vbrace expanding [Kit.reach]
    [hc.1, hc.2, h.err p, show line c 1 = c 1 from rfl, h.reach p, sq_abs (c 2),
     K.sqrt_sq (show 0 ≤ a (F.Z c) from norm_nn _)]

end

namespace Waist
open Hinge Pulse

variable {k : Kit K} {i : Conduit K} {η : K}
variable (h : Waist k i η)
include h
variable {l : Launch K} {s : K}

theorem safe_mid (f : fringe (l 1) (l 2)) (hs : |s| ≤ 0.005) : safe k l s := by
  have g : withLast l s ∈ cove := by
    change |l 1| ≤ _ ∧ |l 2| ∈ _ ∧ |s| ≤ _
    brace [f.1, f.2, hs]
  exact ⟨berth_cabin (cove_berth g), alley_trench (h.chamber.cove_alley g)⟩

theorem formula (l s) :
    k.pulse (withLast l s) = leanTo (weight gloss (withLast l s))
      (merge gloss.rise η (mark k i l false s) (mark k i l true s)
        (slope k i l false s) (slope k i l true s)) (Pulse.plain gloss η s) := by
  rw [h.pulse]; rfl

theorem off {c} (g : weight gloss c = 0) :
    k.pulse c = Pulse.plain gloss η (c 3) := by
  simp [h.pulse, Pulse.make, g, leanTo]

theorem range (c) : k.pulse c ∈ Icc 0 1 := by
  rw [h.pulse, Pulse.make]
  exact leanTo_mem (weight_mem c) (merge_mem ..) (plain_mem ..)

variable [GenericTheory]

theorem lower (l) (hs : s ≤ -0.004) : k.pulse (withLast l s) = 0 := by
  have a := plain_zero h.η_pos (show s ≤ -η by brace [hs, h.tiny])
  by_cases g : weight gloss (withLast l s) = 0
  · exact (h.off g).trans a
  obtain ⟨f, u⟩ := weight_needed g
  have j : safe k l s := h.safe_mid f u.le
  have b (m) : slope k i l m s ≤ -η := by
    brace [h.slope_close j m, hs, h.tiny]
  rw [h.formula, a]
  rw [show gloss.rise = K.smoothTransition from rfl, merge_zero h.η_pos (b _) (b _), leanTo_self]

theorem upper (l) (hs : 0.004 ≤ s) : k.pulse (withLast l s) = 1 := by
  have a := plain_one h.η_pos (show η ≤ s by brace [hs, h.tiny])
  by_cases g : weight gloss (withLast l s) = 0
  · exact (h.off g).trans a
  obtain ⟨f, u⟩ := weight_needed g
  have j : safe k l s := h.safe_mid f u.le
  have b (m) : η ≤ slope k i l m s := by brace [h.slope_close j m, hs, h.tiny]
  rw [h.formula, a]
  rw [show gloss.rise = K.smoothTransition from rfl, merge_one h.η_pos (b _) (b _), leanTo_self]

variable [ArcTheory] [ElemTheory] [IntegrationTheory]

theorem mono (l) : Monotone fun s => k.pulse (withLast l s) := by
  intro s t st
  change k.pulse _ ≤ k.pulse _
  rcases le_total s (-0.004) with hs|hs
  · rw [h.lower l hs]; exact (h.range _).1
  rcases le_total 0.004 t with ht|ht
  · rw [h.upper l ht]; exact (h.range _).2
  have e {u} (a : |u| ≤ 0.004) : weight gloss (withLast l u) = mask gloss (l 1) (l 2) :=
    weight_inner a
  rw [h.formula, h.formula, e (by brace [st, hs, ht]), e (by brace [st, hs, ht])]
  have r := plain_mono h.η_pos st
  by_cases j : mask gloss (l 1) (l 2) = 0
  · simpa [j, leanTo]
  have q := h.sec st (by brace [st, hs, ht]) (fun u hu =>
    h.safe_mid (mask_needed j) (by brace [hs, ht, hu]))
  exact leanTo_mono (mask_mem ..) (merge_mono h.η_pos (q _) (q _)) r

theorem shape : PulseShape k.pulse := by
  refine ⟨h.range, fun {c} hc => ?_, fun {c} hc => ?_, h.mono⟩
  · rw [← withLast_fire c]
    exact h.lower _ (by brace [hc])
  · rw [← withLast_fire c]
    exact h.upper _ (by brace [hc])
end Waist

/-! ## Retreating to a waist point

We start at a point near a wall edge and leave in an allowed direction
(`heads`). Both the departure and end radii are small. The chord between
stays in the trench and the ending max depth is at least the initial max
depth, save for tiny erosion.

If the chord parameter isn't very small the pulse forces further travel
away from zero and both depth slopes are regular. Otherwise the impact
is in a tight range. Either the direction is allowed by the merged switch
(and we have precise erasure), or we are near an arm and leaving practically
outward. There we use the single-copy authority and the launch tying.
-/

def Conduit.black (i : Conduit K) (x) := max (i.w false x) (i.w true x)

section
omit [Request] [Design] [Forecast]

theorem Conduit.w_le (i : Conduit K) (x m) : i.w m x ≤ i.black x := by
  cases m; exact le_max_left ..; exact le_max_right ..

theorem Conduit.Good.wins {B : Bay K} {i} (h : Conduit.Good i B)
    {x m} (hx : x ∈ trench) (o : owns m x) : i.black x = i.w m x := by
  have w := (le_add_of_nonneg_right (show 0 ≤ B.p^20 by positivity)).trans
    ((h.point m x hx).win o)
  cases m
  · exact max_eq_left w
  · exact max_eq_right w

end

namespace Waist
open scoped KArith

open Pulse Hinge

variable {k : Kit K} {i : Conduit K} {η : K}
variable (h : Waist k i η)
include h
variable {l : Launch K} {s t : K}

local notation "X" => fun u => k.fan.Z (withLast l u)
local notation "rd" => fun u => l 2 ^ 2 + u ^ 2

theorem chord (hl : |l 1| ≤ 0.53) (r : rd s ≤ 0.67^2) :
    withLast l s ∈ cabin ∧ |X s 1 - l 1| ≤ 1e-16 ∧
      |a (X s)^2 - rd s| ≤ 1e-16 := by
  beta_reduce at r
  have e : withLast l s ∈ cabin := by
    change (|l 1| ≤ _ ∧ |l 2| ≤ _) ∧ |s| ≤ _
    brace [hl, r, K.sqrt_sq_eq_abs (l 2), K.sqrt_sq_eq_abs s]
  refine ⟨e, ?_, h.chamber.reach e⟩
  change |k.fan.Z _ 1 - line (withLast l s) 1| ≤ _
  vbrace [h.chamber.err e]

theorem alley (hl : |l 1| ≤ 0.53) (r : rd s ∈ Icc (0.22^2) (0.31^2)) :
    safe k l s ∧ 0.2 ≤ a (X s) := by
  obtain ⟨c, d, e⟩ := h.chord hl (s := s) (by brace [r])
  refine ⟨⟨c, ?_⟩, ?_⟩
  · rw [trench, mem_ofPred]
    brace [hl, r, d, e, K.sqrt_sq (show 0 ≤ a (X s) from norm_nn _)]
  · brace [r, e, K.sqrt_sq (show 0 ≤ a (X s) from norm_nn _)]

variable [GenericTheory]

theorem coarse (p : heads k l s t) :
    (-0.004 < s ∧ s ≤ t) ∨ (s < 0.004 ∧ t ≤ s) := by
  rcases p with ⟨a, b|b⟩|⟨a, b|b⟩
  · exact .inl ⟨lt_of_not_ge fun e => b.ne' (h.lower l e), a⟩
  · exact .inl ⟨by brace [b], a⟩
  · exact .inr ⟨lt_of_not_ge fun e => b.ne (h.upper l e), a⟩
  · exact .inr ⟨by brace [b], a⟩

omit [Request] [Design] [Forecast] [GenericTheory] h in
private theorem leg {s u t : K} (g : -0.004 < s) (e : s ≤ u) (f : u ≤ t) :
    s^2 ≤ u^2 + 0.0001 ∧ u^2 ≤ t^2 + 0.0001 :=
  ⟨go g e, go (g.trans_le e) f⟩
where
  go {x y : K} (g : -0.004 < x) (e : x ≤ y) : x^2 ≤ y^2 + 0.0001 := by
    rcases le_total x 0 with p|p
    · brace [g, p]
    · exact (pow_le_pow_left₀ p e _).trans (le_add_of_nonneg_right (by brace))

theorem runs (p : heads k l s t) (rs : 0.245^2 ≤ rd s) (rt : rd t ≤ 0.28^2)
    (u) (hu : u ∈ Set.uIcc s t) : rd u ∈ Icc (0.22^2) (0.31^2) := by
  have f : s^2 ≤ u^2 + 0.0001 ∧ u^2 ≤ t^2 + 0.0001 := by
    rcases h.coarse p with ⟨g, o⟩|⟨g, o⟩
    · rw [uIcc_of_le o] at hu
      exact leg g hu.1 hu.2
    · rw [uIcc_of_ge o] at hu
      simpa using leg (neg_lt_neg g) (neg_le_neg hu.2) (neg_le_neg hu.1)
  beta_reduce at *
  constructor
  · karith [rs, f.1]
  · karith [rt, f.2]

variable [ArcTheory] [ElemTheory] [IntegrationTheory]

/-- With small chord parameter we are in the key range of impacts.
Away from the middle there is an uncontested copy, tied to launch, with
normalized slope a positive multiple of chord parameter. -/
theorem arm (hl : |l 1| ≤ 0.53) (rs : rd s ∈ Icc (0.245^2) (0.255^2))
    (u : |s| ≤ 0.004) :
    |l 2| ∈ Icc 0.23 0.27 ∧
    (0.30 ≤ |l 1| → ∃ m, i.black (X s) = mark k i l m s ∧
      ∃ r ∈ Icc (0.99 : K) 1.01, slope k i l m s = r*s) := by
  have j : |l 2| ∈ Icc 0.23 0.27 := by
    beta_reduce at rs
    brace [u, rs, K.sqrt_sq_eq_abs (l 2)]
  refine ⟨j, fun z => ?_⟩
  obtain ⟨m, d⟩ : ∃ m : Bool, bitSign m * l 1 ≤ -0.30 := by
    rcases le_abs.mp z with g|g
    · exact ⟨true, by simp [bitSign]; exact g⟩
    · exact ⟨false, by simp [bitSign]; brace [g]⟩
  have w : ∀ v ∈ Set.uIcc 0 s, safe k l v := by
    intro v hv
    refine (h.alley hl ?_).1
    beta_reduce
    rcases mem_uIcc.mp hv with g|g <;> brace [u, g, j, sq_abs (l 2)]
  refine ⟨m, h.wall.wins (w s right_mem_uIcc).2 ?_, ?_⟩
  · unfold owns
    have a := (h.chord hl (s := s) (by brace [rs])).2.1
    cases m <;> simp [bitSign] at d ⊢ <;> brace [d, a]
  · have k0 : l ∈ field := ⟨by brace [hl], by brace [j]⟩
    have k1 : slope k i l m 0 = 0 := by
      rw [slope, Pulse.rate, h.foot_at k0]
      exact h.tangent k0 ⟨by brace [d], by brace [j]⟩
    rcases le_total 0 s with g|g
    · rw [uIcc_of_le g] at w
      simpa [k1] using h.step g w m
    · rw [uIcc_of_ge g] at w
      simpa [k1] using h.step g w m

/-- When simple switch can be needed (weight not one), we can
work with one current winner, and its slope can't have
the wrong sign by much. -/
theorem simple (hl : |l 1| ≤ 0.53) (rs : rd s ∈ Icc (0.245^2) (0.255^2))
    (g : weight gloss (withLast l s) ≠ 1 ∨ 0.47 ≤ |l 1|) :
    ∃ m, i.black (X s) = mark k i l m s ∧
      (-η ≤ s → -(2*η) ≤ slope k i l m s) ∧
      (s ≤ η → slope k i l m s ≤ 2*η) := by
  have p := h.η_pos.le
  rcases le_total |s| 0.004 with u|u
  · obtain ⟨j, f⟩ := h.arm hl rs u
    have z : 0.30 ≤ |l 1| := by
      rcases g with g|g
      · refine le_of_not_gt fun e => g ?_
        exact (weight_inner u).trans (mask_one e.le j)
      · brace [g]
    obtain ⟨m, w, r, hj, e⟩ := f z
    refine ⟨m, w, ?_⟩
    have r₀ : 0 ≤ r := by brace [hj]
    have b : r*η ≤ 2*η := mul_le_mul_of_nonneg_right (by brace [hj]) p
    rw [e]
    constructor <;> intro g
    · rw [← neg_le_neg_iff, ← mul_neg, neg_neg]
      exact (mul_le_mul_of_nonneg_left (neg_le.mp g) r₀).trans b
    · exact (mul_le_mul_of_nonneg_left g r₀).trans b
  · obtain ⟨m, w⟩ : ∃ m, i.black (X s) = mark k i l m s := by
      rcases le_total (mark k i l true s) (mark k i l false s) with a|a
      · exact ⟨_, max_eq_left a⟩
      · exact ⟨_, max_eq_right a⟩
    have e := h.slope_close (h.alley hl (s := s) (by brace [rs])).1 m
    refine ⟨m, w, ?_, ?_⟩ <;> intro g <;>
      rcases le_abs.mp u with u|u <;> karith [g, p, h.tiny, u, (abs_le.mp e).1, (abs_le.mp e).2]

theorem retreat (hl : |l 1| ≤ 0.53) (p : heads k l s t)
    (rs : rd s ∈ Icc (0.245^2) (0.255^2)) (rt : rd t ≤ 0.28^2) :
    0.2 ≤ a (X t) ∧ X t ∈ trench ∧ i.black (X s) ≤ i.black (X t) + 10*(2*η) := by
  have reach := h.runs p rs.1 rt
  obtain ⟨ht, b⟩ := h.alley hl (reach t right_mem_uIcc)
  refine ⟨b, ht.2, ?_⟩
  have w := fun u hu => (h.alley hl (reach u hu)).1
  have d : |t-s| ≤ 1 := by
    beta_reduce at rs rt
    brace [rs, rt, K.sqrt_sq_eq_abs s, K.sqrt_sq_eq_abs t]
  have mrg : i.black (X t) + 11*η ≤ i.black (X t) + 10*(2*η) := by
    karith [h.η_pos]
  have p0 := h.η_pos.le
  have q := h.simple hl rs

  rcases p with ⟨st, g⟩ | ⟨st, g⟩
  · rw [uIcc_of_le st] at w
    have f := h.sec st (le_trans (le_abs_self _) d) w
    have gate := fun a c => show i.black (X s) ≤ i.black (X t) + 10*(2*η) by
      obtain ⟨m, r, j, _⟩ := q a
      rw [r]
      exact ((f m).to_right (by brace [p0]) (j c)).trans
        (add_le_add (i.w_le _ m) le_rfl)
    rcases g with g|⟨g, r⟩
    · rw [h.formula] at g
      rcases leanTo_ne g.ne' with ⟨_, v⟩|⟨e, v⟩
      · exact (merge_from_right h.η_pos (f false) (f true) v).trans mrg
      · exact gate (.inl e) (le_of_not_gt (fun a => v (plain_zero h.η_pos a.le)))
    · exact gate (.inr r) ((neg_nonpos.mpr p0).trans g)
  · rw [uIcc_of_ge st] at w
    rw [abs_sub_comm] at d
    have f := h.sec st (le_trans (le_abs_self _) d) w
    have gate := fun a c => show i.black (X s) ≤ i.black (X t) + 10*(2*η) by
      obtain ⟨m, r, _, j⟩ := q a
      rw [r]
      exact ((f m).to_left (by brace [p0]) (j c)).trans
        (add_le_add (i.w_le _ m) le_rfl)
    rcases g with g|⟨g, r⟩
    · rw [h.formula] at g
      rcases leanTo_ne g.ne with ⟨_, v⟩|⟨e, v⟩
      · exact (merge_from_left h.η_pos (f false) (f true) v).trans mrg
      · exact gate (.inl e) (le_of_not_gt (fun a => v (plain_one h.η_pos a.le)))
    · exact gate (.inr r) (g.trans p0)

end Waist

/-! ## Comparing at a specified width -/

namespace Conduit

def clip (x : K) : K := min 30 (max (-70) x)

def bill (i : Conduit K) (e : K) (x) := clip (i.black x / e - 50)

section
omit [Request] [Design] [Forecast]

theorem clip_high {x y : K} (h : High 0 (x-y)) : High 0 (clip x - clip y) :=
  h.of_abs_le (by
    refine (abs_min_sub_min_le_max ..).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    simpa using abs_max_sub_max_le_max (-70) x (-70) y)

theorem clip_mono : Monotone clip :=
  fun _ _ g => min_le_min le_rfl (max_le_max le_rfl g)

theorem clip_active {x} (g : clip x ∈ Icc (-18) 18) : x ∈ Icc (-18) 18 :=
  ⟨(le_max_iff.mp (le_min_iff.mp g.1).2).resolve_left (by norm_num),
    (max_le_iff.mp ((min_le_iff.mp g.2).resolve_left (by norm_num))).2⟩

end

/-- Switch to wall depth of a first day, comparing at its width
(`e` in trench units). -/
structure Pairing (i j : Conduit K) (η e : K) (w : ℝ) : Prop where
  fee : 0 < w
  coin : ExactPrice w e
  pos : 0 < e
  erosion : High w η
  same {x} : x ∈ trench → ∀ m, High w (j.w m x - i.w m x)

namespace Pairing
omit [Request] [Design] [Forecast]
variable {i j : Conduit K} {η e : K} {w : ℝ} (h : Pairing i j η e w)
    {x y : V4 K}
include h

theorem depth (hx : x ∈ trench) : High w (j.black x - i.black x) := by
  unfold black
  rcases le_max_iff.mp (abs_max_sub_max_le_max (j.w false x) (j.w true x)
      (i.w false x) (i.w true x)) with p|p <;> exact (h.same hx _).of_abs_le p

theorem cost (hx : x ∈ trench) {d} (u : High w d) :
    High 0 (j.bill e x - clip ((i.black x + d) / e - 50)) := by
  apply clip_high
  rw [sub_sub_sub_cancel_right, ← sub_div, ← sub_sub]
  zprice [h.depth hx, u, h.coin]

theorem value (hx : x ∈ trench) : High 0 (j.bill e x - i.bill e x) := by
  simpa [bill] using h.cost hx High.zero

variable [GenericTheory]

theorem active {B} (g : i.Good B) (hx : x ∈ trench) (v : j.bill e x ∈ Icc (-18) 18) :
    a x ∈ Icc 0.246 0.254 := by
  have tiny : size e ≤ 1e-6 := small_by (by zprice [h.coin, h.fee]) (by zprice []) (by brace)
  have u : j.black x/e - 50 ∈ Icc (-18) 18 := clip_active v
  have d : size (j.black x-i.black x) ≤ 1e-6 :=
    small_by ((h.depth hx).mono h.fee.le) (by zprice []) (by brace)
  rw [Sizes.scalar] at d tiny
  have f : |j.black x| ≤ 0.001 :=
    div_mul_cancel₀ (j.black x) h.pos.ne' ▸ (by brace [tiny, u])
  obtain ⟨m, eq⟩ : ∃ m, i.black x = i.w m x := by
    rcases le_total (i.w false x) (i.w true x) with e|e
    · exact ⟨_, max_eq_right e⟩
    · exact ⟨_, max_eq_left e⟩
  brace [d, eq, f, (g.point m x hx).depth_close]

theorem pay (hx : x ∈ trench) (hy : y ∈ trench)
    (a : i.black x ≤ i.black y + 10*(2*η)) :
    Room.Zones.capped (j.bill e x - j.bill e y) 0 := by
  intro s p
  let d := clip ((i.black y + 10*(2*η)) / e - 50)
  have r : High 0 (j.bill e y - d) := h.cost hy (by zprice [h.erosion])
  have v : i.bill e x ≤ d :=
    clip_mono (sub_le_sub_right (div_le_div_of_nonneg_right a h.pos.le) _)
  refine le_trans (b := (j.bill e x - i.bill e x) - (j.bill e y - d)) ?_ ?_
  · rw [sub_sub_sub_comm]
    exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (sub_nonpos.mpr v))
  · refine (le_abs_self _).trans ?_
    rw [← Sizes.scalar]
    exact small_by ((h.value hx).sub r) (ExactPrice.real p.ne').low
      (by simpa using K.real_strictMono.monotone p.le)

end Pairing
end Conduit

theorem Waist.erosion [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
    {k : Kit K} {i j : Conduit K} {η e w} (h : Waist k i η) (g : i.Pairing j η e w) :
    Erosion k i (j.bill e) where
  trip := by
    intro l s t hl hs ht p
    dsimp only
    intro a b v
    obtain ⟨_, m, r⟩ := h.chord hl (s := s) hs
    have x : k.fan.Z (withLast l s) ∈ trench := by
      rw [trench, mem_ofPred]
      brace [hl, m, a]
    have z := g.active h.wall x v
    obtain ⟨_, _, r'⟩ := h.chord hl (s := t) ht
    beta_reduce at r r'
    obtain ⟨u, y, q⟩ := h.retreat hl p (by brace [r, z]) (by
      brace [r', b, show 0 ≤ Pole.a (k.fan.Z (withLast l t)) from norm_nn _])
    exact ⟨u, g.pay x y q⟩
  lane := by
    intro l hl m due z hz
    obtain ⟨⟨q, _⟩, a, d, _, eq⟩ := hz
    have x := trench_foot (by brace [hl]) due
    have y : z ∈ trench := by rw [trench, mem_ofPred]; brace [q, a]
    have w : owns m (foot gloss l) := le_trans due.1 (by brace)
    have b : i.bill e z = i.bill e (foot gloss l) := by
      rw [Conduit.bill, Conduit.bill, h.wall.wins x w, h.wall.wins y (d.trans w), eq]
    exact (g.value y).sub_trans (by rw [b, ← neg_sub]; exact (g.value x).neg)

end

/-!
# Polar kits: analysis in an era

Here we particularly have to analyze widths and comparisons. The pulse
uses extra wall data around a cove; for widths we can pay from a dark
region since for these short chords the whole ray stays there. The pulse
is independent of this data in the arms, which helps with recovery.

Single and paired batches. Carry this through the kit warranties including
spray and locator. Subsequent staging absorbs most day-to-day comparisons
into batch hypotheses thanks to the secular wiggle margins there.
-/

open Ultra ZoomCalc Stage Silo ZoomCalc.Cart Set ZoomCalc.BigZ DSL
open scoped Matrix
open Geod

variable [Zoom]

/-! ## Reading pulses

We needn't read the sampled wall data when the mask reads zero.
-/

namespace Pulse

open Hinge

private theorem soft {x : Hy ℝ} : Moderate (Real.smoothTransition x) := by
  refine moderate_iff.mpr ⟨0, .of_forall ?_⟩
  intro
  simpa [abs_of_nonneg (Real.smoothTransition.nonneg x)]
    using Real.smoothTransition.le_one x

private theorem or_soft {b x y : Hy ℝ} (hb : Moderate b) (hx : Moderate x) (hy : Moderate y) :
    Moderate (leanTo b x y) :=
  (hb.mul hx).add (((Moderate.const 1).sub hb).mul hy)

theorem moderate {η x y f g : Hy ℝ} :
    Moderate (merge Pole.plain.rise η x y f g) :=
  or_soft soft (or_soft soft soft soft) (or_soft soft soft soft)

theorem reads_merge {η x y f g} {e a b s t : Hy ℝ}
    (p : η ≠ 0) (h : Reads η e) (hx : Reads x a) (hy : Reads y b) (hf : Reads f s) (hg : Reads g t) :
    Reads (merge gloss.rise η x y f g) (merge Pole.plain.rise e a b s t) := by
  dsimp only [merge, vote, leanTo, gloss, Pole.plain]
  zread [h, hx, hy, hf, hg] <;> exact p

variable {c d : V4 K}

theorem support' (h : weight gloss c ≠ 0) (hd : size (d-c) ≤ 0.0001) : d ∈ cove := by
  obtain ⟨⟨a, b⟩, s⟩ := weight_needed h
  rw [cove, mem_ofPred]
  rcases le_abs.mp b.1 with s'|s' <;> vbrace [hd, a, b, s, s']

theorem support (h : weight gloss c ≠ 0) : c ∈ cove := by
  obtain ⟨⟨a, b⟩, s⟩ := weight_needed h
  rw [cove, mem_ofPred]
  brace [a, b, s]

theorem off_disc [GenericTheory] (hc : c ∉ cove) (hd : d ∈ disc 0 c) :
    weight gloss d = 0 := by
  apply not_ne_iff.mp
  intro hd'
  refine hc (support' hd' ?_)
  exact small_by (by rw [← neg_sub]; exact High.neg hd) (by zprice []) (by brace)

theorem models {η : K} {e : Hy ℝ} {Z V} {z v : Hy (V4 ℝ → V4 ℝ)}
    {i : Conduit K} {r : Hy (Conduit ℝ)}
    (p : η ≠ 0) (h : Reads η e) (link : i.Link r)
    (hz : ModelsOn Z z cabin) (hv : ModelsOn V v cabin) (safe : MapsTo Z cove trench) :
    ZoomCalc.Models (make Z V i gloss η) (make z v r Pole.plain e) := by
  intro c _ c' l
  unfold make leanTo
  have q : Reads (weight gloss c) (weight Pole.plain c') := by
    dsimp only [weight, mask, gloss, Pole.plain]
    zread [l] <;> apply read_sci
  refine Reads.add ?_ ((Reads.one.sub q).mul ?_)
  · by_cases g : weight gloss c = 0
    · obtain ⟨a, b⟩ := show ∃ a : K, Reads a (detail z v r Pole.plain e c') from
        moderate.exists_value
      simpa [g] using q.mul b
    · have m := safe (support g)
      have a := berth_cabin (cove_berth (support g))
      have o := hz a l
      exact q.mul (reads_merge p h (link.w _ m o) (link.w _ m o)
        (read_dot (link.F _ m o) (hv a l)) (read_dot (link.F _ m o) (hv a l)))
  · dsimp only [plain, gloss, Pole.plain]; zread [h, l]; exact p; apply read_sci

end Pulse

/-! ## Switch widths -/

section
open Hinge
variable {X : Type} [Arcs X] {S : Span X} {u : ℝ} {η : K} {f g : X → K}

theorem Quiet.dot4 {a b : X → V4 K} (h : Quiet S u a) (k : Quiet S u b) :
    Quiet S u (fun x => a x ⬝ᵥ b x) := by
  have p := fun i => (h.atIdx i).mul (k.atIdx i)
  simpa [dotProduct, Fin.sum_univ_succ] using (p 0).add ((p 1).add ((p 2).add (p 3)))

namespace Pulse

theorem tilt {s} {b : X → K} (hb : Hol b s) (hf : Hol f s) (hg : Hol g s) :
    Hol (fun x => leanTo (b x) (f x) (g x)) s :=
  (hb.mul hf).add (((Hol.const 1).sub hb).mul hg)

theorem divide (p : Low u η) (h : Swirl S u f) :
    Swirl S 0 (fun x => f x / η) := by
  refine ⟨?_, fun hz => ?_⟩
  · simp only [div_eq_mul_inv]; exact h.hol.mul (Hol.const _)
  · rw [← sub_div]; zprice [h.moves hz, p]

variable [ElemTheory]

theorem flick (p : Low u η) (h : Swirl S u f) (b) :
    Hol (fun x => gloss.rise (f x / η + b)) S.s :=
  ((divide p h).add (.const b)).thenHol (hol_smoothTransition _)

theorem flick' (p : Low u η) (h : Swirl S u f) :
    Hol (fun x => gloss.rise (f x / η)) S.s := by simpa using flick p h 0

theorem vote_hol (p : Low u η) (h : Swirl S u f) (k : Swirl S u g) :
    Hol (fun x => vote gloss.rise η (f x) (g x)) S.s :=
  tilt (flick p k 1) (flick p h 1) (flick' p h)

theorem merge_hol {a b} (p : Low u η) (ha : Swirl S u a) (hb : Swirl S u b)
    (h : Swirl S u f) (k : Swirl S u g) :
    Hol (fun x => merge gloss.rise η (a x) (b x) (f x) (g x)) S.s :=
  tilt (flick' p (ha.sub hb)) (vote_hol p h k) (vote_hol p k h)

theorem cut_hol (h : Quiet S u f) {k : K} (p : Price 0 k) (d) :
    Hol (fun x => gloss.rise (k * (d^2 - f x^2))) S.s := by
  simp only [mul_sub]
  have i := (Quiet.const h.nonneg p).mul h.sq
  exact ((Swirl.const _).sub (i.toSwirl.mono h.nonneg)).thenHol (hol_smoothTransition _)

theorem weight_hol {c : X → V4 K} (h : Swirl S u c) (hc : c S.x ∈ cove) (p : 0 ≤ u) :
    Hol (fun x => weight gloss (c x)) S.s := by
  have a := (h.atIdx 1).quiet p (price_of_ten (by brace [hc.1]))
  have b := (h.atIdx 2).quiet p (price_of_ten (by brace [hc.2]))
  have d := (h.atIdx 3).quiet p (price_of_ten (by brace [hc.2]))
  exact ((cut_hol a (by zprice []) _).mul
    (cut_hol (b.sq.sub (.const p (by zprice []))) (by zprice []) _)).mul (cut_hol d (by zprice []) _)

end Pulse
end

/-! ## Motion through the cove -/

theorem price_vec [GenericTheory] {x : V4 K} (h : size x ≤ 2) : Price 0 x :=
  price_by (x := (1:K)) Price.one (show Price 0 (2 : K) by zprice [])
    (by simpa [Sizes.scalar])

theorem disc_solid (u) (x : V4 K) : Solid (disc u x) := by
  intro a ha b hb t ht
  rw [mem_disc] at *
  have e : High u (a-b) := by rw [← sub_sub_sub_cancel_right a b x]; exact ha.sub hb
  rw [add_comm, add_sub_assoc]
  zprice [hb, e, price_of_ten (show |t| ≤ 10 by brace [ht])]

theorem Conduit.Good.shake [GenericTheory] [ArcTheory] [IntegrationTheory]
    {i : Conduit K} {B} (h : i.Good B) {x z} (hx : x ∈ alley) {u} (p : 0 ≤ u)
    (d : High u (z-x)) (m) :
    High u (i.w m z - i.w m x) ∧ High u (i.F m z - i.F m x) := by
  have b := Batch.alley_disc hx
  have g := fun u a => h.point m u (b a)
  have r : x ∈ disc 0 x := by simp
  have s : z ∈ disc 0 x := d.mono p
  constructor
  · exact high_by d (by zprice []) ((disc_solid _ _).lip ((h.lifts_w m).mono b)
      (fun _ a => (g _ a).hol_w) (fun _ a => (g _ a).depth_lip (b a)) _ s _ r)
  · exact high_by d (by zprice []) ((disc_solid _ _).lip ((h.lifts_F m).mono b)
      (fun _ a => (g _ a).hol_F) (fun _ a => (g _ a).field_lip) _ s _ r)

/-! ## Auxiliary reads -/

theorem basis_read (i : Fin 4) :
    Reads (Pi.single i 1 : V4 K) (Pi.single i 1) := by
  rw [reads_pi_iff]
  intro j
  by_cases e : j=i
  · subst j; simp only [Pi.single_eq_same]; exact Reads.one
  · simp only [Pi.single_eq_of_ne e]; exact Reads.zero

theorem ray_read {X : V4 K} {x : Hy (V4 ℝ)} (p : gloss.radius X ≠ 0) (r : Reads X x) :
    Reads (Room.Zones.ray X) (Kit.rayRaw x) := by
  unfold Room.Zones.ray Kit.rayRaw
  refine Reads.smul ?_ (reads_pi_iff.mpr fun i => ?_)
  · change Reads (Hall.radius X)⁻¹ _
    rw [radius_hall]
    refine Reads.inv ?_ p
    dsimp only [Tools.radius, plain, gloss]
    zread [r]
  · fin_cases i
    · exact Reads.zero
    · exact r.apply 1
    · exact r.apply 2
    · exact r.apply 3

namespace Batch

variable [Request] [Design] [Forecast] [Grain] [Intake] [Lode] [Block] [Yard]

variable {y : Brochure} {b : Bool} {β n : ℝ} {m E : K}
    (h : Batch y b β n m E)
include h

local notation "k" => kit y b
local notation "η" => thread y.slip.toAlmanac

variable {v : K} {c : V4 K}

/-! ## Pulse through the cove -/

section
variable [ShootAPI] [ArcTheory] [GenericTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem waist (v) : Waist (k v) (supply y b v) η :=
  ⟨h.chamber v, h.bay v ▸ h.supplied.good v, h.pulse v,
    h.thread_pos, h.tiny, h.foot_at v _, (h.good v).tangent⟩

theorem safe (v) : MapsTo (k v).fan.Z cove trench :=
  fun _ p => alley_trench ((h.chamber v).cove_alley p)

theorem link {l : Hy (Ledger ℝ)} (e : (y.ledger v).Link l) :
    (k v).Link (Yard.kitRaw y.print l b) := by
  have r := h.manifest e
  refine ⟨r.year, r.bay, r.g, r.charge, ?_⟩
  rw [h.pulse]
  have p := Pulse.models h.thread_pos.ne' (h.yearLink.width.wide.pow 2) (h.supplied.link e)
    ((h.live v).pos r (h.step l)) ((h.live v).velocityReads r (h.step l)) (h.safe v)
  rw [h.kitRaw] at p ⊢
  exact p

theorem unpack [IntegrationTheory] (v) : Unpacked y b v β (β+n) (k v) :=
  ⟨h.year v, h.bay v, h.g v, (h.waist v).shape, (h.live v).temper, h.fire v, h.chamber v,
    by rw [h.bay]; exact (h.lip v).mono (fun _ => berth_cabin), h.link⟩

variable [MatchAPI]

/-! ## The pulse in repeats and recovery -/

theorem echoes {w t} (e : inTime (y.nom v) (y.nom w) (bitSign b*t)) :
    Repeat (k v) (k w) t := by
  refine ⟨fun hc => (h.echo e (berth_cabin hc)).1,
    fun hc => h.echo_Z e (berth_cabin hc), fun {c} hc => ?_⟩
  change (k w).pulse (c + tvec t) = _
  have p : (c+tvec t) 3 = c 3 := by rw [shift4]; rfl
  have q : Pulse.weight gloss (c+tvec t) = Pulse.weight gloss c := by rw [shift4]; rfl
  rw [h.pulse, h.pulse, Pulse.make, Pulse.make, p, q]
  by_cases g : Pulse.weight gloss c = 0
  · simp [g, Hinge.leanTo]
  let x := (k v).fan.Z c
  have a := fun i => h.supplied.echo e i x (h.safe _ (Pulse.support g))
  have u (i) : (supply y b w).w i (x+tvec t) = (supply y b v).w i x :=
    congrArg Prod.fst (a i)
  have d (i) : (supply y b w).F i (x+tvec t) = (supply y b v).F i x :=
    congrArg (fun x => x.2.1) (a i)
  unfold x at u d
  simp only [Pulse.detail, Pulse.depth, Pulse.rate, h.echo_Z e (berth_cabin hc), u, d, h.echo_V e hc]

theorem board [IntegrationTheory] : OnBoard y b β (β+n) :=
  ⟨h.unpack, h.dry, h.track.mono (fun _ e => berth_cabin e),
   h.literate.lifts (fun [_] l => (Yard.kitRaw y.print l b).pulse) (fun _ _ e => (h.link e).pulse),
   fun _ _ _ e => h.sway_track _ _ (berth_cabin e), h.echoes⟩

theorem arm {z : Brochure} {n' w} (h' : Batch z b β n' m E)
    (ticket : y.toTicket = z.toTicket) (recov : Local y z v w) : Arm y z b v w := by
  intro c hc r nom wall
  have p : z.hall = y.hall := by rw [ticket]
  have g := berth_cabin hc
  have j := h.follow (v := v) (v' := w) (t := 0) h' p g
  have q : tvec 0 = (0 : V4 K) := ext4 rfl rfl rfl rfl
  have u : tvec3 0 = 0 := ext3 rfl rfl rfl
  simp only [mul_zero, q, u, add_zero] at j
  have a (i) (d : fireLabel c ∈ due i) :=
    (recov b i _ (foot_alley g.1 d) (by rw [a_foot]; exact d.2) (by
      change bitSign i * c 1 ∈ _
      have e : bitSign i * c 1 ≤ -0.21 := d.1
      have u : |bitSign i * c 1| ∈ Icc 0.47 0.53 := by cases i <;> simpa [bitSign]
      rw [abs_of_nonpos (by brace [e])] at u
      brace [u]) (wall i d)).symm
  obtain ⟨x, y'⟩ := j (fun _ e => (nom _ e).symm) a
  refine ⟨x.symm, y'.symm, ?_⟩
  have wt : Pulse.weight gloss c = 0 := not_ne_iff.mp (fun e =>
    (by brace [r] : 0.36 < |c 1|).not_ge (Pulse.support e).1)
  rw [(h.waist _).off wt, (h'.waist _).off wt, ticket]

end

/-! ## Widths -/

section
variable [GenericTheory] [ArcTheory] [IntegrationTheory]
variable {u : ℝ} (p : 0 ≤ u) (bat : bathed y b v u)

theorem wallMotion {x z w} (hx : x ∈ alley) (p : 0 ≤ u) (d : (w, z) ∈ disc u (v, x)) (i) :
    High u ((supply y b w).w i z - (supply y b v).w i x) ∧
      High u ((supply y b w).F i z - (supply y b v).F i x) := by
  obtain ⟨a, g⟩ := (h.supplied.good w).shake hx p (mem_disc.mp d).snd i
  have r : High u (fields y b i (w, x) - fields y b i (v, x)) := by
    have e : High u (w-v) := (mem_disc.mp d).fst
    refine high_by e (show Price 0 |y.hall.d ^ s 620| by zprice [h.penny]) ?_
    rw [Sizes.scalar]
    exact (h.supplied.lips i (alley_trench hx)).trans (mul_le_mul (le_abs_self _) (min_le_right ..)
      (le_min (by brace) (abs_nonneg _)) (abs_nonneg _))
  exact ⟨a.sub_trans r.fst, g.sub_trans r.snd.fst⟩

include p bat

theorem wallQuiet {x} (hx : x ∈ alley) (i) :
    Swirl (around u (v, x)) u (fun z => (supply y b z.1).w i z.2) ∧
      Quiet (around u (v, x)) u (fun z => (supply y b z.1).F i z.2) := by
  have g := h.supplied.small p bat i x hx
  refine ⟨⟨g.fst, fun e => (h.wallMotion hx p e i).1⟩,
    ⟨g.snd.fst, fun e => (h.wallMotion hx p e i).2⟩, p, price_vec ?_⟩
  have r := alley_trench hx
  exact (((h.supplied.good v).point i x r).field_size r).trans (by brace)

variable [ShootAPI] [ElemTheory] [TransferTheory] [FilterTheory]

theorem wet (hc : c ∈ cove) : Wet y b v u c := by
  refine ⟨cove_berth hc, p, bat, fun {t} ht => ?_⟩
  have g : along c t ∈ cove := by
    refine ⟨hc.1, hc.2.1, ?_⟩
    change |c 3 * t| ≤ 0.006
    brace [hc.2.2, ht]
  have a := (h.chamber v).cove_alley g
  rw [h.spray.jump v (berth_cabin (cove_berth g))]
  exact bat _ (alley_trench a) (by brace [a.2])

variable [ShaftAPI] [Drizzle.Theory]

theorem floats (hc : c ∈ cove) :
    Swirl (around u (v, c)) u (fun x => (k x.1).fan.Z x.2) ∧
      Quiet (around u (v, c)) u (fun x => (k x.1).fan.V x.2) := by
  have w := h.wet p bat hc
  have g := h.spray.shower w
  have a := berth_cabin w.mem
  have d := fun x hx => h.spray.motion a (Spray.cloud_cabin w x hx)
    (mem_disc.mp hx).fst (mem_disc.mp hx).snd
  exact ⟨⟨g.pos, fun hx => (d _ hx).fst⟩,
    ⟨g.speed, fun hx => (d _ hx).snd.fst⟩, p, price_vec ((h.waist _).speed a)⟩

theorem detailed (hc : c ∈ cove) (paid : Low u η) :
    Hol (fun x => Pulse.detail (k x.1).fan.Z (k x.1).fan.V (supply y b x.1) gloss η x.2)
      (disc u (v, c)) := by
  obtain ⟨hz, hv⟩ := h.floats p bat hc
  have r := (Swirl.id ..).fst.pair hz
  have g := h.wallQuiet p bat ((h.chamber v).cove_alley hc)
  have w := fun i => r.thenSwirl (g i).1
  have d := fun i => ((r.thenQuiet (g i).2).dot4 hv).toSwirl
  exact Pulse.merge_hol paid (w _) (w _) (d _) (d _)

theorem drip (paid : Low u η) (c) :
    Hol (fun x => (k x.1).pulse x.2) (disc u (v, c)) := by
  have r := (Swirl.id u (v, c)).snd
  have g := Pulse.flick paid (r.atIdx 3) 0.5
  by_cases hc : c ∈ cove
  · simp only [h.pulse]
    exact Pulse.tilt (Pulse.weight_hol r hc p) (h.detailed p bat hc paid) g
  · refine g.congr fun x hx => ?_
    exact ((h.waist x.1).off (Pulse.off_disc hc ((mem_disc.mp hx).snd.mono p))).symm

omit p bat in
theorem water : Water y b :=
  ⟨fun x => h.spray.shower x, fun p g paid => h.drip p g (h.weight.low.mono paid)⟩

end

variable [ShootAPI] [ArcTheory] [GenericTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [IntegrationTheory]

/-! ## Reporting -/

section
variable {l : Hy (Ledger ℝ)} {X : V4 K}

local notation "R" => Yard.kitRaw y.print l b

theorem model_loc (e : (y.ledger v).Link l) (s : Site y.hall b X) :
    ModelsOn (k v).loc (R).locRaw (disc (β+n) X) := by
  have m := h.manifest e
  have g := s.cone h.city
  intro Y d x r
  have d0 := High.mono d h.base_nonneg
  have i := s.nearby h.city (small_by d0 (by zprice []) (by brace))
  have j : High (0+β) (Y-X) := High.mono d (by simpa using h.nonneg)
  have c := h.city.cap_high i g d0 (h.city.R_high i g j)
  have t := deck_disc s.on_deck c
  rw [← h.bay v] at t i
  exact (h.chamber v).model_decode ((h.live v).pos m (h.step l)) t
    (m.bay.cap (h.live v).temper.toPositive (Bay.cone_pos i).ne' r)

variable [MatchAPI] [ShaftAPI] [Drizzle.Theory]

section
variable (e : (y.ledger v).Link l) (s : Site y.hall b X) {x : Hy (V4 ℝ)} (r : Reads X x)
include e s r

theorem read_one {w : V4 K} {z : Hy (V4 ℝ)} (d : Reads w z) :
    Reads (difZ (k v).loc X w 1) (Render.difZ (R).step (R).locRaw x z 1) := by
  obtain ⟨_, _, a, p, g, u⟩ := h.step l
  have o : Hol (k v).loc (disc (β+n) X) :=
    fixed_v (fun w => (k w).loc) (h.board.physical h.water h.soaked v s)
  exact ((h.model_loc e s).render_difZ o a p g (h.cost.trans u) r d).apply 1

theorem probe : Reads ((k v).probe X) ((R).probeRaw x) :=
  h.read_one e s r (ray_read (by brace [Bay.cone_radius (s.cone h.city)]) r)

theorem normal : Reads ((k v).normal X) ((R).normalRaw x) :=
  reads_pi_iff.mpr fun i =>
    (h.read_one e s r (basis_read i)).div (h.probe e s r) ((h.unpack v).probe_pos s).ne'

end

theorem reports (e : (y.ledger v).Link l) : (k v).Reports R {X | Site y.hall b X} :=
  ⟨(h.live v).jumpReads (h.manifest e) (h.step l),
   fun _ s => h.model_loc e s (by simp),
   fun _ s _ => h.probe e s, fun _ s _ => h.normal e s⟩

theorem bulletin : Bulletin y b (β+n) := by
  refine ⟨h.foot_at, h.reports, ?_, fun v _ s => h.board.physical h.water h.soaked v s⟩
  refine h.literate.liftsOn (fun [_] l X =>
    let r := Yard.kitRaw y.print l b
    (r.locRaw X, r.probeRaw X, r.normalRaw X)) ?_
  intro v l e X s x r
  have p := h.reports e
  exact (p.loc s r).pair ((p.probe s r).pair (p.normal s r))

end

/-! ## Day comparison -/

/-- Erosion in a pairing. Score on day `y`, traveling on day `z`. -/
theorem erosion {z : Brochure} {n'} (g : Batch z b β n' m E)
    (pos : 0 < y.slip.width.wide) (width : y.slip.fee.wide ≤ z.slip.fee.wide)
    (depth : ∀ x ∈ trench, ∀ i, High y.slip.fee.wide
      ((supply y b v).w i x - (supply z b v).w i x)) :
    Erosion (kit z b v) (supply z b v) (wallScore y v b) := by
  have f : wallScore y v b = (supply y b v).bill (y.slip.width.wide / Zinc.p) := by
    funext x; unfold wallScore Conduit.bill; dsimp only
    rw [div_div_eq_mul_div, mul_comm _ Zinc.p]; rfl
  have c : ExactPrice 0 Zinc.p := h.city.grain
  rw [f]
  exact (g.waist _).erosion ⟨h.positive, by zprice [c, h.wide],
    div_pos pos h.city.p_pos, g.thin.mono width, fun e => depth _ e⟩

end Batch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
