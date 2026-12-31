module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeSaint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.RangeRally
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeRamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetBank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEmber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastUnary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Spark.Clearance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Glass at the equator

Even where a weave is being probed along very special arcs we
have to certify analytic width of the angular cutoffs and optical
reciprocals; we can't afford to pay the full isotropic price. Near
the equator the arcs can be particularly demanding (grazing
construction). Here we do the arc tests on the speeds themselves:
`SunGlass`. See `Range.Sunray`, `Silo.Glass.Core` and `Range.Saint`.

Key lift: each gate that matters lifts to a representative wing
and label. There the facet/contact tests force bridge, and we can
lease the representative over the arc; for tiles we can even
have a representative *per wing*. We can track not just the speed
(using the Jacobian probes on leases), but also the gate itself.

Cf. ADS breact (incidence).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.SunGlass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open ZoomCalc DSL Stave Silo Wax Zinc Room Room.Zones Pen.Glass
open scoped Matrix

section
variable [Zoom]

theorem price_signal {x : K} (h : x ∈ Set.Icc 0 1) : Price 0 x :=
  Price.one.of_abs_le (by rw [abs_of_nonneg h.1, abs_one]; exact h.2)

theorem bright {x : K} (h : 1/16 < x) : Bright x :=
  ⟨1/16, by norm_num, by rw [map_div₀, map_one, map_ofNat]; exact h.le⟩

end

/-! ## Speeds through representatives -/

section
variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron]
variable [Zoom]

/-- A take, and a prism test. `q` is the toll used to get some
cheap geometry (we actually run a zero-cap pose test). -/
structure Trial (c : Coupon) (a : Take) (q : Toll) (v : K → K) (x p : K → K4) : Prop where
  tiled : a.role.tiled
  solo : a.Solo q
  dressed : (a.costume q).Dressed a.band
  paid : (a.costume q).Paid
  arc : Arc x
  nom : Arc (fun t => a.b.nom (v t) (x t))
  lease (e) : ∃ ok, Spark.Lease false (a.gear q) a.short
    (fun t => a.half e (v t)) x ok

  charge : ∀ t ∈ delta, Seal.roost.charge c (v t, x t)
  sight {t e l} : t ∈ delta → (a.half e (v t)).Glit l → (a.half e (v t)).win.pos l = x t →
    Sight c a

  probe : Arc p
  test : ∀ t ∈ delta, ExactPrice 0 (p t) ∧ Coupon.ask (x t) (p t)

namespace Trial
variable {c : Coupon} {a : Take} {q : Toll} {v : K → K} {x p : K → K4}
variable (h : Trial c a q v x p) {e : Bool} {t : K} {l : Coord K}

local notation "F" => (fun t e => a.half e (v t))
local notation "G" => (fun t => a.b.nom (v t))
local notation "S" => (fun t => a.stave (v t))
local notation "gate" => (fun i t => Gate (S t) i (x t))
local notation "read" => (fun i t => speed a.tau (G t) (S t) i (x t) (p t))

include h

theorem groom (t e) : (F t e).Groom (a.gear q) :=
  (h.solo.fit.broad e).groom _

theorem cast (t) : Half.Cast (a.costume q).h (a.gear q) (F t) :=
  h.dressed.calm _

theorem legal (t) : (S t).Legal (a.gear q) (G t) := by
  have k := h.dressed.entry.stave.legal (Passport.calm (v t))
  have calm (w) : (a.costume q).sky.nom (Passport.calm w) = a.b.nom w :=
    Passport.base_calm ..
  simp only [calm, Costume.stave, Costume.sky_half_calm] at k
  exact k

theorem price_gate (i t) : Price 0 (gate i t) := by
  cases i with
  | none => exact price_signal ((h.legal t).sail.flag _)
  | some e => exact price_signal (((h.legal t).wing e).chart.pad _)

/-! ### Tracking a representative -/

structure Path (_h : Trial c a q v x p) (e : Bool) (b : Spark.Label) : Prop where
  sight : Sight c a
  pos : ∀ t ∈ delta, (F t e).win.pos (b t) = x t
  hazy : Hazy (a.gear q) (fun t => F t e) a.short b

theorem path (ht : t ∈ delta) (hl : (F t e).Glit l) (hx : (F t e).win.pos l = x t) :
    ∃ b, b t = l ∧ h.Path e b := by
  have s := h.sight ht hl hx
  have hz : Bright ((F t e).haze a.short l) := by
    rcases hl with z|z
    · rw [(h.groom t e).haze_light _ (Spark.bright_pos z)]
      exact Spark.bright_one
    · rwa [← s.flag]
  obtain ⟨_, k⟩ := h.lease e
  obtain ⟨b, r, j, _⟩ := k h.arc (fun _ _ => by rw [sub_self]; exact .zero)
    (by simp) t ht l hz hx
  exact ⟨b, r, s, j.pos, j.hazy⟩

namespace Path
variable {h} {b : Spark.Label} (r : h.Path e b)
include r

theorem arc_flag : Arc (fun t => (F t e).flag (b t)) :=
  r.hazy.haze.congr fun t _ => by rw [r.sight.flag]

theorem flag (ht : t ∈ delta) : Bright ((F t e).flag (b t)) :=
  by rw [r.sight.flag]; exact r.hazy.fires _ ht

theorem ink (ht : t ∈ delta) : Bright ((F t e).ink (b t)) := by
  rw [(h.groom t e).check (.inl (.inr (Spark.bright_pos (r.flag ht))))]
  exact Spark.bright_one

variable [Geod.LensTheory]

/-- The two relevant frequencies, in position variables.
Pairings after taking care of orientation and scaling. -/
theorem looks (ht : t ∈ delta) :
    ExactPrice 0 (p t ⬝ᵥ difZ (F t e).win.pos (b t) (0,1)) ∧
    ExactPrice 0 (p t ⬝ᵥ ((G t (x t))⁻¹ *ᵥ (F t e).shot.gradient (b t))) := by
  have g : (F t e).guide.g = G t := h.solo.fit.metric ..
  rw [(h.cast t).dif (r.ink ht), (h.groom t e).head (r.ink ht),
    (h.groom t e).gradient (r.ink ht), ← g]
  exact r.sight.looks (r.pos _ ht) (r.flag ht) (h.charge t ht) _
    (h.test t ht).1.price (h.test t ht).2

end Path

/-! ### Tile speed -/

def push (f : Half K) : K4 → K :=
  Hammock.hammock.toMechanism.push f.win f.flag

theorem gate_formula (t) :
    gate none t =
      1 - (1 - push (F t false) (x t)) * (1 - push (F t true) (x t)) := by
  change (a.stave (v t)).sail.flag (x t) = _
  unfold Take.stave
  rw [h.tiled]
  rfl

theorem two (ht : t ∈ delta) (k : 1/8 < gate none t) :
    ∀ e, ∃ b, h.Path e b := by
  obtain ⟨i,l,pos,-,bd⟩ := (h.cast t).lift
    (show 0 < gate none t from lt_trans (by norm_num) k)
  have l0 : Bright ((F t i).flag l) := bright (by
    have k' : (1:K)/8 < 2*(F t i).flag l := k.trans_le bd
    linarith only [k'])
  have s := h.sight ht (.inr l0) pos
  intro e
  obtain ⟨z,y,z0⟩ := s.rises pos l0 (h.charge t ht) e
  obtain ⟨b,-,r⟩ := h.path ht (.inr z0) y
  exact ⟨b,r⟩

theorem sail_eq {b} (r : h.Path false b) (ht : t ∈ delta) :
    read none t = p t ⬝ᵥ ((G t (x t))⁻¹ *ᵥ (F t false).shot.gradient (b t)) := by
  have eq : (S t).sail.freq ((F t false).win.pos (b t)) =
      (1 / (F t false).tau) • (F t false).shot.gradient (b t) :=
    (h.cast t).freq (Spark.bright_pos (r.flag ht))
  rw [r.pos t ht] at eq
  change p t ⬝ᵥ ((G t (x t))⁻¹ *ᵥ (a.tau • (S t).sail.freq (x t))) = _
  have tau : (F t false).tau ≠ 0 := (h.groom t false).fit.tau_pos.ne'
  rw [eq, ← h.solo.tau false (v t), one_div, smul_smul, mul_inv_cancel₀ tau, one_smul]

theorem gate_arc (k : ∀ e, ∃ b, h.Path e b) : Arc (gate none) := by
  have pushed (e) : Arc (fun t => push (F t e) (x t)) := by
    obtain ⟨b,r⟩ := k e
    refine r.arc_flag.congr fun t ht => ?_
    rw [← r.pos t ht]
    exact (((h.cast t).window e).push ((h.cast t).flag e)).lit
      (Spark.bright_pos (r.flag ht)) |>.symm
  have one : Arc (fun _ => (1 : K)) := Arc.const 1
  exact (one.sub ((one.sub (pushed false)).mul (one.sub (pushed true)))).congr
    fun t _ => (h.gate_formula t).symm

theorem shots (e) :
    ∀ t ∈ delta, Lens.Shot.Solo (a.costume q).h (a.gear q) (F t e).shot :=
  fun t _ => (h.cast t).shot e

variable [ArcTheory]

theorem sail_arc [Lens.Theory] {b} (r : h.Path false b) : Arc (read none) := by
  have health (t) : Healthy (G t (x t)) := h.paid.healthy ..
  have inv : Arc (fun t => (G t (x t))⁻¹) :=
    h.nom.matrix_invZ (fun t _ => by
      simpa only [mul_zero] using (health t).price.detZ) (health 0).det_low
  have grad := Spark.gradient_arc (h.shots false) r.hazy.toAlong
  exact (h.probe.dotZ (inv.mulVecZ grad)).congr fun _ ht => (h.sail_eq r ht).symm

/-! ### Affine speed -/

/-- Lift the gate through light. -/
theorem lit (ht : t ∈ delta) (k : 1/8 < gate (some e) t) :
    ∃ b, h.Path e b ∧ ∀ u ∈ delta, 0 < (F u e).light (b u) := by
  have z : Bright (gate (some e) t) := bright ((by norm_num : (1:K)/16 < 1/8).trans k)
  obtain ⟨l,pos,-,eq⟩ := (((h.cast t).window e).push ((h.cast t).light e)).witness
    (Spark.bright_pos z)
  have zl : Bright ((F t e).light l) := by rw [← eq]; exact z
  obtain ⟨b,rfl,r⟩ := h.path ht (.inl zl) pos
  refine ⟨b, r, fun u hu => Spark.bright_pos (Spark.bright_change zl ?_)⟩
  exact r.hazy.light.high_sub (fun w _ => price_signal ((h.groom w e).light _)) hu ht

variable [Lens.Theory] [Geod.LensTheory]

theorem pad (ht : t ∈ delta) (k : 1/8 < gate (some e) t) :
    Sight c a ∧ Arc (gate (some e)) ∧ Arc (read (some e)) ∧
      ∀ u ∈ delta, ExactPrice 0 (read (some e) u) := by
  obtain ⟨b,r,z⟩ := h.lit ht k
  let dir u := difZ (F u e).win.pos (b u) (0,1)
  have dir_arc : Arc dir := by
    have core := ((Lens.valid ..).probes (h.shots e) r.hazy.toAlong).core
    have col : Arc (fun u => difZ (F u e).win.pos (b u) (Wing.unit 3)) :=
      fun i => core i 3
    rw [show Wing.unit 3 = (0,1) from ?_] at col
    · exact col
    · refine Prod.ext (funext fun i => ?_) rfl
      fin_cases i <;> rfl
  have vel (u) (hu : u ∈ delta) :
      Pen.Glass.V a.tau (G u) (S u) (some e) (x u) = -dir u := by
    rw [← r.pos u hu]
    exact V_pos (((h.legal u).wing e).chart) (z u hu)
  have eq (u) (hu : u ∈ delta) :
      read (some e) u = -(p u ⬝ᵥ dir u) := by
    change speed a.tau (G u) (S u) (some e) (x u) (p u) = _
    rw [speed, vel u hu, dotProduct_neg]
  refine ⟨r.sight, ?_, (h.probe.dotZ dir_arc).neg.congr (fun u hu => (eq u hu).symm),
    fun u hu => (eq u hu).symm ▸ (r.looks hu).1.neg⟩
  refine r.hazy.light.congr fun u hu => ?_
  change _ = Gate (S u) (some e) (x u)
  rw [← r.pos u hu]
  exact (((h.legal u).wing e).chart.pad_at (z u hu)).symm

/-! ### The probe test -/

theorem glass : Probe 0 a.tau G S (fun t => a.band (v t)) x p := by
  refine ⟨h.probe, fun t ht => (h.test t ht).1, fun i => ?_⟩
  by_cases off : ∀ t ∈ delta, gate i t ≤ 1/8
  · exact .inl off
  right
  push Not at off
  obtain ⟨t,ht,k⟩ := off
  obtain ⟨s,z,d,e⟩ :
      Sight c a ∧ Arc (gate i) ∧ Arc (read i) ∧ ∀ u ∈ delta, ExactPrice 0 (read i u) := by
    cases i with
    | none =>
      have two := h.two ht k
      obtain ⟨b,r⟩ := two false
      exact ⟨r.sight, h.gate_arc two, h.sail_arc r, fun u hu =>
        (h.sail_eq r hu).symm ▸ (r.looks hu).2⟩
    | some e => exact h.pad ht k
  obtain ⟨w, ⟨m,hw⟩, bw⟩ := s.band
  exact ⟨z, fun u _ => h.price_gate i u, (Arc.const w).congr (fun _ _ => (bw ..).symm), d,
    m, fun u _ => (bw ..) ▸ hw, .inr ⟨0, e⟩⟩

end Trial
end

/-! ## Funding the probe test -/

abbrev venue := VenueLane.face .wide 4

def selected (j : Year.Rank) : Prop := j = 6 ∨ j = 8

theorem choices {r : Role} (h : selected r.rank) :
    6 ≤ r.rank ∧ venue.chooses r.rank ∧ wants .roost r ∧ r.tiled := by
  unfold selected at h
  revert h
  cases r <;> decide

theorem four : 4 ∈ levels := ⟨by norm_num, by norm_num⟩

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron]
variable [Loom] [Facia] [Keel]

section
variable [Zoom]

structure Medal (c : Coupon) (μ : K) (a : Take) (q : Toll) : Prop where
  sight : a.role = .bridge → Sight c a
  cost : venue.cost c ≤ 1000*q.charge
  courses : venue.Courses c μ 0 a q
  solo : a.Solo q
  dressed : (a.costume q).Dressed a.band
  paid : (a.costume q).Paid

/-- Credentials for both branches of the poses and each wave. -/
structure Window (c : Coupon) (μ : K) : Prop where
  runs : venue.Runs c μ 0
  wide : RangePermit .wide c μ .wide 4
  roost : RangePermit .roost c μ .wide 4
  rich : Rich c
  medal (d) {a : Take} : a.plays → a.b = c.day d → a.crop = .full →
    selected a.role.rank → ∃ q, Medal c μ a q

structure Aim (c : Coupon) (μ : K) (b : K → Pin) (p : K → K4) : Prop where
  probes : b ∈ venue.probes c μ 0
  pocket : ∀ t ∈ delta, b t ∈ (lane .roost c μ .wide 4).pocket
  arc : Arc p
  test : ∀ t ∈ delta, ExactPrice 0 (p t) ∧ Coupon.ask (b t).2 (p t)

namespace Window
variable {c : Coupon} {μ : K} (h : Window c μ) {b : K → Pin} {p : K → K4}
variable {d : Bool} {a : Take}

include h

theorem pocket (k : b ∈ (c.face μ .wide).probes 4)
    (r : ∀ t ∈ delta, b t ∈ (c.face μ .wide).roost) :
    ∀ t ∈ delta, b t ∈ (lane .roost c μ .wide 4).pocket := by
  intro t ht
  rcases k with k|k
  · exact ⟨(h.wide.ok.pose k ht).1, r t ht⟩
  · exact (h.roost.ok.pose k ht).1

theorem shift (k : Aim c μ b p) :
    ∀ᶠ y : K4 × K4 in nhdsZ 0, Aim c μ (fun t => ((b t).1, (b t).2+y.1)) (fun t => p t+y.2) := by
  refine ⟨max 0 (venue.cost c), fun y hy => ?_⟩
  have hi : High (max 0 (venue.cost c)) y := sub_zero y ▸ hy
  have z := hi.mono (le_max_left ..)
  have ar : Arc b := h.runs.test.arc b k.probes
  let f t := ((b t).1, (b t).2+y.1)
  have diff (t) : High (venue.cost c) (f t - b t) := by
    have e : f t - b t = (0,y.1) :=
      Prod.ext (sub_self _) (add_sub_cancel_left ..)
    rw [e]
    exact High.zero.pair (hi.fst.mono (le_max_right ..))
  refine ⟨?_, ?_, k.arc.add (Arc.const _), fun t ht => ⟨(k.test t ht).1.add z.snd, ?_⟩⟩
  · exact h.runs.width b k.probes f (ar.fst.pair (ar.snd.add (Arc.const _))) (fun t _ => diff t)
  · exact fun t ht =>
      (h.roost.ok.keeps (k.pocket t ht) (h.roost.fine _ (k.pocket t ht) (diff t))).1
  · obtain ⟨q,hq,w,i,j,m⟩ := (k.test t ht).2
    refine ⟨q,hq,w,?_,?_,m⟩
    · rw [add_sub_right_comm]
      exact i.add z.fst
    · rw [add_sub_right_comm]
      exact j.add z.snd

/-- A lit or flagged representative on either branch of probes.
Even if the pose uses the standard branch rather than the special
branch, use the contact criterion on the latter's whole pocket. -/
theorem contact
    (playing : a.plays) (eq : a.b = c.day d) (sel : selected a.role.rank)
    {v x e l} (hp : (v,x) ∈ (lane .roost c μ .wide 4).pocket)
    (hl : (a.half e v).Glit l) (hx : (a.half e v).win.pos l = x) :
    a.role = .bridge := by
  have hop : Hop c (token a.role a.color e) d v (a.half e v) := by
    rw [Take.half, eq]
    exact h.rich.hops _ _ playing ..
  have see := hl.imp Spark.bright_pos Spark.bright_pos
  have flag := hop.flag (see.imp id Or.inl)
  rw [hx] at flag
  have m : Seal.roost.chooses a.role :=
    (h.roost.contact _ hop.valid (choices sel).2.2.1).choose d _ flag hp
  exact beq_iff_eq.mp m

theorem trial (k : Aim c μ b p)
    (playing : a.plays) (eq : a.b = c.day d) (crop : a.crop = .full)
    (sel : selected a.role.rank) :
    ∃ q, Trial c a q (fun t => (b t).1) (fun t => (b t).2) p := by
  obtain ⟨q,m⟩ := h.medal d playing eq crop sel
  exact ⟨q, {
    tiled := (choices sel).2.2.2
    solo := m.solo
    dressed := m.dressed
    paid := m.paid
    arc := (h.runs.test.arc b k.probes).snd
    nom := by rw [eq]; exact h.runs.nom d b k.probes
    lease := fun e => ⟨_, m.courses.lease m.cost b k.probes e⟩
    charge := fun t ht => h.roost.charge _ (k.pocket t ht)
    sight := fun {t} _ _ ht hl hx =>
      m.sight (h.contact playing eq sel (k.pocket t ht) hl hx)
    probe := k.arc
    test := k.test
  }⟩

theorem goes [Press] [Head] [Harmony] [ArcTheory] [Lens.Theory] [Geod.LensTheory] :
    c.Goes μ := by
  intro b kb roof p arc test d i mem rank
  have k : Aim c μ b p := ⟨kb, h.pocket kb roof, arc, test⟩
  obtain ⟨a, playing, eq, crop, -, rfl⟩ := take_exists (c.day d) .full false mem
  rw [← eq, ← crop]
  dsimp only
  simp only [Take.press_stave, Take.press_band]
  refine (h.shift k).mono fun y ky => ?_
  obtain ⟨_,j⟩ := h.trial ky playing eq crop rank
  exact j.glass

end Window
end

/-! ## Applying the criterion to an ensemble -/

variable [Aperture] [Vista] [Bell] [Rider]
variable [Cash] [Unary] [Ember] [Treasury] [Ramp] [Rally] [Saint]

theorem window [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble}
    (hp : p.OK) (hg : g.OK p) (u : g.coupon.Upper Calendar.slow) (pair : g.pair) :
    Window g.coupon Calendar.slow := by
  have paid : venue.paid g.coupon Calendar.slow 0 := ⟨u, four⟩
  refine {
    runs := Rally.runs hp hg _ paid
    wide := Ramp.face hp hg .wide u _ rfl _ four
    roost := Ramp.face hp hg .roost ⟨u, pair⟩ _ rfl _ four
    rich := Treasury.rich hp hg
    medal := ?_ }
  intro d a playing eq crop sel
  have brochure : a.b = (g.day d).b := by cases d <;> exact eq
  have ok := hg.day d
  have allowed : a.At (g.day d) (Toll.zero a.b.slip.year) := by
    refine ⟨playing, brochure, ?_⟩
    rw [brochure]
    exact (Cash.audit hp ok).zero _ _ (choices sel).1
  refine ⟨Toll.zero a.b.slip.year, {
    sight := fun hb => Saint.sight hp hg u pair d playing eq hb crop
    cost := ?_
    courses := Rally.courses hp hg _ paid d rfl allowed crop (choices sel).2.1
    solo := Unary.runs a.role hp ok rfl allowed
    dressed := Ember.dressed hp ok allowed.pays
    paid := Ember.paid hp ok allowed.pays
  }⟩
  have price : g.y.b.slip.x ≤ a.b.slip.x := by
    rw [brochure]
    cases d
    · exact le_rfl
    · change _ ≤ g.z.b.slip.x
      rw [(Cash.move hp hg pair).interlace.x]
      eprice [g.y.b.slip.pos]
  change g.y.b.slip.x * c 90 ≤ 1000 * (a.b.slip.x * c 99)
  eprice [price, g.y.b.slip.pos]

public theorem make [Press] [Head] [Harmony] [ArcTheory] [Lens.Theory] [Geod.LensTheory] :
    SunGlass where
  goes hp hg u pair := (window hp hg u pair).goes

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.SunGlass.make

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.SunGlass
