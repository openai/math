module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Account
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Keeper.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Drape.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt.Sketch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetKnife
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Pact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.AeonCoast

/-!
# Strategy of the bridge and mate layers: closing the accounts

Here we actually pay our way through the sleeve, movement and
other facet obligations. This is also where we issue our layer pair
results (`Gala`); in particular we check that painted rays are positioned
correctly in the corridor. We use the rules of drive already considered,
verifying that our actual illumination and switching let us charge for
them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Buoy ZoomCalc.KLinear

open Ultra Set ZoomCalc ZoomCalc.Cart

open Keeper Mercury Zinc Bay Stage Silo AxK
open Room (Pin)

/-! ## Putting strategies around the keeper data -/

namespace Mercury

variable [Request] [Design] [Forecast] [Block] [Grain] [Tube]

def logbook [Charts] [Zoom] : Book := ⟨fun b i => Charts.D i b, fun b i => Charts.E i b⟩

section

variable [Charts] [Screen]

@[instance_reducible] def forgeBridge : BridgeIron :=
  ⟨fun c i => strategy logbook c (track i)⟩

@[instance_reducible] def forgeMate : MateIron :=
  ⟨fun c i => strategy logbook c (track i)⟩

class Pattern [BridgeIron] [MateIron] : Prop where
  bridge [Zoom] (c) (i : Track) : BridgeIron.plan c i.val = strategy logbook c i
  mate [Zoom] (c) (i : Track) : MateIron.plan c i.val = strategy logbook c i

theorem forgePattern : @Pattern _ _ _ _ _ _ _ _ forgeBridge forgeMate := by
  let := forgeBridge
  let := forgeMate
  constructor <;> intro _ c i <;> change strategy _ c (track _) = _ <;> simp

lemma forged [BridgeIron] [MateIron] [Pattern]
    [RimIron] [FlyIron] [ArcIron] [WallIron] [PoleIron] [Iron] [IronCast]
    [Zoom] (c) (i) :
    Iron.get c (idx i) = strategy logbook c i := by
  unfold idx role
  split
  · rw [IronCast.bridge, Pattern.bridge]
  rw [IronCast.mate, Pattern.mate]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.Mercury.forgeBridge
  SmoothBranching.ADS.Ext.Relay.Bridge.Mercury.forgeMate
  SmoothBranching.ADS.Ext.Relay.Bridge.Mercury.forgePattern

variable [Zoom]

lemma score_eq (i b e v q w) : score i b e v q w = award b i e w v q := by
  rw [score, award_eq]
  unfold pay Keeper.cost
  simp only [and_comm]
  unfold rate
  klinear

section

variable {h : Hall K} {wire : K → K} {dw : ℝ} {μ : K} {b : Brochure} {i : Track}
variable (g : Grant h wire dw μ b)
include g

section
variable {x : Pin} {e : Bool} {q : KV 4} (m : Seat b i x e q)
include m

lemma domain : Core i b e x.1 q := Core.gate g.toLocale m.slab m.viable m.gate

lemma domain_germ [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] :
    ∀ᶠ r in nhdsZ q, Core i b e x.1 r := by
  refine mem_nhdsZ.mpr ⟨0, ?_⟩
  intro r n
  have a := Plate.tiny n
  have s : r ∈ (plate i).slab 0.001 := by
    apply Plate.slab_adjust (g.inside m) <;>
      exact (entry_sub ..).trans (a.trans (by norm_num))
  refine ⟨s, fun hi => ?_⟩
  have d := (g.on m.slab m.viable m.gate).2.2.2 hi
  have f := (entry_sub _ _ 3).trans
    ((g.shape i e x.1).lip (Plate.slab_mono (by norm_num) s) m.slab)
  rcases (g.shape i e x.1).sign with p|p <;> rw [p] at d ⊢ <;> klinear [d.1, f, a]

end

variable [Charts] [PiecerAll] [AxK.Theory] [GenericTheory]

lemma from_eye (k : Guarded i b) {x : Pin} {P}
    (v : 0 < ((cover b i x.1).panel P).eye x.2) :
    P = tag i ∧ Seen h wire i x.2 ∧
      ∃ e q, Seat b i x e q ∧ |topD i b x.1 q| ≤ 2 * p ^ 20 := by
  obtain ⟨p, e, q, d, t, viable, lat, side, top⟩ := k.patch v
  have s := g.glimpse (x := x) d.outer (congrArg Prod.snd t) viable (lat.trans (by norm_num))
    (fun hi => le_trans (by norm_num) (side hi)) top
  exact ⟨p, s.2, e, q, s.1, top⟩

lemma openPage [ArcTheory] [ElemTheory] [IntegrationTheory]
    (sea : ∀ {x}, 0.021 ≤ h.R x → 2 * h.d ^ s 603 < h.level x ∧ h.off x ≤ -1)
    (k : ∀ i, Guarded i b) : Page logbook h wire dw μ b where
  toGrant := g
  sea := sea
  mem i w x := (k i).bounds ..
  lifts i := (k i).lifts
  liftsD i := (k i).liftsD
  liftsE i := (k i).liftsE
  recover {i} _ _ v := by
    obtain ⟨e, q, d, t, viable, l⟩ := (k i).support v
    exact ⟨e, q, congrArg Prod.snd t, d.outer, viable, le_trans (by norm_num) l⟩
  peek {i} _ _ v := (from_eye g (k i) (lt_of_lt_of_le (by norm_num) v)).2.1
  val {i x e q} m w := by
    have d := (k i).value (domain g m) w
    rw [m.pin_eq, score_eq] at d
    exact d
  fields {i} _ _ _ m t := by
    have d := domain g m
    rw [← m.pin_eq]
    exact ⟨(k i).holD d _, (k i).holE d _⟩
  pulls {i} _ _ _ m t := (domain_germ g m).mono fun _ d => ⟨(k i).D d _, (k i).E d _⟩

end

end Mercury

/-! ## Daily receipts -/

variable [Request] [Design] [Forecast] [Block] [Grain] [Tube] [Charts]
variable [PiecerAll] [Aperture] [Vista] [Bell] [Rider]

/-- Days: each has a page; a flip has fresh pricing across the days. -/
class Bit : Prop where
  page [AlmanacTables] [Zoom] [Desk] [Calendar] {v : Province} {a : Stagebill} :
    v.OK → a.OK v →
    Page logbook a.b.hall (rail a.b) Calendar.dw Calendar.slow a.b
  guard [AlmanacTables] [Zoom] [Desk] [Calendar] {v : Province} {a : Stagebill} :
    v.OK → a.OK v → ∀ i, Guarded i a.b
  change [AlmanacTables] [Zoom] [Desk] [Calendar] {v : Province} {e : Ensemble} :
    v.OK → e.OK v → e.pair →
    FreshPair e.y.b e.z.b Calendar.dw Calendar.slow

section

variable [Geod.RoundTheory] [Margin]
  [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook]
  [Province.Trust] [Shelf] [PaidLantern] [Arch.Fastener] [Forecast.Ready]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {v : Province} {a : Stagebill}

omit [Charts] [PiecerAll] in
lemma dailyFresh (hv : v.OK) (ha : a.OK v) : Fresh a.b Calendar.dw Calendar.slow :=
  let g := fun i => (Aeon.tests hv i).glows ha
  ⟨Aeon.season hv ha,
    locale_of (ha.hall.symm ▸ tiny hv) (Arch.Fastener.markers hv ha) g,
    ⟨_, g⟩, slow_le⟩

variable [OrbitalTheory] [Safe]

private lemma dailyGuard (hv : v.OK) (ha : a.OK v) (i) : Guarded i a.b :=
  let f := dailyFresh hv ha
  Safe.safe hv ha ((Aeon.tests hv i).glows ha)
    ((OrbitalTheory.orbital hv (Aeon.tests hv i)).follows ha)
    f.toLocale f.toSeason (Arch.Fastener.markers hv ha)

end

theorem issueBit [OrbitalTheory] [Safe]
    [AxK.Theory] [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] : Bit where
  guard := dailyGuard
  page hv ha := by
    refine openPage ⟨dailyFresh hv ha, rfl, rfl⟩ ?_ (dailyGuard hv ha)
    rw [ha.hall]
    intro x r
    constructor
    · exact lt_of_not_ge fun k => by klinear [r, (hv.depot.main_tiny' k).1]
    · exact le_of_lt <| lt_of_not_ge fun k => by klinear [r, (hv.depot.satellite_tiny k).1]
  change hv he hp :=
    ⟨dailyFresh hv he.y, dailyFresh hv he.z,
      fun i => (Aeon.tests hv i).abides he, Aeon.evolving hv he hp⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.issueBit

section
omit [Grain] [Tube] [Charts] [PiecerAll] [Rider]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

lemma Mercury.wire_eq {v : Province} {a a' : Stagebill} (ha : a.OK v) (ha' : a'.OK v) :
    rail a.b = rail a'.b := by
  unfold rail
  rw [ha.card, ha'.card]
  rfl

end

section
variable [Bit] [Screen] [Checked]
  [AxK.Theory] [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

lemma key {r} (h : Part r) : Wallet.Key r := by
  intro _ _ _ _ _ _ hv ha _ hi
  obtain ⟨i, rfl, rfl⟩ := (Checked.slots h _).mp hi
  exact Guarded.well (Bit.guard hv ha i) hi (Bit.page hv ha).width

theorem issueBridgeKey : Wallet.BridgeKey := ⟨key (.inl rfl)⟩

theorem issueMateKey : Wallet.MateKey := ⟨key (.inr rfl)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.issueBridgeKey
  SmoothBranching.ADS.Ext.Relay.Bridge.issueMateKey

/-! ## Accounts -/

section

variable [Screen] [Peaks] [Iron]

/-- Ensemble account: strategy installed; behind it we already
have full funding of the arch and landmarks including
where the wall takes over the roof. -/
class Nickel : Prop where
  account [AlmanacTables] [Zoom] [Desk] [Calendar] {v : Province} {e : Ensemble} :
    v.OK → e.OK v → Account logbook e.coupon Calendar.slow

theorem issueNickel [Bit] [Bay.Arc] [ArcFunds] [Mounts] [Wall.Podium]
    [RimIron] [FlyIron] [ArcIron] [BridgeIron] [MateIron] [WallIron] [PoleIron]
    [Pattern] [IronCast]
    [Checked] : Nickel where
  account hv he := {
    toGeography := (Bit.page hv he.y).geo
    mid := ridge_mid
    late := fun k =>
      (Wall.Podium.defeat k).trans (le_max_of_le_left (le_max_right ..))
    page
      | false => Bit.page hv he.y
      | true =>
        (he.z.hall.trans he.y.hall.symm) ▸ wire_eq he.z he.y ▸ Bit.page hv he.z
    flip := Bit.change hv he
    solo := fun k => congrArg Stagebill.b (he.solo (congrArg Bool.not k)).symm
    valid i := (Checked.slots (part_role i) _).mpr ⟨i, rfl, rfl⟩
    tracks := by
      rintro ⟨r, n⟩ h k
      obtain ⟨i, e, v⟩ := (Checked.slots h _).mp k
      exact ⟨i, congr (congrArg Token.mk e.symm) v.symm⟩
    plan := forged _
    arch := Bay.Arc.ready hv he
    funds := ArcFunds.funds hv he }

variable [Nickel]
variable [AxK.Theory] [GenericTheory] [ArcTheory] [IntegrationTheory]

theorem issueBridgeSide : BridgeSide where
  position := fun hv he => (Nickel.account hv he).position (.inl rfl)

theorem issueMateSide : MateSide where
  position := fun hv he => (Nickel.account hv he).position (.inr rfl)

theorem issueScorecard [ElemTheory] : Wall.Scorecard where
  music hv he := (Nickel.account hv he).music

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.issueNickel
  SmoothBranching.ADS.Ext.Relay.Bridge.issueBridgeSide
  SmoothBranching.ADS.Ext.Relay.Bridge.issueMateSide
  SmoothBranching.ADS.Ext.Relay.Bridge.issueScorecard

/-! ## Further uses of the keeper data -/

section
omit [Aperture] [Vista] [Bell] [Rider]

namespace Mercury

variable [Zoom] {b : Brochure}

lemma worth_core {i e v q} (k : Guarded i b) (m : Core i b e v q) (w) :
    worth b i w (pin i b e v q) = award b i e w v q :=
  (k.value m w).trans (score_eq ..)

namespace Fresh
variable {dw : ℝ} {μ : K}

variable [GenericTheory] [ArcTheory] [IntegrationTheory]

lemma center_reading (f : Fresh b dw μ) (k : Guarded 0 b)
    {q : KV 4} (z : q 2 ∈ Icc 0.085 0.245) (t : |q 3| ≤ 0.001) (e v) :
    worth b 0 false (pin 0 b e v q) = rate (topD 0 b v q / topE 0 b v q) := by
  have m : Core 0 b e v q := by
    refine ⟨Plate.slab_iff.mpr ?_, fun h => (h rfl).elim⟩
    klinear (expand := [Plate.width, Plate.range]) [z, t,
      (show (plate 0).Ready from board.ready 0).startK]
  have u : botD 0 b v q = q 2 - 0.072 := by
    rw [bottomD, board.lo_zero]
    norm_num [map_ofNat]
  change _ = face b 0 false true v q
  apply le_antisymm
  · rw [worth_core k m]
    exact award_face ..
  apply le_of_not_gt
  intro h
  have p₁ : -70 < face b 0 false true v q := lt_of_le_of_lt (k.bounds ..).1 h
  have d : -20 ≤ topD 0 b v q / pay b 0 false true v q :=
    le_trans (by klinear [p₁]) (rate_bound p₁ le_rfl)
  have l : -p ≤ topD 0 b v q := by
    buoy f.tiny [(le_div_iff₀ (f.pay_pos ..)).mp d, f.pay_small 0 false true v q]
  have vi := f.viable f.tiny l (by buoy f.tiny [u, z])
  have g := (f.center vi e v (t.trans (by norm_num))).2
  have btm : 80 * b.hall.d ^ s 272 ≤ botD 0 b v q := by buoy f.tiny [u, z]
  rw [worth_core k m, f.award_badge (le_trans (by norm_num) g) true btm] at h
  exact h.false

end Fresh

namespace Page

open Room.Zones (ray)

variable [AxK.Theory] [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

omit [Request] [Design] [Forecast] [Block] [Grain] [Tube] [Charts] [PiecerAll]
  [AxK.Theory] [GenericTheory] [ElemTheory] [IntegrationTheory] in
private lemma split {x : Pin} {D : Pin → K} (d : HolAt D x) :
    difZ (fun y => D (x.1, y)) x.2 = (fun v => difZ D x (0, v)) := by
  rcases x with ⟨t, y⟩
  ext v
  exact (((HasDifZ.const t).pair HasDifZ.id).comp d).difZ

lemma panel_normal {h wire dw μ} (c : Page logbook h wire dw μ b)
    {i} (k : Guarded i b) {x : Pin} {P}
    (u : 0.3 ≤ ((cover b i x.1).panel P).eye x.2) (j) :
    let r := difZ (fun y => Charts.D i b true (x.1, y)) x.2
    let n := ((cover b i x.1).panel P).normal x.2 j
    n = r (Pi.single j 1) / r (ray x.2) ∧ |n - ray x.2 j| ≤ 1 / 10 ^ 18 := by
  intro r
  obtain ⟨_, a, _, _, m, _⟩ := from_eye c.toGrant k (lt_of_lt_of_le (by norm_num) u)
  have z := c.geo.seen_aboard a
  have e : Echo h i x.2 true r := by
    have w : r = (fun v => difZ (Charts.D i b true) x (0, v)) := split (c.fields m true).1
    rw [w]
    exact c.echoD m true
  have n : ((cover b i x.1).panel P).normal x.2 j = _ :=
    k.normal _ _ _ u (show 1 ≤ |r _| by klinear [c.geo.ray_large z e]) j
  refine ⟨n, ?_⟩
  show |((cover b i x.1).panel P).normal x.2 j - _| ≤ _
  rw [n]
  exact c.geo.normal z e j

end Page

end Mercury
end

/-! ## Paint

Here we read the lanterns as painted, and look at valuations and
walks at their lights. The aim: for each layer, certify (1) all the
`Hops` in our strategy (2) that all lights are in position (in the
`Era` tests).
-/

variable [Screen]

namespace Mercury

omit [Charts] [PiecerAll] [Aperture] [Vista] [Bell] [Rider]
open DSL (Launch Coord)
open Drape.Paint

variable [Zoom]

section

omit [Request] [Design] [Forecast] [Block] [Grain] [Tube] [Screen]

private lemma sharp {x} (h : K.smoothTransition x ≠ 0) : 0 < x :=
  lt_of_not_ge fun k => h (K.smoothTransition.zero_of_nonpos k)

private lemma soft {x} (h : K.smoothTransition x ≠ 1) : x < 1 :=
  lt_of_not_ge fun k => h (K.smoothTransition.one_of_one_le k)

private lemma charged {x} (h : τ 42 x ≠ 0) : 42 ≤ x := by
  have k := sharp h
  norm_num [map_ofNat] at k
  klinear [k]

end

section

variable (b : Brochure) (i : Track) (e : Bool) (v : K)

/-- The dial rules and colors of an individual wing. -/
structure Palette : Prop extends Colors i b e v where
  good : Veil.Good (plate i) e (Bridge.lamp i b e v) (veil i b e v)

abbrev half := dress b.hall.s e (veil i b e v) (Bridge.lamp i b e v)

abbrev here (a : Coord K) : Pin := (v, (half b i e v).win.pos a)

def Lit (a : Coord K) := 0 < (veil i b e v).P 42 (dec b.hall.s e a)

end

omit [Request] [Design] [Forecast] [Block] [Grain] [Tube] [Screen] [Zoom] in
private lemma level : 42 ∈ Veil.levels := by constructor <;> norm_num

namespace Palette

variable {b : Brochure} {i : Track} {e : Bool} {v : K} {a : Coord K} {l : Launch K} {s t : K}
  (w : Palette b i e v)
include w

lemma factors {r q} (k : r ∈ Veil.levels) (d : 0 < (veil i b e v).P r q) :
    0 < (veil i b e v).L r q ∧ 0 < (veil i b e v).G r q :=
  ⟨pos_of_mul_pos_left d (w.good.G.bound k q).1, pos_of_mul_pos_right d (w.good.L.bound k q).1⟩

lemma lights (d : 0 < (half b i e v).light a) : Lit b i e v a := by
  have k : 42.4 ∈ Veil.levels := by constructor <;> norm_num
  obtain ⟨l, g⟩ := w.factors k d
  rw [Lit, Veil.P, w.good.L.nested level k (by norm_num) l,
    w.good.G.nested level k (by norm_num) g]
  norm_num

lemma opens (d : Lit b i e v a) :
    board.viable i (dec b.hall.s e a 2) ∧ 60 ≤ gate i b e v (dec b.hall.s e a) := by
  obtain ⟨l, g⟩ := w.factors level d
  have j := w.viable level l
  rw [w.G level j (w.slab level g)] at g
  exact ⟨j, by klinear [charged g.ne']⟩

/-- If this counts towards a taper, shine gives us plenty of room
on the launch label itself. So we have to be near a gate. -/
lemma taper (d : Lit b i e v a)
    (l : 0 < (half b i e v).shine a.1) (m : (half b i e v).canvas a ≤ 0.94) :
    gate i b e v (dec b.hall.s e a) ≤ 200 := by
  have k : 42.6 ∈ Veil.levels := by constructor <;> norm_num
  have h : 43 ∈ Veil.levels := by constructor <;> norm_num
  let q := dec b.hall.s e a
  have shine : 0 < (veil i b e v).L 43 q := by
    rw [← w.good.label h q 0]; exact l
  have r := w.good.L.nested k h (by norm_num) shine
  change (veil i b e v).P 42.6 q ≤ _ at m
  rw [Veil.P, r, one_mul, w.G k (w.opens d).1 (w.slab level (w.factors level d).2)] at m
  have g := soft (ne_of_lt (lt_of_le_of_lt m (by norm_num)))
  norm_num at g
  klinear [g]

lemma stretch (d : Lit b i e v (l, s)) {u} (r : u ∈ Set.uIcc 0 s) :
    Lit b i e v (l, u) :=
  lt_of_lt_of_le d (w.good.stretch level (dec b.hall.s e (l, s)) u r)

lemma interval (d : Lit b i e v (l, s)) (f : Lit b i e v (l, t))
    {u} (r : u ∈ Set.uIcc s t) : Lit b i e v (l, u) :=
  (uIcc_subset_uIcc_union_uIcc r).elim
    (fun a => w.stretch d (uIcc_comm s 0 ▸ a)) (w.stretch f)

/-- The switches admit a given signed direction. -/
def Allows (b : Brochure) (i : Track) (e : Bool) (v : K) (a : Coord K) (δ : K) :=
  (δ = 1 → 0 < (veil i b e v).dial (dec b.hall.s e a)) ∧
  (δ = -1 → (veil i b e v).dial (dec b.hall.s e a) < 1)

lemma allows_fwd (d : 0 < (half b i e v).minus (l, s)) (r : s ≤ t) :
    Allows b i e v (l, t) 1 := by
  have k := sharp d.ne'
  refine ⟨fun _ => ?_, by norm_num⟩
  refine lt_of_lt_of_le ?_ (w.good.mono (dec b.hall.s e (l, s)) r)
  change 0 < (veil i b e v).dial (dec b.hall.s e (l, s))
  klinear [k]

lemma allows_bwd (d : 0 < (half b i e v).plus (l, s)) (r : t ≤ s) :
    Allows b i e v (l, t) (-1) := by
  have k := soft (sub_ne_zero.mp d.ne').symm
  refine ⟨by norm_num, fun _ => ?_⟩
  exact lt_of_le_of_lt (w.good.mono (dec b.hall.s e (l, s)) r) (by
    change (veil i b e v).dial (dec b.hall.s e (l, s)) < _
    klinear [k])

-- Now with the day's accounts.

variable {h : Hall K} {wire : K → K} {dw : ℝ} {μ : K}
  (c : Grant h wire dw μ b)
include c

omit w in
lemma pos (sl : dec b.hall.s e a ∈ (plate i).slab 0) :
    pin i b e v (dec b.hall.s e a) = here b i e v a := by
  obtain ⟨_, g⟩ := c.lamp
  have j := (g i).pos sl e v
  dsimp only at j
  rw [enc_dec c.tiny.s_pos.ne'] at j
  exact Prod.ext rfl j.symm

section

variable (d : Lit b i e v a)
include d

lemma seat : Seat b i (here b i e v a) e (dec b.hall.s e a) :=
  let sl := w.slab level (w.factors level d).2
  ⟨congrArg Prod.snd (pos c sl), sl, (w.opens d).1, le_trans (by norm_num) (w.opens d).2⟩

lemma depth (k) : 42 * edgeE i b k v (dec b.hall.s e a) ≤ edgeD i b k v (dec b.hall.s e a) := by
  have f := (w.factors level d).1.ne'
  rw [w.L level] at f
  apply (le_div_iff₀ (c.edge_pos ..)).mp
  exact Bool.rec (charged (right_ne_zero_of_mul f)) (charged (left_ne_zero_of_mul f)) k

lemma flag : Flag b i (here b i e v a) :=
  ⟨_, _, w.seat c d, (w.opens d).2, w.depth c d⟩

lemma fare : Fare b i (here b i e v a) e (dec b.hall.s e a) :=
  ⟨w.seat c d, (w.opens d).2, fun k =>
    (w.depth c d k).trans' (by gcongr; exacts [(c.edge_pos ..).le, by norm_num])⟩

omit c in
lemma dial_le : (veil i b e v).dial (dec b.hall.s e a) ≤ clock b (dec b.hall.s e a) := by
  by_cases j : i = 0
  · exact (w.early (.inl j)).le
  exact (w.late j (w.opens d).1 (w.slab level (w.factors level d).2)
    (le_trans (by norm_num) (w.opens d).2)).2.1

variable [AxK.Theory]

lemma rose_here (j : i ≠ 0) :
    rose i b e v (dec b.hall.s e a) =
      if y (here b i e v a).2 < 0.918 then 0 else
      K.smoothTransition (dustLevel b (here b i e v a) - 24) := by
  have s := w.seat c d
  have f := c.frame s
  rw [rose, show pin i b e v (dec b.hall.s e a) = _ from s.pin_eq,
    show Wing.sign e * run i b e v (dec b.hall.s e a) 3 = _ from f.pole j,
    dustLevel, ← f.side j]

lemma pass {δ} (r : Allows b i e v a δ) :
    Pass b i true δ (here b i e v a) e (dec b.hall.s e a) where
  toFare := w.fare c d
  flag _ := w.flag c d
  lights _ := d
  forth _ := r.1
  back _ := r.2
  first f := by
    have k := sharp (lt_of_lt_of_le (r.1 f) (w.dial_le d)).ne'
    rw [← neg_lt_iff_pos_add', lt_div_iff₀ (pow_pos c.tiny.d_pos _)] at k
    buoy c.tiny [k]
  endpt f early := by
    have k := r.2 f
    rw [w.early (early.resolve_left (by decide))] at k
    have k := soft k.ne
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ (pow_pos c.tiny.d_pos _)] at k
    buoy c.tiny [k]
  dust _ j f k := by
    have x := w.seat c d
    have g := w.late j x.viable x.slab (le_trans (by norm_num) (w.opens d).2)
    have btm : 0 ≤ botD i b v (dec b.hall.s e a) :=
      le_trans (mul_nonneg (by norm_num) (c.edge_pos ..).le) (w.depth c d false)
    have a := r.1 f
    rw [g.2.2 (le_trans (by buoy c.tiny []) btm) k, w.rose_here c d j] at a
    split at a
    · exact a.false.elim
    exact ⟨by order, by klinear [sharp a.ne']⟩
  calm _ j f k := by
    have x := w.seat c d
    have g := w.late j x.viable x.slab (le_trans (by norm_num) (w.opens d).2)
    have a := lt_of_le_of_lt g.1 (r.2 f)
    rw [w.rose_here c d j, ite_eq_right (not_lt_of_ge k)] at a
    klinear [soft a.ne]

end

variable [AxK.Theory]

/-- Through a march: `Lit` persists by connectedness along the
label; the direction remains open by monotonicity of the dial.
We can drive, and have the chart germs even at the endpoints. -/
lemma march (d : Bool) (m : 0 < (half b i e v).light (l, s)) (n : 0 < (half b i e v).light (l, t))
    (k : (s < t ∧ 0 < (half b i e v).minus (l, s)) ∨ (t < s ∧ 0 < (half b i e v).plus (l, s))) :
    Ride b i (marching d v (half b i e v).win.pos l s t) := by
  let δ : K := if s < t then 1 else -1
  let z := marching d v (half b i e v).win.pos l s t
  have sign : δ = 1 ∨ δ = -1 := by unfold δ; split <;> simp
  have run (u) : z.trace u = here b i e v (l, s + δ * u) := by
    have r : (if s < t then s + u else s - u) = s + δ * u := by
      unfold δ; split <;> ring
    rw [← r]
    rfl
  have span {u} (a : u ∈ z.span) : s + δ * u ∈ Set.uIcc s t := by
    change u ∈ Icc 0 |t - s| at a
    unfold δ; split <;> rename_i j <;> klinear (expand := [Set.uIcc]) [j, a]
  have lit {u} (a : u ∈ z.span) := w.interval (w.lights m) (w.lights n) (span a)
  change Ride b i z
  refine ⟨e, dec b.hall.s e (l, s), δ, sign, ?_, ?_⟩
  · intro u a
    rw [run]
    refine w.pass c (lit a) ?_
    have s₀ := span a
    rcases k with ⟨j, k⟩ | ⟨j, k⟩
    · have d : δ = 1 := ite_eq_left j
      rw [d] at s₀ ⊢
      exact w.allows_fwd k (by klinear (expand := [Set.uIcc]) [s₀, j])
    · have d : δ = -1 := ite_eq_right (not_lt_of_ge j.le)
      rw [d] at s₀ ⊢
      exact w.allows_bwd k (by klinear (expand := [Set.uIcc]) [s₀, j])
  · intro u a
    refine mem_nhdsZ.mpr ⟨0, ?_⟩
    intro u' small
    have q := small.abs_lt (ExactPrice.real (show (0.001:ℝ) ≠ 0 by norm_num)).low
    norm_num [map_ofNat] at q
    dsimp only [Set.mem_ofPred_eq]
    rw [run]
    refine pos (e := e) (a := (l, s + δ * u')) c
      (Plate.slab_adjust (w.good.slab level (lit a)) ?_ ?_)
    · norm_num [dec]
    change |s + δ * u' - (s + δ * u)| ≤ _
    rcases sign with j | j <;> rw [j] <;> klinear [q]

end Palette
end Mercury

section

variable [Drape.Paint.Once]

omit [Charts] [PiecerAll] in
lemma dailyPalette [AlmanacTables] [Zoom] [Desk] [Calendar] {v : Province} {s : Stagebill}
    (hv : v.OK) (hs : s.OK v) (i e t) : Palette s.b i e t := by
  let := Drape.Paint.Once.single
  exact ⟨Drape.Paint.Once.colors hv hs i e t, ((Single.tests hv i).year hs).good e t⟩

variable [Bit] [Checked] [AxK.Theory] [GenericTheory]

/-- The painted staves pass the corridor check, so we can
also use that information in the year tests. -/
theorem leadUsher : Usher where
  casts m h := findPlays h m
  places := by
    intro _ _ _ _ v s i _ _ hv hs m h e t a u
    rw [m.half hs h.eq] at u ⊢
    obtain ⟨k, r, u⟩ := u
    have l : Lit s.b i e t a := by
      apply lt_of_lt_of_le _ u
      simpa using (K.real_strictMono r)
    have c := Bit.page hv hs
    have o := c.fare_aboard ((dailyPalette hv hs i e t).fare c.toGrant l)
    constructor
    · rw [h.eq, m.role]; exact c.region o
    · rw [h.eq]
      exact le_trans (mul_nonneg (by norm_num) (pow_nonneg c.tiny.d_pos.le _))
        (c.sea (c.geo.room o).2.1.1).1.le
    · rw [h.eq]
      exact (c.outside o).trans (by norm_num)
    · rw [m.role]
      unfold role
      split <;> intro e <;> cases e

theorem issueGala [Drape.Performance] [Incidence] : Gala := leadUsher.gala

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.issueGala

/-! ## Both treasuries -/

section

variable [Peaks] [Iron]
variable [AxK.Theory] [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]

namespace Mercury.Account

omit [Charts] [Aperture] [Vista] [Bell] [Rider]
variable [Zoom]
variable {L : Book} {c : Coupon} {μ : K} (t : Account L c μ)
include t

/-- Old-day acquisition if we reach a gate on either day.
We can already use arch claims there (on a geographic band);
or reach a geographic core of the bridge, in the case of
mates at their other ends. -/
lemma snag {i d x e q} (f : Fare (c.day d) i x e q)
    (k : gate i (c.day d) e x.1 q ≤ 200) (w) :
    ∃ Y : Token, Y.Valid ∧ Y.rank < (idx i).rank ∧ 19 ≤ value c Y false w x := by
  rw [rank_idx]
  have b := t.page d
  rcases b.boundary f (.inl k) with ⟨a, s⟩ | ⟨m, a, _⟩
  · have z : gap (c.day d) x.2 = gap c.y x.2 := by rw [gap, b.hall, b.cable]; rfl
    rw [z, b.hall] at s
    obtain ⟨y, r, v, u⟩ := t.arch.reach
      ⟨a.latitude, z ▸ a.gap, b.hall ▸ a.radius⟩ s false w
    exact ⟨y, v, by rw [Token.rank, r]; split <;> decide, u⟩
  exact ⟨idx 0, t.valid 0, by rw [ite_eq_right m]; decide,
    le_trans (by norm_num) (t.yr.strong a w).ge⟩

lemma hop {d i e v} (w : Palette (c.day d) i e v) :
    Hop c (idx i) d v (half (c.day d) i e v) where
  valid := t.valid i
  flag a := by
    rw [t.flag]
    apply w.flag (t.page d).toGrant
    rcases a with d | d | ⟨_, d⟩
    · exact w.lights d
    · exact d
    · exact d
  walk m n k := by
    rw [t.onFoot]
    exact w.march (t.page d).toGrant d m n k
  snag l r _ m _ :=
    t.snag (w.fare (t.page d).toGrant (w.lights l)) (w.taper (w.lights l) r m)

end Mercury.Account

variable [Nickel] [Checked] [Drape.Paint.Once] [RimSide] [FlySide]

lemma funds {r} (h : Part r) : Funds r := by
  intro _ _ _ _ v e hv he
  have t := Nickel.account hv he
  apply t.funded (RimSide.position hv he) (FlySide.position hv he) h
  intro a k d u crop m
  obtain ⟨i, rfl, rfl⟩ := (Checked.colors h _).mp k
  have j := he.day d
  have eq : e.coupon.day d = (e.day d).b := by cases d <;> rfl
  have w := dailyPalette hv j i m u
  rw [← eq] at w
  have card := j.card
  have hall := j.hall
  rw [← eq] at card hall
  rw [token, Checked.slot, Checked.k, buildK, card, ← hall]
  exact t.hop w

theorem issueBridgeFunds : BridgeFunds := ⟨funds (.inl rfl)⟩

theorem issueMateFunds : MateFunds := ⟨funds (.inr rfl)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.issueBridgeFunds
  SmoothBranching.ADS.Ext.Relay.Bridge.issueMateFunds

/-! ## Portraits -/

section

omit [Aperture] [Vista] [Bell] [Rider]
variable [Zoom]

section
omit [Screen] [Charts] [PiecerAll]
variable {b : Brochure} {i : Track} {e : Bool} {q : KV 4}

lemma Mercury.Fare.salt {x} (m : Fare b i x e q) : Salt.Seat i b e x.1 q :=
  ⟨m.viable, m.slab, m.open_gate, m.width true, m.width false⟩

lemma Salt.Seat.fare {v} (m : Salt.Seat i b e v q) : Fare b i (pin i b e v q) e q :=
  ⟨⟨rfl, m.slab, m.viable, le_trans (by norm_num) m.g⟩, m.g, fun | true => m.top | false => m.bot⟩

end

variable [AxK.Theory] [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]

namespace Mercury.Page

omit [Screen]
variable {b : Brochure} {dw : ℝ} {μ : K}
  (c : Page logbook b.hall (rail b) dw μ b)
include c

lemma ended (v) {x} (j : ended b.hall x) :
    ∃ e q, pin 0 b e v q = (v, x) ∧ Salt.Gem b e v q := by
  have d := j.2.2.2
  rw [Wall.ridge, c.geo.white_lat j.1] at d
  obtain ⟨a, m⟩ := c.geo.chest (by klinear [j.1.1]) d
  obtain ⟨e, q, f⟩ := c.strong_fare (x := (v, x)) a
  exact ⟨e, q, f.pin_eq, f.salt,
    by deckhand c.geo [m, c.depths f.toSeat, c.solid_depths (x := (v, x)) a f.toSeat]⟩

lemma portrait [Peaks] [Mounts] [Peaks.OK] (k : ∀ i, Guarded i b) :
    Salt.Portrait b dw where
  region := c.toLocale
  amounts i v q :=
    have e : b.hall.d ^ s 272 ≤ p ^ 100 := by buoy c.tiny []
    ⟨⟨c.edge_pos i true v q, (c.edge_small i true v q).trans e⟩,
     ⟨c.edge_pos i false v q, (c.edge_small i false v q).trans e⟩,
     by buoy c.tiny [c.top_approx c.tiny i v q]⟩
  peak_zero := by
    apply le_trans _ (le_add_of_nonneg_right (pow_nonneg p_pos.le _))
    simpa [Wallet.peak] using Wallet.peak_le 0
  peek gem := c.hidden gem.1.fare.toSeat gem.2.2.1
  formula {i e v q} m := by
    have a := c.val m.fare.toSeat false
    refine a.trans ?_
    rw [← score_eq, score, cost_false, cost_false]
    unfold Salt.score
    simp [edgeE, pin]
    klinear
  recover {i x} h :=
    let ⟨e, q, f⟩ := c.has_fare (i := i) (x := x) h
    ⟨e, q, f.salt, f.pin_eq⟩
  apron i := (k i).apron
  wide i {_ _} j :=
    c.step_value (i := i) (j.high (by unfold Salt.fare; eprice [c.deep_pos, c.dw_nn])) false
  edge f d := (c.boundary f.fare d).imp_right fun ⟨i, _, e, q, m, t, b, g⟩ =>
    ⟨i, e, q, m.pin_eq, m.salt, g, t, b⟩
  ended := c.ended
  rises {i j e e' v q q'} m n f g h _ r _ d w u :=
    c.rise (x := pin i b e v q) (j := j) (e' := e') (q' := q')
      m n f.fare (h.symm ▸ g.fare) (d.trans (by buoy c.tiny)) r (by
        change Salt.val j b (pin i b e v q) ∈ _
        rw [h, u]; exact w)

end Mercury.Page

namespace Mercury.Account

omit [Charts]
variable [Peaks] [Iron]
variable {L : Book} {c : Coupon} {μ : K} (t : Account L c μ)
include t

omit [ElemTheory] in
lemma signet {q i d e v z} (a : Due c q (idx i)) (f : Salt.Seat i (c.day d) e v z)
    (n : pin i (c.day d) e v z ∈ Zinc.nudge c.y.hall q) :
    Salt.Signet c q i d e v z := by
  have m := f.fare.toSeat
  have r := (t.tight_scope a (t.nudge_scope n) m).trans (show _ ≤ p ^ 31 by buoy t.tiny)
  unfold Salt.Signet
  dsimp only
  rw [t.D m, t.E m]
  rw [t.D m] at r
  cases b : badge c.y.hall i q.x.2
  · have hi : ¬ Salt.crownTest c q := by
      intro h
      rw [((t.signal a).high h.1).2.2.1] at b; contradiction
    have j : i = 0 := by
      by_contra k; rw [(t.center_clear a).edge k] at b; contradiction
    rw [b] at r
    exact .inr ⟨hi, j, rfl, rfl, r⟩
  · rw [b] at r
    exact .inl ⟨rfl, rfl, r⟩

lemma defense : Salt.Defense c where
  support {i d x} k := by
    obtain ⟨e, q, m⟩ : ∃ e q, Seat (c.day d) i x e q := by
      rcases k with k | k
      · obtain ⟨e, q, m, _⟩ := (t.flag d x).mp k
        exact ⟨e, q, m⟩
      · exact (t.page d).recover (w := false) (lt_of_lt_of_le (by norm_num) k)
    exact ⟨e, q, m.viable, m.slab, m.gate, m.pin_eq⟩
  badge a f n := t.signet a f n
  solid {i v x} _ g := by
    rw [t.plan] at g
    obtain ⟨e, q, m⟩ := t.yr.strong_fare (i := i) (x := (v, x)) g
    have s := t.yr.solid_depths (i := i) (x := (v, x)) g m.toSeat
    exact ⟨e, q, m.salt, m.pin_eq, s.1, s.2.1⟩
  go {i d _ _ _} f k := by
    obtain ⟨w, p, h, v, r, g, j⟩ := (t.page d).ride f.fare k d
    exact ⟨w, ⟨t.valid i, p, by rw [t.onFoot, h]; exact g⟩, v, h, r, j⟩
  run s _ :=
    let ⟨e, q, σ, d⟩ := t.ride s
    ⟨e, q, σ, d.sign, fun _ m => ⟨(d.pass m).toFare.salt, (d.germ m).mono fun _ h => h.symm⟩⟩
  radial h a d _ n := t.radial a h.1 n d
  glance k _ a b s _ _ m n := t.glance k a b s m n _

end Mercury.Account

end

variable [Peaks] [Iron]
variable [AxK.Theory] [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]

theorem issueSketch [Bit] [Nickel] [Mounts] [Peaks.OK] : Salt.Sketch where
  first hv ha := (Bit.page hv ha).portrait (Bit.guard hv ha)
  next hv he := (Nickel.account hv he).defense

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.issueSketch

/-! ## Reading the top view -/

open VistaTop Drape.Paint

section
omit [Aperture] [Vista] [Bell] [Rider]
variable [Zoom]

namespace Mercury.Page

omit [Iron] [ArcTheory] [IntegrationTheory] [ElemTheory]
variable {h : Hall K} {wire : K → K} {b : Brochure} {dw : ℝ} {μ : K}
  (c : Page logbook h wire dw μ b)
include c

omit [Screen] [Peaks] in
lemma porch {i q} (r : VistaTop.Porch i q) (e v) :
    Seat b i (pin i b e v q) e q ∧
      200 ≤ gate i b e v q ∧ p ^ 5 ≤ botD i b v q ∧ |topD i b v q| ≤ p ^ 11 :=
  let j := r.band (c.shape i e v)
  c.lookout _ _ r.inside r.viable (j.1.trans (by norm_num))
    (fun k => le_trans (by norm_num) (j.2 k)) r.gap

variable (g : Crowned h wire)
include g

omit [Screen] in
lemma lookout_paid {i x e q} (m : Seat b i x e q) (d : Paid h wire i x.2) (j : high b x) :
    Outlook i q := by
  rw [high, c.hall] at j
  obtain ⟨r, s, t⟩ := c.viewpoint g m (by buoy g.tiny [d.margin]) (by buoy g.tiny [j])
  exact ⟨r, s, t⟩

lemma blue {i} (w : ∀ e v, Palette b i e v) : Blue i b where
  high e v q lit j := by
    obtain ⟨a, rfl⟩ : ∃ a, dec b.hall.s e a = q := ⟨_, dec_enc c.tiny.s_pos.ne' e q⟩
    have f := (w e v).fare c.toGrant lit
    rw [f.pin_eq] at j
    exact c.lookout_paid g f.toSeat (c.fare_paid f) j
  paint e v q r α k := by
    obtain ⟨m, a, d, _⟩ := c.porch r e v
    have s {x} (h : 50 ≤ x) : τ α x = 1 :=
      K.smoothTransition.one_of_one_le (by klinear [k.2, h])
    have u : τ α (botD i b v q / botE i b v q) = 1 := by
      apply s
      apply (le_div_iff₀ (c.edge_pos i false v q)).mpr
      buoy c.tiny [d, c.edge_small i false v q]
    rw [(w e v).G k m.viable m.slab, (w e v).L k, s (by klinear [a]), u, mul_one]
    exact ⟨rfl, rfl⟩
  dial e v q r :=
    (w e v).early (.inr (show _ ≤ p ^ 6 by buoy c.tiny [(c.porch r e v).2.2.2]))

end Mercury.Page

namespace Mercury.Account

variable {c : Coupon} {μ : K} (t : Account logbook c μ)
variable (k : ∀ i d, Guarded i (c.day d))
include t k

omit [ElemTheory] in
lemma topPair : VistaTop.Pair c where
  high d x h j := by
    have a : -70 < worth (c.day d) 0 false x := lt_of_lt_of_le (by norm_num) h
    obtain ⟨e, q, m⟩ := (t.page d).recover a
    exact ⟨e, q, (t.page d).lookout_paid t.toCrowned m ((t.page d).paid_value a) j, m.pin_eq⟩
  sensor := by
    rintro d e v q (r | ⟨z, l⟩)
    · obtain ⟨m, a, b, _⟩ := (t.page d).porch r e v
      exact (t.page d).reading m a b
    exact (t.page d).center_reading (k 0 d) z l e v
  swing {w} s h := by
    obtain ⟨e, q, δ, r⟩ := t.ride s
    have a := r.pass ⟨le_refl 0, s.length.le⟩
    have b := r.pass ⟨s.length.le, le_rfl⟩
    rw [carriage_zero] at a
    refine ⟨e, _, _, a.pin_eq, b.pin_eq, a.lights h, b.lights h, carriage_update .., ?_⟩
    rw [carriage_time]
    rcases r.sign with rfl | rfl
    · exact .inl ⟨by klinear [s.length], a.forth h rfl⟩
    · exact .inr ⟨by klinear [s.length], a.back h rfl⟩

omit [ArcTheory] [IntegrationTheory] [ElemTheory] in
lemma lid (i) : Wax.Lid c (idx i) where
  eye P d x h := by
    obtain ⟨rfl, v, _⟩ := from_eye (t.page d).toGrant (k i d) (x := x) (P := P)
      (lt_of_lt_of_le (by norm_num) h)
    exact ⟨show |srad x.2 - 3| ≤ _ by klinear [(t.compass (t.seen_aboard v)).radius],
      by unfold Mercury.tag; split <;> intro <;> contradiction⟩
  pole := by intro a; simp [idx, role] at a; split at a <;> contradiction

lemma topLook {i Q} (a : Due c Q (idx i)) (h : Q.high) :
    Look i c Q (reply c (idx i) Q) := by
  rw [t.reply_eq, ((t.signal a).high h).2.2.1]
  constructor
  · intro d
    obtain ⟨_, _, m⟩ := t.seat a (t.here Q) d
    obtain ⟨g, l, r⟩ := (t.page d).viewpoint t.toCrowned m
      (t.center_clear a).depth.1 (t.top_height a h)
    exact ⟨_, _, ⟨g, l, r⟩, m.pin_eq⟩
  · intro d e v q r
    exact (t.page d).data ((t.page d).porch r e v).1 true
  · intro d e v q P r
    refine ⟨?_, fun _ => ⟨(k i d).depth _ _ _, (k i d).retreat _ _ _⟩⟩
    rw [show topPanel (role i) = some (window i) by unfold role window; split <;> rfl]
    by_cases w : P = window i
    · rw [w, ite_eq_left rfl]
      have p := t.page d
      have b := r.band (p.shape i e v)
      exact (k i d).eye (domain p.toGrant (p.porch r e v).1) (b.1.trans (by norm_num))
        (fun h => le_trans (by norm_num) (b.2 h))
    · rw [ite_eq_right (fun e => w (Option.some.inj e.symm))]
      exact (k i d).blank w _ _
  · intro d P
    exact (t.page d).panel_normal (P := P) (x := Q.x) (k i d)

lemma topView (w : ∀ i d e v, Palette (c.day d) i e v) : VistaTop.View c where
  blue i d := (t.page d).blue t.toCrowned (w i d)
  pair := t.topPair k
  look _ _ a h _ := t.topLook k a h
  lid := t.lid k

end Mercury.Account
end

theorem issueHill [Bit] [Nickel] [Drape.Paint.Once] : Hill where
  view hv he := (Nickel.account hv he).topView
    (fun i => fun | false => Bit.guard hv he.y i | true => Bit.guard hv he.z i)
    (fun i => fun | false => dailyPalette hv he.y i | true => dailyPalette hv he.z i)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.issueHill

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
