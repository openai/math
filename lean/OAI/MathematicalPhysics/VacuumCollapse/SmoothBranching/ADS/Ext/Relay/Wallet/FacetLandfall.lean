module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetUplands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetCastoff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetKnife
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.ExtraSmall

/-!
# Sealing the meridian dossier

Putting together the local ingredients on valid years (`Meridian`).
See ADS `rgeo`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Silo Room Stage

section
open scoped Kettle
open Zinc

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} (hp : p.OK)
include hp

open Calendar

variable {y : Stagebill}

omit hp [Rider] in
theorem year (hy : y.OK p) : Run y.i :=
  today.mono (by rcases hy.index with h | h <;> omega)

/-- Prices at age zero. -/
theorem eraEarly (hy : y.OK p) (age : y.b.slip.age = 0) :
    ExactPrice 1 y.b.hall.d ∧ ExactPrice T.sVal y.b.hall.s ∧
    ExactPrice (s 274) (breadth y.b) ∧
    T.sVal + s 302 < y.b.slip.x * c 99.9 := by
  have hi := year hy
  rw [hy.edition.slip] at age
  have y0 : yr y.i = 0 := by rw [yr_age hi, age]; rfl
  have d := dw_early (yr_early hi.next (by omega))
  have money := hp.conditions.coins
  unfold breadth
  rw [hy.hall, hy.edition.slip]
  rw [d] at money
  refine ⟨money.d.exactPrice, ?_, ?_, ?_⟩
  · simpa only [one_mul] using money.s.exactPrice
  · have b := (stamp_wide_mild hp.main hi.next (by omega)).exactPrice
    rw [y0, Int.cast_zero, add_zero] at b
    exact b
  · have x := yr_exact hi.next (by omega)
    rw [y0] at x
    change _ < Desk.xw _ * _
    rw [xw_start x, hp.main, Lane.startWt]
    eprice []

variable [Forecast.Ready]

theorem eraWide (hy : y.OK p) : 0 < breadth y.b ∧ High 0 (breadth y.b) := by
  have := hp.compact
  have hi := (year hy).next
  unfold breadth
  rw [hy.edition.slip]
  have k := stamp_wide hp.main hi
  exact ⟨k.pos, k.price.high (wide_pos hp.main hi)⟩

theorem eraSlim {e : Ensemble} (he : e.OK p) (pair : e.pair) :
    breadth e.z.b ≤ breadth e.y.b / 100 := by
  have := hp.compact
  unfold breadth
  rw [he.z.edition.slip, he.y.edition.slip]
  have y := (year he.y).next
  have z := (year he.z).next
  have i : e.y.i < e.z.i := by rw [(he.pair pair).1, (he.pair pair).2.1]; decide
  have k := stamp_wide hp.main y
  have gap : Calendar.wide e.y.i < Calendar.wide e.z.i := by
    kettle [wide_pos hp.main y, wide_step hp.main y i]
  have h := ((stamp_wide hp.main z).price.high gap).div k.low
  rw [sub_self] at h
  kettle (units := [k.pos]) [h]

end

variable [Grain]
section
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [ExtraSmall] [Province.Trust]

theorem sound [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} (h : p.OK) :
    Sound p.hall where
  s_pos := by rw [h.depot.s_eq]; exact season.pos _
  tiny := by
    rw [h.depot.s_eq]
    refine le_trans ?_ (h.depot.d_small.trans (by norm_num))
    rw [h.depot.d_eq, ← season.one]
    apply season.anti
    eprice []
  d_pos := h.depot.d_pos
  small := by
    refine h.margin.trans ?_
    kettle [ExtraSmall.tiny]
  main hx := by kettle [h.depot.main_tiny hx]
  satellite hx := by kettle [h.depot.satellite_tiny hx]

end

variable [Peaks] [PiecerAll] [Loom] [Facia]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {e : Ensemble} (he : e.OK p)

/-! ## Reading the card -/

omit [Rider]
include he
section
omit [Grain] [Peaks] [PiecerAll] [Loom] [Facia]

omit [Aperture] [Vista] [Bell] [AlmanacTables] he in
theorem dayEq (d) : e.coupon.day d = (e.day d).b := by cases d <;> rfl

theorem dayHall (d) : (e.coupon.day d).hall = e.y.b.hall := by
  rw [dayEq, (he.day d).hall, he.y.hall]

theorem dayCard (d) :
    shadowCard (e.coupon.day d).print =
      ⟨e.y.b.hall, (e.coupon.day d).slip.toAlmanac, p.venue⟩ := by
  rw [dayEq, (he.day d).card, he.y.hall]

theorem dayWidth (d) : e.y.b.slip.x * c 99 ≤ (e.coupon.day d).slip.year.B0 := by
  rw [dayEq, (he.day d).edition.slip, he.y.edition.slip]
  have i : e.y.i ≤ (e.day d).i := by
    cases d
    · exact le_rfl
    · by_cases h : e.pair
      · change _ ≤ e.z.i
        rw [(he.pair h).1, (he.pair h).2.1]
        decide
      · change _ ≤ e.z.i
        exact le_of_eq (congrArg _ (he.solo (by simpa using h)))
  change Desk.xw _ * _ ≤ Desk.xw _ * c 100
  eprice [Desk.xw_pos e.y.i, Desk.xw_strictMono.monotone i]

end

variable [HarmonyLoom]

theorem dayAtlas (d v) : (e.coupon.day d).atlas v =
    Zinc.atlas e.coupon.y.hall (breadth (e.coupon.day d))
      (fun X => sleeve e.coupon X d v) cut := by
  rw [HarmonyLoom.loom_eq]
  change Zinc.atlasK (e.coupon.day d).print _ = _
  rw [Zinc.atlasK, dayCard he]
  rfl

theorem dayTreat (d v) : reliefX (e.coupon.day d) v =
    Zinc.treat e.coupon.y.hall (breadth (e.coupon.day d)) ((e.coupon.day d).atlas v) := by
  rw [HarmonyLoom.facia_eq, HarmonyLoom.loom_eq]
  let b := e.coupon.day d
  change Zinc.treat (shadowCard b.print).hall (shadowCard b.print).year.width.wide _ = _
  unfold b
  rw [dayCard he]
  rfl

end

/-! ## Sealing -/

variable [Press] [Head] [Harmony] [Iron] [Film]
variable [AxK.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem castSeal [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p : Province} {e : Ensemble} (hp : p.OK) (he : e.OK p)
    (g : Purse e.coupon) : Sealed e.coupon where
  shore := g.shore
  patrol := g.patrol
  cap v := g.harbor v
  roof v _ age z := g.roof_card age z v
  lower v age := g.lower age v
  lee_pad v _ _ rk ha := g.buffer v rk ha (by eprice [e.coupon.y.slip.pos])
  turns := by
    intro v d a ha C C' cell h h' r
    have day : Event p (e.day d).i (e.coupon.day d) (e.day d).w := by
      rw [dayEq]; exact he.day d
    have secure := ((g.patrol v).treat ha cell.rank r).secure d
    have valid {crop} (hc : cell ∈ Press.cells crop) :
        SwoopSecure (e.coupon.y.treat v a) (stave (e.coupon.day d) v crop cell) :=
      fun s _ _ k => secure ⟨crop, cell, hc, rfl, s, k⟩
    refine localCrop hp day h ?_ ?_ (valid h) (valid h')
    · intro x hx y hy
      have ok : rock e.coupon.y (awl e.coupon.y) (v, x) (v, y) :=
        .inl (price_pin ((High.price hy).mono (dayWidth he d)) v)
      exact ((g.frame.width.treat ok).cap (by kettle [ha])).mp hx
    · intro x hx
      rw [dayHall he]
      exact (g.treat_lee ha hx).1

variable [HarmonyLoom] [Zinc.Bank] [Treasury] [Lock] [Forecast.Ready]
variable [RimHail] [FlyHail] [ArcHail] [BridgeHail] [MateHail] [WallHail] [PoleHail]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [ExtraSmall] [Province.Trust]
variable [Peaks.OK]

omit [ArcTheory] [IntegrationTheory] [GenericTheory] in
theorem money [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p : Province} {e : Ensemble} (hp : p.OK) (he : e.OK p) :
    Purse e.coupon where
  toSound := by
    change Sound e.y.b.hall
    rw [he.y.hall]
    exact sound hp
  toRich := Treasury.rich hp he
  toGold := Zinc.Bank.gold hp he
  hail
    | .rim => RimHail.hail hp he
    | .fly => FlyHail.hail hp he
    | .arc => ArcHail.hail hp he
    | .bridge => BridgeHail.hail hp he
    | .mate => MateHail.hail hp he
    | .wall => WallHail.hail hp he
    | .pole => PoleHail.hail hp he
  frame := Lock.frame hp he.y
  place := dayHall he true
  atlas := dayAtlas he
  treat := dayTreat he
  wedge := cut_le
  wide d := by rw [dayEq]; exact eraWide hp (he.day d)
  slimmer := eraSlim hp he
  early := eraEarly hp he.y
  live := castoff_alive hp he
  sway h := by
    rcases castoff_sways hp he h with rfl | ⟨X, w, r, m, s, more⟩
    · exact .inl rfl
    · exact .inr ⟨X, w, r, ⟨m, s, fun _ ht =>
        (((Treasury.rich hp he).slot m.valid).walk m).flag s ht⟩, more⟩
  buried := castoff_snag hp he

theorem meridian [Pole.Survey] [Keel] [Slipway] [WallPier] [PolePier] :
    Meridian where
  sealed hp he := castSeal hp he (money hp he)
  pier hp hb h := by
    rw [Slipway.eq]
    have g := money hp hb.solo
    exact castPier hp hb h g (castSeal hp hb.solo g)
  cells crop := by rw [Harmony.cells, Harmony.cells]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Wallet.meridian

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet
