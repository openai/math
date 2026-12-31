module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerEyeEra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Eclipse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.GRatesStaff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveAirbag
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Ground
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Bands
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Foil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Interval

/-!
# Optical plate for emission

Fulfillment of the interface on optics in the setting of the station
and the wave solver's output.

See ADS `demit`, optical integral.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open ZoomCalc T.Glide Ultra Wave Wave.Sweep

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway} {m : ℕ}

/-! ## Western wave test -/

/-- Score as color on the Cartesian ribbon. -/
abbrev radiation (g : Sweep.Score) : Color :=
  fun τ z => g (pack 0 τ.1 τ.2, z.1)

namespace Daylight
variable (d : Daylight f)
include d

theorem silent {ℓ : f.register.Label} {a u}
    (p : f.road.Active m ℓ a u)
    (s : f.road.Dorm ℓ (u 2)) (q : f.road.Quiet (u 2)) :
    f.road.freq ℓ = 0 := by
  have g : ℓ.G = 0 := by
    ext i
    by_contra k
    exact Gateway.halo_not_quiet d.won.good d.usable.valid.room (p.halo k) q
  have r : f.road.freqS.d = 0 := funext fun i => (d.won.rays i).freq
  simp [Road.freq, Score.read, s.out q, g, r]

variable {U : Sweep.Score} (h : Weft f m U) (wall : m ≤ f.c.wall)

theorem station {z} (hz : Place f.c z) : z.1 ∈ f.c.box :=
  west_box d.usable.valid hz.watch.pos hz.watch.west

omit d in
theorem relay (ℓ θ) : env f (radiation U) ℓ θ =
    fun z => f.road.env (slice U 0) ℓ θ (z.1, z.2.1) := by
  funext z; exact (f.road.env_point (slice U 0) ℓ θ z.1 z.2.1).symm

include h wall

theorem texture : Texture f m (radiation U) where
  wall := wall
  hums hz := (h.hears 0).loop (d.station hz)
  hol hz t θ a := by
    rw [relay]
    exact ((h.sings 0).hol t (d.station hz) θ a).comp
      (Hol.id.fst.pair Hol.id.snd.fst) (fun _ => d.slab hz)
  deck hz t v θ a := by
    rw [relay]
    exact (h.sings 0).deck t (d.station hz) v θ a

theorem silence [FourierTheory] {u} (hu : u ∈ f.c.box)
    (quiet : f.road.Quiet (u 2)) (air : Air f m U) (θ a t) :
    f.road.loop (slice U 0) θ a u (t, 0) = f.road.loop (slice U 0) θ a u 0 := by
  have s := (h.hears 0).loop hu θ a
  have c := d.won.chamber (f.c.place a u)
  rw [s.expand_zero c wall, congrFun (s.expand c wall) (t, 0)]
  refine Finset.sum_congr rfl fun ℓ i => ?_
  by_cases e : f.road.chime (f.road.loop (slice U 0) θ a u) ℓ = 0
  · simp [e]
  have p := c.mem.mp i
  have k := d.silent p (air.dorm 0 p.toAllowed hu e) quiet
  simp [waveZ, Road.pairFreq, k, pairZ_prod]

omit h wall

theorem representation {X} (hx : X ∈ belt f.c) (w : ¬East f.c (depth f.c X)) :
    ∃ u ∈ f.c.box, f.c.b.pocketChart u = X ∧ depth f.c X = u 2 := by
  obtain ⟨u, s, rfl⟩ := d.clock.yard.onto_site (d.clock.turf hx)
  have e : depth f.c _ = _ := d.clock.yard.level_at s
  exact ⟨_, west_box d.usable.valid (e ▸ Strip.pos hx) (e ▸ w), rfl, e⟩

end Daylight

namespace Daylight
variable (d : Daylight f)
include d
variable [FourierTheory] [ArcTheory] [ElemTheory]

theorem west {n U} (k : m ≤ count f.c n) (le : n ≤ limit f.c)
    (l : Lifts U) (air : Air f m U) :
    WestCoat f n (radiation U) := by
  have wall := k.trans (count_le le)
  have h : Weft f m U := ⟨l, air.sings, air.ctrl, air.theta⟩
  refine ⟨(d.texture h wall).mono d k (count_le le), ?_, ?_⟩
  · intro z hz w τ
    obtain ⟨u, b, e, -⟩ := d.representation hz.1 w
    have a := h.hol_box d.usable wall b (pack 0 τ.1 τ.2)
    rw [e] at a
    refine a.comp ((Hol.const _).pair Hol.id.fst) (fun _ hv => ?_)
    exact high_prod_iff.mpr ⟨by simp, (high_prod_iff.mp hv).1⟩

  · intro z hz calm τ ζ
    obtain ⟨u, b, e, g⟩ := d.representation hz.1 calm.west
    have s := d.silence h wall b (g ▸ calm.quiet hz.1.pos) air τ.1 τ.2 (ζ / (2*K.pi))
    rw [Road.loop_zero, Road.loop, Road.scroll_point] at s
    rw [mul_zero, mul_div_cancel₀ ζ (mul_ne_zero (by norm_num) K.pi_pos.ne')] at s
    simp only [radiation, Prod.fst_add, Prod.snd_add, ink, ← e]
    exact s

end Daylight

/-! ## Badge and tuning -/

variable {r : Pict.House} {w : K → Wind r.active}

namespace Setting
variable (ok : Setting r)
include ok

theorem day [Block] [J.Ray.Rule] {ga v C u}
    (mat : Incoming r.toPurse ga v C) (risen : Fan.Risen r v C u)
    (compat : Compatible r u f)
    (gem : Glider.Gem f) (z : Zenith r f w) :
    ∃ d : Daylight f, Seal d.badge C u.ink := by
  have vld := z.usable.valid
  have lens : Lens f :=
    ⟨⟨compat.chance.symm ▸ ok.toClock, z.usable.won.good⟩, gem.valid, vld.flown, gem.tested⟩
  have g : ∃ b : Badge f.c, Seal b C u.ink := by
    rw [compat.chance]
    refine Seal.make ?_ risen.issue
    rw [show 0.4 * r.c.db = Fan.d r.y / 5 + Fan.d r.y / 5 by
      change 0.4 * Fan.d r.y = _; ring, E.Place.Lamp.h, sq]
    exact mat.clear.lamp.price.mul mat.clear.lamp.price
  obtain ⟨b, k⟩ := g
  refine ⟨⟨lens, b, z.usable, ?_⟩, k⟩
  rw [k.lamp, compat.chance, compat.outside]
  exact risen.tuned

end Setting

/-! ## Rear windows -/

abbrev triple (r : Pict.House) (a) := 3 * (r.frame a).width

theorem two {a X} (hx : X ∈ r.door (triple r a)) :
    2 * (r.frame a).width ≤ r.h.level X := by
  have h : Fuzzy (K.real 3 * (r.frame a).width) (r.h.level X) := by
    rw [map_ofNat]; exact hx.1
  simpa only [map_ofNat] using (h.coeff_lt (r.frame a).width_pos (show (2:ℝ) < _ by norm_num)).le

namespace Setting

variable (ok : Setting r)
include ok

theorem post (a) : r.At (triple r a) := by
  constructor
  · exact .of_le ((ok.lawful.start_width a).trans (by
      linarith only [(r.frame a).width_pos]))
  · rw [Purse.wall, ok.lawful.dial]
    exact .of_le (by linarith only [(r.frame a).width_le, r.c.L_pos])

theorem inlet_le : inlet r.toPurse ≤ triple r .fan := by
  rw [inlet, ok.lawful.dial]
  change _ ≤ 3 * (1e-10 * r.c.d.Ldiam)
  linarith only [r.c.L_pos]

theorem old {X} (hx : X ∈ r.door (triple r .fan)) :
    2e-10 * r.z.dial.Ldiam ≤ r.h.level X := by
  rw [ok.lawful.dial]
  exact (show _ = 2 * (1e-10 * r.c.d.Ldiam) by ring).trans_le (two hx)

theorem east {X} (hx : X ∈ belt r.c) (h : East r.c (depth r.c X)) :
    X ∈ r.door (triple r .emit) := by
  apply Dial.mem_door

  · have w : ExactPrice (r.c.ω*0.272) r.c.emit.width := r.c.emit.width_exact
    unfold East at h
    change 3 * r.c.emit.width ≤ depth r.c X
    zprice +sign [Strip.exact hx, Strip.pos hx, h, cheap r.c, w]
  · rw [ok.lawful.dial]
    exact (Strip.upper hx).trans (mul_le_mul_of_nonneg_right (by norm_num) r.c.L_pos.le)

end Setting

/-- Final modification was supported near the emission station. -/
def Local (r : Pict.House) (u : Fan.Ash r.active) (w : K → Wind r.active) : Prop :=
  ∀ θ a, r.SameOn (w θ) u.wind a {X | 2 * r.c.emit.width ≤ r.h.level X}

variable {u : Fan.Ash r.active}

theorem Local.east (h : Local r u w) (θ a) :
    r.SameOn (w θ) u.wind a (r.door (triple r .emit)) :=
  ⟨fun _ hx => (h θ a).1 (two hx), fun i _ hx => (h θ a).2 i (two hx)⟩

theorem Local.fan (h : Local r u w) (θ a) :
    r.SameOn (w θ) u.wind a (r.door (triple r .fan)) :=
  let le : 2 * r.c.emit.width ≤ 2 * (r.frame .fan).width :=
    mul_le_mul_of_nonneg_left r.c.emit.width_le (by norm_num)
  ⟨fun _ hx => (h θ a).1 (le.trans (two hx)),
    fun i _ hx => (h θ a).2 i (le.trans (two hx))⟩

theorem Setting.merge [RawTheory] (ok : Setting r) {ga v C p}
    (mat : Incoming r.toPurse ga v C)
    (risen : Fan.Risen r v C u)
    (z : Zenith r f w) (g : Local r u w)
    (entry : r.Storm (inlet r.toPurse) 0.65 30 .entered (v 0))
    (lee : r.Lee (inlet r.toPurse) 0.65 (r.width 75) (v 0) p) :
    r.Lee (3 * brim r.c) 0.65 (r.width 75) (w 0) p := by
  let h := ok.lawful.valid
  let p' := lee.mono h (.of_le ok.inlet_le) le_rfl le_rfl
  refine p'.reuse lee.toKeel h (entry.charged_zero h) ((z.exit 0).charged_zero h)
    (ok.post .fan) (by norm_num) r.width_le_78 ?_ (fun _ _ _ => ⟨rfl, rfl⟩)
  have a : r.SameOn u.wind (v 0) 0 (r.door (triple r .fan)) :=
    h.sameOn (fun _ hx => risen.rear _ _ (.inl (ok.old hx)))
      (by rw [risen.no_voice, mat.blank]; intro i X _; rfl)
  have b := g.fan 0 0
  exact ⟨(b.1.trans a.1).symm, fun i => ((b.2 i).trans (a.2 i)).symm⟩

/-! ## The cabinet and screenplay -/

open J J.Eye

abbrev negative (r : Pict.House) (v : r.active.View) (w : Wind r.active) : Ham :=
  fun a z => (v.H1 (w.take a) z).re

structure Theater (r : Pict.House) (v : r.active.View) : Prop extends Setting r where
  eye : Clip.Eye r.c.b r.z v.back
  shines : r.Shines v
  flight {w : Wind r.active} : r.Ready 17 .refinement w →
    Flight r.toPurse w .refinement v.back (negative r v w)

namespace Theater

variable {v : r.active.View} (t : Theater r v)
include t

variable [FourierTheory] [ArcTheory] [ElemTheory] [RawTheory] [HullTheory] [Lucid.LucidTheory]

theorem screenplay {v₀ C} (risen : Fan.Risen r v₀ C u)
    (compat : Compatible r u f) (z : Zenith r f w) (g : Local r u w)
    {d : Daylight f} (sig : Seal d.badge C u.ink) :
    Screenplay r w (negative r v ∘ w) d v := by
  have ok := t.lawful.valid
  have paid (θ a) : r.Charged (w θ) a := (z.exit θ).charged ok a
  refine ⟨⟨t.toSetting, t.eye, fun θ => t.flight (z.exit θ).toReady, z.ga⟩, compat.chance,
    t.shines.halo, fun θ a _ p => t.shines.real_H (paid θ a) .surrogate
      (Shimmer.mem_rim _ p), ?_, ?_⟩
  · have le : r.active.cap ≤ Fan.stock r.c := t.cap.trans (by eprice [])
    refine ⟨_, _, _, sig, risen.owns.restrict le, risen.scene ok, ?_⟩
    intro θ a y hx h p
    have h' : r.Charged u.wind a := risen.charged ok a
    exact t.shines.localityH (ok.locality (t.post .emit))
      (paid θ a).fine h'.fine (g.east θ a) _ (Shimmer.mem_rim _ p) (t.east hx h)
  · obtain ⟨P, s, deck, script, e, west⟩ := z.joint
    refine ⟨_, inferInstance, (fun τ => pack 0 τ.1 τ.2), s, _, _,
      ((LiftsOn.const 0).pair LiftsOn.id).post lift_pack,
      fun τ => e _ _, deck, script, ?_⟩
    have cost : r.c.m.v 241.44 ≤ count f.c r.active.cap := by
      rw [compat.chance]
      exact (show _ ≤ r.c.m.v 241.45 by eprice []).trans
        (Nat.le_mul_of_pos_left _ ok.active.cap_pos)
    intro m p _ h
    have a := west p.1 h
    exact d.west cost (compat.chance.symm ▸ t.wallet) a.1 a.2

end Theater

theorem edge : Ride.bay r.toPurse ≤ slipway r.c := by
  change mon (r.c.f * (0.32 * (r.c.m.v 230.75 : ℝ)⁻¹)) ≤ mon (r.c.ω * 0.3)
  ezprice +sign [r.c.y.pos]

end

/-! ## In the compact step -/

section
open ZoomCalc Stage Silo J J.Eye

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext] [J.Anchor.Oracle] [J.Trainer.Lease]
variable [Plate.Rules] [Ray.Rule]

variable [Docket] [Clip.Valid] [WalletTheory] [T.Glide.Early] [FrontTheory]
variable [ForgeTheory] [EnergyTheory]

theorem staging [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Theater house (Clip.cabinet true).look := by
  let := Scenario.calendar
  have ok := Docket.lawful
  have budget := FrontTheory.conditions
  have yard : Yard house.c.b (g house.c) := by
    refine ⟨ok.chance.regular, fun {X} e => Docket.healthy ?_⟩
    change house.h.level X = 0 at e
    rw [e, abs_zero, ok.dial]
    exact mul_nonneg (by norm_num) house.c.L_pos.le
  exact ⟨⟨⟨yard⟩, ok, budget.margin Calendar.today, budget.s_le_one, ForgeTheory.forge.reef⟩,
    Clip.Valid.eye true, WalletTheory.shines, fun h => EnergyTheory.flight h⟩

variable [FourierTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [FilterTheory] [TransferTheory] [HullTheory] [GenericTheory]
  [Warden.LowTheory] [RawTheory] [Lucid.LucidTheory]
  [Geo.StaffTheory] [Geo.OrthoTheory] [Geo.Locate] [Geo.MeridianTheory]
  [Plate.Theory] [Plate.GraftTheory] [Plate.PrecomposeTheory]
  [Newton] [Surgery]

public theorem provider : Sun where
  earn material veil entry lee axis risen compat gem zenith rear := by
    have t := staging
    obtain ⟨_, s⟩ := t.day material risen compat gem zenith
    have p := t.screenplay risen compat zenith rear s
    have k := t.merge material risen zenith rear entry lee
    obtain ⟨_, _, l⟩ := p.land veil s k axis
    exact l.install compat.chance ForgeTheory.forge t.lawful gem (edge (r:=house))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Sun.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun
