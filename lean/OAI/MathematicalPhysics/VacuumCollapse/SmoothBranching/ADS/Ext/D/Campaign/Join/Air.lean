module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Permit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GRatesFares
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipBreezeAction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Peel.Shine

/-!
# The chamber probes for joining

On passage into G, we need regularity of our data under the
G-family of probes (the active scopes). Here we verify all remaining
geometric probe requirements of the jet construction. We also show
that the three input metrics to this calculation are safe to use and
pass these probes. We derive shell regularity and price estimates,
including those on the dark side of the vanishing apertures (the
flank chamber). This leaves the main weather of the chamber
Hamiltonian: we give its checklist here as `DeskOK`. Thus given
these requirements and the warm result we are in position to
go to `Session.Ready`.

Also, when we have the candle at the exit, we can start with the
`Etude` there. We treat metric and phase regularity from the same
viewpoint; the engineering calculations are set up as tests on
the gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo G Rotate
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

/-- Our roof is one supported by the probe calculus; here is what we use about it. -/
structure Shelter (d : roof) : Prop where
  plan {s} : s ∈ Wx.active today d → Wx.Plan today ann s
  warm : Wx.Covers (Wx.warm today) (Wx.active today d)

section
variable [Warden.Entry]

theorem climate : Wx.Climate today ann :=
  ⟨_, by unfold Warden.stipend; fare, Warden.Entry.budget.regular⟩

theorem open_shutters [TurnTheory] : Shutters := by
  apply shutters
  intro j hj
  obtain ⟨f, h⟩ := TurnTheory.visage climate hj
  have a : Tap today.x f := ⟨h.uniform, h.range, fun t z x => h.period x t z⟩
  refine ⟨f, a.mono (by fare), ?_, h.support⟩
  intro x hx
  apply h.on
  depths [hx]

variable [Wx.SkyTheory]

theorem air : Wx.Airspace today ann := climate.air

theorem track_wide : WideZ track := by
  refine ⟨Wfee, ?_⟩
  intro u hu v hv
  have i : v 2 ∈ Wx.field today := air.widen hu.2 (hv.apply 2)
  exact ⟨air.band i,i⟩

theorem test_const {u : KV 4} (hu : u ∈ track) (d : roof) (a) :
    Etch.Test plans d (fun _ => a) (fun _ => u) := by
  have m : Wx.Day today (today.x * today.page.v 237) (today.f / today.page.v 241.1) :=
    ⟨⟨by fare, by fare⟩, ⟨by fare, by fare⟩⟩
  exact ⟨fun _ _ => hu, (air.active_day m d).probe (Set.mem_singleton _)
    ((Wx.Fair.const a).probe_const hu.2)⟩

omit [Wx.SkyTheory] in
theorem lifted_view : LiftsOn view track := by
  refine regular.chart_reg.lifts.comp (U := track) (f := ann.pocket) ?_ (fun _ h => h.1)
  have c (j : Fin 4) : LiftsOn (fun u => u j) track := LiftsOn.id.apply _
  apply LiftsOn.pi
  intro j
  fin_cases j <;> simp only [T.Glide.Ann.pocket, T.Glide.Ann.atDepth, div_eq_mul_inv]
  · exact ((c _).mul (.const _)).mul (.const _)
  · exact ((c _).mul (.const _)).mul (.const _)
  · exact LiftsOn.add (.const _) ((c _).mul (.const _))
  · exact (c _).mul (.const _)

variable {d : roof} {a : K → Sky} {u : K → KV 4}

omit [Warden.Entry] [Wx.SkyTheory] in
theorem Shelter.pose (h : Shelter d) (t : Etch.Test plans d a u) :
    PoseLegit today u := by
  obtain ⟨_,m,w⟩ := t.2
  exact (h.plan m).pose w

theorem test_move (t : Etch.Test plans d a u) :
    Arc a ∧ Arc (view ∘ u) ∧ ∀ e ∈ delta,
      High (Etch.cheap plans) (a e - a 0) ∧
      High (Etch.cheap plans) (view (u e) - view (u 0)) := by
  obtain ⟨_,m,w⟩ := t.2
  obtain ⟨v,k⟩ := air.active_move m w
  have l : Etch.cheap plans ≤ today.x * today.page.v 230 := by fare
  exact ⟨w.fair.arc, v, fun _ he => ⟨(k he).fst.mono l, (k he).snd.mono l⟩⟩

variable [Geo.StaffTheory]

theorem Shelter.mer_arc (h : Shelter d) (t : Etch.Test plans d a u) :
    Arc (basis ∘ u) := by
  have pose := h.pose t
  have tr := t.1 zero_mem_delta
  have k : 0 ≤ Wx.kappa today (u 0 2) :=
    (show 0 ≤ Wfee by fare).trans (air.le_kappa tr.2)
  refine (Geo.StaffTheory.line Warden.Entry.budget.regular).hol tr.1 false pose.arc ?_
  intro z hz
  refine ⟨high_pi_iff.mpr fun j => (mem_box.mp (pose.move hz) j).mono ?_, (t.1 hz).1⟩
  apply le_trans (b := over today)
  · unfold Warden.stipend; fare
  have : 0 < over today := by fare
  fin_cases j <;> simp [poseWidths] <;> linarith

theorem Shelter.glass [Cast] [Hand] [NomNext] [TrayBed] [Warden.Next]
    (h : Shelter d) : Etch.Glass plans d where
  setting tu := setting tu.1 (zone_view tu)
  lifts := lifted_view
  mer_lifts := (Geo.StaffTheory.line regular).lifts track_wide (fun _ t => t.1) _
  arc t := ⟨(test_move t).2.1, fun _ ht => ((test_move t).2.2 _ ht).2⟩
  mer_arc t := h.mer_arc t
  const tu := test_const tu d
  mer _ tu tv := basis_turn tu.1 tv.1

end

omit [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
  [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario] in
-- As in Passport.Facing
theorem price_m (i : Iso) : Price 0 i.m := by
  intro j k
  refine Price.one.of_abs_le (sq_le_sq.mp ?_)
  calc
    i.m j k ^ 2 ≤ ∑ a, i.m a k ^ 2 :=
      Finset.single_le_sum (f := fun a => i.m a k ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ = (i.mᵀ * i.m) k k := by simp only [pow_two, Matrix.mul_apply, Matrix.transpose_apply]
    _ = 1^2 := by rw [i.orth, Matrix.one_apply_eq, one_pow]

section
variable [Warden.Entry] [Wx.SkyTheory] [ElemTheory]

theorem shine (d : roof) : Etch.Shine plans d where
  price a := price_m a.turn
  lifts := Iso.azMat_lifts (LiftsOn.id.apply 1)
  window {a u} t := by
    obtain ⟨aa, av, k⟩ := test_move t
    have r : Set.MapsTo (fun z => a z 1) delta (disc 0 (a 0 1)) :=
      fun _ hz => ((k _ hz).1.apply 1).mono (by fare)
    refine ⟨(aa.apply 2).pair (Iso.pos_arc (aa.apply 0) (aa.apply 1) av r), ?_,
      Iso.azMat_arc (aa.apply 1) r⟩
    intro z hz
    obtain ⟨q,v⟩ := k z hz
    have l := Breeze.price_of_radius
      ((zone_radius (zone_view (t.1 zero_mem_delta))).2.trans (by norm_num))
    exact (q.apply 2).pair (Iso.pos_high_sub (q.apply 0) (q.apply 1) v (l 0) (l 1))

theorem Shelter.weather [Cast] [Hand] [NomNext] [TrayBed] [Warden.Next] [Geo.StaffTheory]
    {d} (h : Shelter d) : Weather d := ⟨h.glass, shine d⟩

end

/-! ### Gauges -/

open scoped ComplexConjugate
section
omit [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
  [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario]

theorem ofK_re {z : KC} (h : conj z = z) : (z.re : KC) = z := by
  ext
  · simp
  have t := congrArg KC.im h
  rw [KC.conj_im] at t
  simp
  linarith

theorem still_rest (a : Sky) : still a + Sky.rest (a 2) = a := by
  ext i
  by_cases hi : i = 2 <;> simp [still, Sky.rest, hi]

theorem unmat_price (i : Iso) {q M} (h : Price q M) : Price q (i.unmat M) := by
  have p : Price 0 i.mc := fun j k => (price_m i j k).ofK
  have t : Price 0 i.mcᵀ := fun j k => p k j
  simpa only [Iso.unmat, zero_add, add_zero] using (t.mul h).mul p

theorem unmat_compare (i : Iso) {q M N} (h : Price q (M - N)) :
    Price q (i.unmat M - i.unmat N) := by
  simpa only [Iso.unmat, Matrix.mul_sub, Matrix.sub_mul] using unmat_price i h

theorem turned (g : Wax.Bed) (a X) :
    turnBed g a X =
      (a.turn.mᵀ * g (a 2) (a.turn.pos X) * a.turn.m).map KC.ofK := by
  change _ = (algebraMap K KC).mapMatrix _
  rw [map_mul, map_mul]
  rfl

theorem turned_shift (g : Wax.Bed) {r : Sky} (hr : r 2 = 0) (a) :
    turnBed g (r+a) = r.turn.pull (turnBed g a) := by
  unfold turnBed turnMF
  erw [Sky.turn_add, Pi.add_apply, hr, zero_add, Iso.pull_trans]

end

theorem turned_beat {g : Wax.Bed} (k : Prism.Deck group g)
    {r} (hr : early r) (a : Sky) :
    turnBed g (r+a) = turnBed g a := by
  funext X
  rw [turned, turned]
  have w : (r+a).turn = a.turn.trans r.turn := by rw [add_comm, Sky.turn_add]
  rw [w, Iso.m_trans, Iso.pos_trans, Matrix.transpose_mul]
  have e : g ((r+a) 2) (r.turn.pos (a.turn.pos X)) =
      r.turn.m * g (a 2) (a.turn.pos X) * r.turn.mᵀ :=
    k (early_jump hr a) _
  rw [e]
  simp only [Matrix.mul_assoc, show ∀ M, r.turn.mᵀ * (r.turn.m * M) = M from
    fun M => by rw [← Matrix.mul_assoc, Iso.orth, Matrix.one_mul]]

section
variable [Cast] [Hand] [Radios]
/-- In particular, ready in all spectator frames. -/
abbrev Fits := Bat.Fit plans aheadDay Radios.main.venue
abbrev feeBed := aheadDay.x * aheadDay.page.v 225

theorem fits_scale {f} (h : Fits f) (a : Sky) :
    f a = a.turn.pull (f (.rest (a 2))) := by
  simpa only [still_rest, Sky.turn_still] using h.shift (still_two a) (.rest (a 2))

variable [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
  [RSky.Lamp] [NomNext] [Permit]

theorem venue : Radios.main.venue = turnBed ground :=
  Permit.decoded.venue

theorem venue_rest (v) : Radios.main.venue (Sky.rest v) = Silo.Call.tint (ground v) := by
  rw [venue, turn_rest]

theorem joint {f} (h : Fits f) : UniformZ Radios.main.w (Function.uncurry f) := by
  rw [Permit.legacy.width]; exact h.joint

theorem eligible {f} (h : Fits f) : Session.Eligible f := by
  intro a
  refine ⟨h.symm a, ⟨(joint h).lifts.comp (.pair (.const _) .id) (Set.mapsTo_univ ..), ?_⟩,
    (h.price a).mono ?_⟩
  · intro X z az m
    exact (joint h).hol (a, X) ((Arc.const a).pair az)
      (fun _ t => High.pair (by simp) (m t))
  · change Radios.main.base ≤ feeBed
    rw [Permit.legacy.base]
    fare

theorem fits {g : Wax.Bed} {w}
    (u : UniformZ w (Function.uncurry (turnBed g))) (le : w ≤ Campaign.width today)
    (p : ∀ v, Price feeBed (g v - ground v)) (s : ∀ v X, (g v X).IsSymm)
    (b : ∀ r a, early r → turnBed g (r+a) = turnBed g a) :
    Fits (turnBed g) where
  joint := ⟨u.lifts, fun q => (u.hol q).mono (disc_anti le)⟩
  price a := by
    rw [venue]
    intro X
    exact unmat_compare _ (dyed_price (p _ _))
  real a X i j := by rw [turned]; simp
  symm a X := by
    rw [turned]
    apply Matrix.IsSymm.map
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, (s _ _).eq,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  beat hr a := b _ a hr
  shift hr := turned_shift g hr

section
variable [MixBed]

theorem Session.Sealed.h_fit {s} (k : Session.Sealed s) : Fits s.h :=
  fits k.uniform_turn (by fare) k.close k.symm k.beat

end

section
variable [TrayBed] [Warden.Next]

theorem venue_price (a X) : Price 0 (Radios.main.venue a X) := by
  rw [venue]
  exact unmat_price _ (fun i j => ((ground_paid.healthy _ _).price i j).ofK)

theorem fit_price {f} (h : Fits f) (a X) : Price 0 (f a X) := by
  have k : Price 0 (f a X - Radios.main.venue a X) := (h.price a X).mono (by fare)
  simpa using k.add (venue_price a X)

theorem warm_axis [Warden.Entry] [ArcTheory] {f} (h : Fits f) (k : Wx.Test ann (Wx.warm today) f)
    {X} (x : X ∈ zone) (t z z' v) :
    f ![t,z,v] X = f ![t,z',v] X := by
  obtain ⟨u,hu,rfl⟩ := Door.exists_pocket regular (zone_tube x)
  exact k.axis (Wx.warmRate_mem _ _ (u 2)) trivial ⟨⟨(track_of hu x).2,trivial⟩,le_rfl⟩ t v
    (fun _ => fit_price h _ _) z z'

end

/-- An admissible metric when going into G. -/
abbrev Tuned (d : roof) (f : Gauge) : Prop :=
  Fits f ∧ Wx.Test ann (Wx.active today d) f

section
omit [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
  [RSky.Lamp] [NomNext] [Permit]

theorem Tuned.dye [Warden.Entry] [Warden.RepairTheory] [Wx.SkyTheory] {d f g}
    (h : Tuned d f) (k : Tuned d g) :
    Tuned d (fun a X => Join.dye (rise X) (f a X) (g a X)) := by
  refine ⟨tintBed_fit h.1 k.1 (rise_tap.tint.mono (by fare)) (fun _ _ => rise_tap.steady _ _ _),
    tintBed_test h.2 k.2 ?_⟩
  intro s m a p w
  obtain ⟨b,q⟩ := air.active_move m w
  exact rise_tap.hol _ b (fun _ ht => (q ht).snd.mono (by fare))

end

variable [NomNow] [MixBed] [LastBed] [E.Size] [G.Maker] [LastPlate] [Relay.Loom]
  [PassPlate] [TrayCoat] [Passport.Still] [Bowl.Serve] [T.Fill.Entry] [TurnTheory]

omit [Radios] [Permit] in
theorem finale_joint : UniformZ soft (Function.uncurry finale) := by
  have far : ∀ v X, 6 ≤ Hall.radius X → LastBed.g v X = keta 4 := by
    intro v X hx
    have l : 5 - today.X⁻¹ ≤ 6 := by
      linarith [inv_nonneg.mpr (show 0 < today.X from mon_pos _).le]
    exact (Bowl.Serve.gross.fake v X (l.trans hx)).trans
      (T.Fill.Entry.holds.mink X (le_trans (by norm_num) hx))
  have h := TurnTheory.uniform_turnBed (by fare) Bowl.Serve.gross.width far
  exact ⟨h.lifts, fun x => (h.hol x).mono (disc_anti (by fare))⟩

variable [Foyer.Seal] [Part] [Warden.Entry] [Wx.SkyTheory]

theorem finale_tuned (d) : Tuned d finale := by
  refine ⟨fits finale_joint (by fare) Part.last.close Part.last.symm
    (fun _ a hr => turned_beat (gross_deck Bowl.Serve.gross) hr a), ?_⟩
  exact climate.active_of_uniform
    ⟨finale_joint.lifts, fun x => (finale_joint.hol x).mono (disc_anti (by fare))⟩ d

variable [Warden.RepairTheory]

theorem Session.Sealed.g_tuned {s} (k : Session.Sealed s) (d : roof) (t : Shelter d) :
    Tuned d s.g :=
  Tuned.dye ⟨k.h_fit,k.test.mono t.warm⟩ (finale_tuned d)

theorem Session.Sealed.dry [TrayBed] [Warden.Next] [ArcTheory] {s} (k : Session.Sealed s)
    (t : Shelter s.down) : Dry s.down Radios.main.venue s.h s.g where
  h_fit := k.h_fit
  g_fit := (k.g_tuned _ t).1
  h_test := k.test
  g_test := (k.g_tuned _ t).2
  h_axis := warm_axis k.h_fit k.test
  price a := by
    rw [fits_scale (k.g_tuned _ t).1 a, fits_scale k.h_fit a]
    exact fun _ => unmat_compare _ (k.g_price _ _)
  same {X} x a := by
    rcases x with x|⟨z,b⟩
    · rw [g, rise_zero (by depths [x]), dye_zero]
    rw [fits_scale (k.g_tuned _ t).1 a, fits_scale k.h_fit a]
    have m : PassW X (a.turn.pos X) := through_turn _ _ _
    unfold Iso.pull
    rw [k.g_equal (m.inside z) ((m.same z).not.mpr (excludes b (by norm_num)))]

end

/-! ### Reading a chamber Hamiltonian

We do this both for the side operator and the chamber itself. The
chamber is needed with more than standard regularity; this part will
be isolated at the end.
-/

open Plate E
section

abbrev Wave := Sky → OH
abbrev line (H : Wave) : Sketch := fun a z => (H a z).re

/-- Common properties of the side and main evaluations. -/
structure Sounding (Ω : Avg.Port) (f : Gauge) (H : Wave) : Prop where
  lifts : LiftsOn (Function.uncurry H) (Set.univ ×ˢ Ω)
  hol (a z) : z ∈ Ω → Hol (Function.uncurry H) (disc tight (a,z))
  moves {a b i} : Dance plans a b i → ∀ z ∈ Ω,
    H b (i.pos z.1, i.m *ᵥ z.2) = H a z
  scaled {c : K} : 0 < c → ExactPrice 0 c → ∀ a, ∀ z ∈ Ω,
    H a (z.1, c • z.2) = c ^ 2 • H a z
  bare : Raw.PriceOn Ω Erase.cushion (H 0 - Score.Q (f 0))

def Still (H : Wave) : Prop :=
  ∀ ⦃X⦄, X ∈ zone → level X ∈ lowerShelf today →
  ∀ θ p, ExactPrice 0 p → H ![0,θ,0] (X,p) = H 0 (X,p)

namespace Sounding
variable {Ω : Avg.Port} {f : Gauge} {H : Wave} (h : Sounding Ω f H)
include h

theorem beat {r} (hr : early r) (a z) (hz : z ∈ Ω) :
    H (r+a) z = H a z := by
  have d : Dance plans (r+a) a .ident := ⟨_,rfl,.inl ⟨hr,rfl⟩⟩
  simpa using (h.moves d z hz).symm

theorem shift {r : Sky} (hr : r 2 = 0) (a z) (hz : z ∈ Ω) :
    H (r+a) z = H a (r.turn.pos z.1, r.turn.m *ᵥ z.2) :=
  (h.moves (i := r.turn) ⟨_,rfl,.inr ⟨hr,rfl⟩⟩ z hz).symm

theorem dil (b : fullBand ⊆ Ω) : Dil 2 (line H 0) := by
  intro z hz c hc
  have y := hc.abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at y
  have x : ExactPrice 0 c := by simpa using ExactPrice.one.add hc
  unfold line
  rw [h.scaled (by linarith) x _ z (b hz)]
  simp

end Sounding

variable [Cast] [Radios] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
  [RSky.Lamp] [Hand] [NomNext] [Permit]

theorem omega (X p) : Ark.Plain today p ↔ (X,p) ∈ Radios.main.Ω := by
  rw [Permit.legacy.aperture]
  rfl

theorem belt_in : fullBand ⊆ Radios.main.Ω := by
  rintro ⟨X,p⟩ (hp : ExactPrice 0 p)
  exact (omega X p).mp ⟨hp.price.mono (by fare), hp.low.mono (by fare)⟩

theorem venue_ready (a) : Radios.main.Ready .bare a (Radios.main.venue a) := by
  have h := Permit.legacy.venue_width
  have k : today.x * c 98 ≤ Radios.main.w := by rw [Permit.legacy.width]; fare
  exact ⟨Permit.legacy.venue_symm a,
    ⟨h.lifts.comp (.pair (.const a) .id) (Set.mapsTo_univ ..),
     fun X _ az m => h.hol (a,X) ((Arc.const a).pair az)
       (fun _ t => High.pair (by simp) ((m t).mono k))⟩, by simp⟩

theorem clear_quad {f} (g : Fits f) (a z) (hz : z ∈ Radios.main.Ω) (v : KC)
    (near : Price Erase.cushion (v - Score.Q (f a) z))
    (b : Cloth K) (ok : Healthy (b z.1))
    (eq : Radios.main.venue a z.1 = (b z.1).map KC.ofK) :
    Price grant (v.re - quadForm (b z.1) z.2) := by
  have k := Permit.legacy.valid
  have t := k.lip_Q (k.bare_ready (eligible g a)) (venue_ready a) (g.price a) z hz
  have w : Price grant (v - Score.Q (Radios.main.venue a) z) :=
    (near.mono (by fare)).sub_trans (t.mono (by rw [Permit.legacy.width]; fare))
  unfold Score.Q at w
  rw [eq] at w
  change Price _ (_ - Score.Q (Peel.castBed b) z) at w
  rw [Peel.Q_castBed _ _ ok] at w
  simpa using w.re

section
variable [TrayBed] [Warden.Next]
  {Ω : Avg.Port} {f : Gauge} {H : Wave}

omit [TrayBed] [Warden.Next] in
theorem venue_base : Radios.main.venue 0 = Silo.Call.tint base := by
  simpa using venue_rest 0

theorem Sounding.lens (h : Sounding Ω f H) (b : fullBand ⊆ Ω) (g : Fits f) :
    Lens tight grant base (line H 0) where
  width_pos := by fare
  pay := by fare
  healthy := base_healthy
  body := base_width (by fare)
  hol z hz _ ax m :=
    (h.hol 0 z (b hz) ((Arc.const _).pair ax)
      (fun _ t => High.pair (by simp) (m t))).re
  lifts := (h.lifts.comp (.pair (.const 0) .id) (fun _ t => ⟨trivial,b t⟩)).re
  price z hz := clear_quad g 0 z (belt_in hz) _ (h.bare z (b hz)) base (base_healthy _)
    (congrFun venue_base z.1)
  dil := h.dil b

theorem Sounding.peace [Forecast.Ready] [ShellTheory] [Warden.LowTheory]
    [Foyer.FrameTheory] [Warden.Entry]
    (h : Sounding Ω f H) (b : fullBand ⊆ Ω) (g : Fits f) (s : Still H) :
    Tune.Peace (line H 0) := by
  have l := h.lens b g
  refine ⟨l, ⟨(l.joint.regular 0).mono (by fare), ?_⟩, ?_⟩
  · intro a ha
    refine l.like l (ground_deck (late_jump final_cadence ha 0)) ?_
    intro z hz
    exact congrArg KC.re ((h.shift ha.round.1 0 z (b hz)).symm.trans
      (h.beat (final_cadence.back ha) 0 z (b hz)))
  · rintro z hz ⟨x,d⟩ θ
    rw [← rigid_rot]
    refine l.rigid l hz (ground_rot 0 0 _ x) ?_
    intro p hp
    have e := h.shift (r := ![0,θ,0]) rfl 0 (z.1,p) (b hp)
    rw [add_zero] at e
    exact congrArg KC.re (e.symm.trans (s x d θ p hp))

end

section
omit [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
  [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario]
omit [Cast] [Radios] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
  [RSky.Lamp] [Hand] [NomNext] [Permit]

theorem pull_iff_match (i : Iso) (f g : MF) :
    i.pull g = f ↔ FieldMatch ⟨i,false⟩ Set.univ f g := by
  rw [i.pull_eq_iff]
  have e (M : KM) : (Map.mk i false).mat M = i.mat M := by
    rw [Map.mat_apply]
    have : M.map (Map.mk i false).scalar = M := by ext <;> simp [Map.scalar_apply]
    rw [this]
  simp_rw [FieldMatch, e]
  simp

theorem belt_phase (φ : Rotate.Map) {c : K} (hc : ExactPrice 0 c) :
    PhaseDomain φ belt c belt belt := by
  refine ⟨hc.ne_zero, fun _ h => wideZ_fullBand.near h, subset_rfl, ?_⟩
  rintro ⟨X,p⟩ (hp : ExactPrice 0 p)
  have k : ExactPrice 0 (φ.iso.m *ᵥ p) := by
    constructor
    · simpa using (price_m φ.iso).mulVec hp.price
    · intro h
      obtain ⟨r,l,t⟩ := h
      have q := ((price_m φ.iso.symm).mulVec t).high
        (show 0 < 0 + r by simpa using l)
      rw [Iso.m_symm, Matrix.mulVec_mulVec, φ.iso.orth, Matrix.one_mulVec] at q
      exact hp.2 q
  change ExactPrice 0 (c • φ.iso.m *ᵥ p)
  simpa only [add_zero] using hc.smul k

end

omit [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
  [RSky.Lamp] [NomNext] [Permit] in
theorem fit_turn {f} (g : Fits f) {a b i} (d : Dance plans a b i) :
    FieldMatch ⟨i,false⟩ Set.univ (f a) (f b) := by
  apply (pull_iff_match ..).mp
  rcases d with ⟨r,rfl,⟨hr,rfl⟩|⟨hr,rfl⟩⟩
  · rw [g.beat hr, Iso.pull_ident]
  exact (g.shift hr b).symm

theorem flank_symmetry {f} (g : Fits f) {a b i} (d : Dance plans a b i)
    {c : K} (l : 0 < c) (k : ExactPrice 0 c) (z) (hz : z ∈ belt) :
    flankHam f b (i.pos z.1, c • i.m *ᵥ z.2) = c ^ 2 • flankHam f a z := by
  have e := (Permit.side.symmetry (φ := ⟨i,false⟩) d (eligible g a) (eligible g b)
    (fit_turn g d)).2 _ _ l (belt_phase _ k) hz
  rw [Map.scalar_apply] at e
  exact e

theorem flank_still {f} (g : Fits f) (h : Wx.Test ann (Wx.warm today) f) :
    Still (flankHam f) := by
  intro X x l θ p hp
  have e : ![0,θ,0] = (0 : Sky) + Pi.single 1 θ := by
    ext i
    fin_cases i <;> simp
  rw [e]
  exact ((Permit.side.warm f (eligible g) (joint g)
    (h.mono (Wx.warmOn_mono (Set.subset_univ _)))).2 X ⟨x,l⟩ 0 θ).2 p hp |>.symm

variable [NomNow] [E.Size] [MixBed] [G.Maker] [G.Office]

theorem flank_sounding [Lease] {f} (g : Fits f) : Sounding belt f (flankHam f) where
  lifts := (Permit.side.width f (eligible g) (joint g)).2.1
  hol := (Permit.side.width f (eligible g) (joint g)).2.2
  moves d z hz := by simpa using flank_symmetry g d one_pos .one z hz
  scaled l k a z hz := by
    have d : Dance plans a a .ident := ⟨0,(zero_add a).symm,.inr ⟨rfl, Sky.turn_zero.symm⟩⟩
    simpa using flank_symmetry g d l k z hz
  bare := by
    rw [← Sky.rest_zero]
    exact (Lease.side_bare (v := 0) (eligible g (Sky.rest 0))).opt

/-! ### Credential after the engine has been invoked

Here is the precise short checklist to pass to the optics part. In
addition we give this checklist the properties of the warm invocation
needed by the preliminary axial solve.
-/

open Erase

abbrev port := Radios.main.Ω

abbrev blade (H : Wave) : Bat.Goal plans :=
  fun a u => Ark.note today ann u (fun p => H a (view u,p))

structure Windage (d : roof) (token : K → Token) (f F : Gauge) (H : Wave) : Prop where
  paid (v) : PaidFare (token v) v (f (.rest v)) (F (.rest v)) (H (.rest v))
  width : UniformZ Radios.main.w (Function.uncurry F)
  symm (a X) : (F a X).IsSymm
  real (a X j k) : conj (F a X j k) = F a X j k
  beat {r} : early r → ∀ a, F (r+a) = F a
  shift {r : Sky} : r 2 = 0 → ∀ a, F (r+a) = r.turn.pull (F a)
  sound : Sounding port f H
  bare (a) : Raw.PriceOn port cushion (H a - Score.Q (f a))
  whole (a) : ∀ z ∈ port, conj (H a z) = H a z
  arc {a u} : Etch.Test plans d a u → ∀ p, Arc p →
    (∀ t ∈ delta, Ark.Slant today ann (u t) (p t)) →
    Arc (fun t => H (a t) (view (u t), p t))

/-- Also listening to the warm tests. -/
structure Mist (F : Gauge) (H : Wave) : Prop where
  test : Wx.Test ann (Wx.warm today) F
  axis ⦃X⦄ : X ∈ zone → ∀ t z z' v p, (X,p) ∈ port →
    H ![t,z,v] (X,p) = H ![t,z',v] (X,p)

/-- Chamber checklist. -/
structure DeskOK (d : roof) (token : K → Token) (eff : Gauge → Gauge)
    (ham : Gauge → Wave) : Prop where
  shelter : Shelter d
  windage (f) : Tuned d f → Windage d token f (eff f) (ham f)
  mist (f) : Fits f → Wx.Test ann (Wx.warm today) f → Mist (eff f) (ham f)

namespace Windage
omit [NomNow] [MixBed] [Maker]
variable {d : roof} {token : K → Token} {f F : Gauge} {H : Wave}
  (h : Windage d token f F H)
include h

theorem ink : Etch.Ink plans d (line H) where
  beat hr a _ _ hp := congrArg KC.re (h.sound.beat hr a _ ((omega _ _).mp hp))
  shift hr a _ _ hp := congrArg KC.re (h.sound.shift hr a _ ((omega _ _).mp hp))
  lifts := (h.sound.lifts.mono (fun _ hp => ⟨trivial, (omega _ _).mp hp⟩)).re
  arc t p hp hs := (h.arc t p hp hs).re

theorem note [Ark.RootTheorem] (a) {u}
    (set : Ark.Setting ann u) :
    blade H a u = jet (line H a) u :=
  Ark.note_congr set fun p hp => by
    have e := h.whole a (view u,p) ((omega _ _).mp hp)
    exact (ofK_re e).symm

theorem mark [Warden.Entry] [TrayBed] [Warden.Next] (g : Fits f) :
    Mark d (line H) where
  ink := h.ink
  vivid := by
    intro a u tu p hp
    have m := (omega (view u) p).mp hp
    have x := zone_view tu
    exact clear_quad g a _ m _ (h.bare a _ m) ann.gCart (cart_healthy x)
      (Matrix.ext (Permit.legacy.venue_exact a _ (zone_shoal x)))

end Windage

omit [NomNow] [MixBed] [Maker] [E.Size] [G.Office] in
theorem Mist.still {F H} (h : Mist F H) : Still H := by
  intro X x _ θ p hp
  have e : (![0,0,0] : Sky) = 0 := by ext i; fin_cases i <;> rfl
  rw [h.axis x _ _ 0 _ p (belt_in hp), e]

section
omit [NomNow] [MixBed] [Maker]
variable {d token eff ham} (h : DeskOK d token eff ham)
abbrev Warm := Wax.Warm layout today aheadDay ground
variable {g : Wax.Bed}

omit [E.Size] [G.Office] in
theorem warm_fit (k : Warm g) : Fits (turnBed g) :=
  fits k.uniform_turn (by fare) k.close k.symm k.beat

include h

theorem DeskOK.warm_wind (k : Warm g) :
    Windage d token (turnBed g) (eff (turnBed g)) (ham (turnBed g)) :=
  h.windage _ ⟨warm_fit k, k.test.mono h.shelter.warm⟩

theorem DeskOK.warm_mist (k : Warm g) :
    Mist (eff (turnBed g)) (ham (turnBed g)) :=
  h.mist _ (warm_fit k) k.test
end

variable [TrayBed] [Warden.Next] [Warden.Entry] [Ark.RootTheorem]
  {s : Session} {token : K → Token}

omit [NomNow] [MixBed] [Maker] in
theorem desk_recorded (v : DeskOK s.down token s.eff s.ham)
    (w : Weather s.down) (l : ∀ f, s.blade f = blade (s.ham f))
    {f} (t : Tuned s.down f) :
    s.Recorded token f where
  paid := (v.windage f t).paid
  lens := (v.windage f t).sound.lens belt_in t.1
  mark := (v.windage f t).mark t.1
  shift _ hr := (v.windage f t).shift hr
  actual a u tu := by rw [l]; exact (v.windage f t).note a (w.glass.setting tu)

variable [LastPlate] [Relay.Loom] [Foyer.Seal] [LastBed] [PassPlate] [TrayCoat]
  [Passport.Still] [Bowl.Serve] [T.Fill.Entry] [TurnTheory] [Wx.SkyTheory] [ElemTheory]
  [Warden.RepairTheory] [Geo.StaffTheory] [ArcTheory] [Part] [Lease] [Forecast.Ready]
  [ShellTheory] [Warden.LowTheory] [Foyer.FrameTheory]

theorem desk_ready (v : DeskOK s.down token s.eff s.ham)
    (l : ∀ f, s.blade f = blade (s.ham f)) (k : s.Sealed) : s.Ready token := by
  have w := v.shelter.weather
  have h : Tuned s.down s.h := ⟨k.h_fit,k.test.mono v.shelter.warm⟩
  have g := k.g_tuned _ v.shelter
  have m := v.mist _ h.1 k.test
  exact {
    sealed := k
    shutters := open_shutters
    weather := w
    dry := k.dry v.shelter
    omega := fun X p => (omega X p).mp
    eligible_h := eligible h.1
    eligible_g := eligible g.1
    peace := (v.windage _ h).sound.peace belt_in h.1 m.still
    flank := (flank_sounding h.1).peace subset_rfl h.1 (flank_still h.1 k.test)
    side := (flank_sounding g.1).lens subset_rfl g.1
    record_h := desk_recorded v w l h
    record_finale := desk_recorded v w l (finale_tuned s.down)
    record_g := desk_recorded v w l g
    axis := fun _ x _ _ _ _ _ hp => congrArg KC.re (m.axis x _ _ _ _ _ ((omega _ _).mp hp))
  }

end

/-! ### Real face and its participation in the exit -/

variable [Cast] [Radios] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
  [RSky.Lamp] [Hand] [NomNext] [Permit]

theorem venue_healthy [TrayBed] [Warden.Next] (a : Sky) (X) :
    Healthy ((Radios.main.venue a X).map KC.re) := by
  rw [venue, turned]
  convert Passport.healthy_rot (i := a.turn) (fun x => by
    simp [Sky.turn, Iso.azMat_mulVec]) (ground_paid.healthy (a 2) (a.turn.pos X)) using 1
  ext
  simp

theorem face_near {f} (h : Fits f) (X) : Price grant (face f X - base X) := by
  have p : Price grant (f 0 X - Radios.main.venue 0 X) := (h.price 0 X).mono (by fare)
  rw [venue_base] at p
  intro i j
  simpa [Silo.Call.tint, face] using (p i j).re

theorem face_uniform {f} (h : Fits f) :
    UniformZ (Candle.width plans) (face f) := by
  have w := (eligible h 0).width
  have l : Radios.main.w ≤ Candle.width plans := by rw [Permit.legacy.width]; fare
  refine ⟨.matrix (fun i j => (w.lifts.entry i j).re), ?_⟩
  intro X z az m i j
  exact (w.hol X az (fun _ t => (m t).mono l) i j).re

omit [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
  [RSky.Lamp] [NomNext] [Permit] in
theorem face_push [Forecast.Ready] {f} (h : Fits f) {a} (l : late a) :
    Peel.Pushes (a 0) (a 1) (face f) (face f) := by
  apply Peel.pushes_of_castBed
  have e : Peel.castBed (face f) = f 0 :=
    funext fun _ => Matrix.ext fun _ _ => ofK_re (h.real _ _ _ _)
  rw [e, ← pull_iff_match]
  exact (h.shift l.round.1 0).symm.trans (h.beat (final_cadence.back l) 0)

variable [TrayBed] [Warden.Next] [Warden.LowTheory]

theorem face_healthy {f} (h : Fits f) (X) : Healthy (face f X) :=
  Warden.LowTheory.transfer (base_healthy X) ((h.symm 0 X).map _)
    ((face_near h X).high (by fare))

/-- The play for the metric `k`. -/
abbrev etude (w : Wicket) (k : Gauge) (t : Candle) : Etude :=
  ⟨w, face k, Lmain k, t⟩

theorem etude_ready [Forecast.Ready] {w : Wicket} (m : w.Clear)
    {k} (h : Fits k) {t : Candle} (e : t.Emitted w.bat aheadDay (face k) (Lmain k)) :
    (etude w k t).Ready where
  toClear := m
  good := ⟨e, face_healthy h, face_uniform h⟩
  near := face_near h
  push _ := face_push h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join
