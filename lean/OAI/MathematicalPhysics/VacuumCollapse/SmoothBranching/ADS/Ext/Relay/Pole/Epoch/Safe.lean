module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch.PairProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Boiler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.EpochMill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch.Coast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.GreenIris

/-!
# Polar scanner and wax assays

Relay polar layer. This is the final assembly for the era of
polar beams. See ADS rgeo.

We now work with the actual year configurations; match
them to the company and coast constructions and run
the tests.

* `poleArc`: the scanner gap is automatic on these caps.
* `mill`: receipt for the unary tests (so beam construction
  and lens costs).
* `poleStamp`: sharp width warranty and exposure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Ultra ZoomCalc Stage Silo Stave DSL

variable [Request] [Design] [Forecast] [Block]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista] [T.Bridge.Outlook]
    [Bell] [Geod.RoundTheory] [Grain] [Yard] [PiecerAll] [Dressed]

/-! ## Scanner gap -/

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem Lot.litmus {p : Province} {u : Stagebill} (L : Lot p u) {r : Take}
    (h : Ours u.b r) : Flare.Litmus r 0 where
  hard {v e _} q _ n _ cone := (L.cone h ((L.mug h e v).light_ink q) n cone).elim
  tile {v e _} q _ n _ cone := (L.cone h ((L.mug h e v).flag_ink q) n cone).elim
  duo {v e e' _ _} ne x y pe := by
    have s := L.signed h ((L.mug h e v).light_ink x)
    have s' := L.signed h ((L.mug h e' v).light_ink y)
    exact False.elim (ne (south_eq pe s s'))
  time {v e _} x := by
    have m := L.mug h e v
    rw [h.band]
    exact (by norm_num : (10:K)^100 * (1 / 10^100) ≤ 2).trans (m.time_le (m.light_ink x))

end

variable [Margin] [Rider] [Province.Trust] [Cash] [Cellar]
variable [Warden.DriftTheory] [Warden.LowTheory]

theorem poleArc : Flare.PoleArc where
  ok := by
    intro _ _ _ _ p hp u hu _ r h hr he _
    exact (lot hp hu).litmus (.of_plays h hr he)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Pole.Epoch.poleArc

end

section

open Ultra ZoomCalc Stage Silo Stave DSL

/-! ## Security at one stage -/

section
variable [Zoom]

/-- The trust returned by the boiler gives precisely scene security
in the normalized coordinates. -/
theorem scene_swirl [Request] [Design] [Forecast]
    {B : Bay K} {β u : ℝ} {z} {k : K → Kit K}
    (h : Lode.Temper B β)
    (s : (B.air u).Trust B.ruler (Drizzle.pose (fun v => (k v).fan.guide)) (B.step z)) :
    Swirl (around u z) u (scene B k) where
  hol := h.hol_step_iff.mp s.hol
  moves d := by
    have e := s.fast (h.run_step.mpr d).surge_pace
    have zero (x : V4 K) : Drizzle.shift 0 0 x = x := by
      simp only [Drizzle.shift, AxK.shiftT, add_zero, AxK.rot, K.cos_zero,
        K.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
      ext i
      fin_cases i <;> rfl
    rw [zero] at e
    exact e

theorem zero_mem : (0 : V4 K) ∈ berth := by norm_num [berth]

end

variable [Request] [Design] [Forecast] [Block]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista] [T.Bridge.Outlook]
    [Bell] [Geod.RoundTheory] [Grain] [Yard] [Rider] [Boiler]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem Lot.secure {p : Province} {a : Stagebill} (L : Lot p a) (hp : p.OK) :
    Secure spin (base a) (bill a) a.b where
  toSupplied := L.toSupplied
  margin := L.bill_nn
  low_narrow := L.low_narrow
  low_pole := L.low_pole
  pulse b z :=
    have wet := (Boiler.soaked hp L.event b z.1 _ zero_mem).mono L.w_bill
    (Boiler.water hp L.event b).pulse wet.nonneg wet.bathed L.wide_bill z.2
  pose b z c :=
    have wet := (Boiler.soaked hp L.event b z.1 _ c).mono L.w_bill
    scene_swirl (L.seed b 0).temper ((Boiler.water hp L.event b).shower wet).trust

end

variable [Margin] [Province.Trust] [Cash] [Cellar] [Warden.DriftTheory] [Warden.LowTheory]
variable [PiecerAll] [Dressed] [Geod.Theory]
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem alive [AlmanacTables] [Zoom] [Desk] [Calendar] :
    Role.pole.Live := by
  intro p hp a ha _ hr _ fee
  have L := lot hp ha
  have b := L.booked hr fee
  exact (L.secure hp).solo b.toOurs (b.afford L.silk)

/-- The polar pencil runs; receipt for the unary layer. -/
theorem mill : Mill where
  score := ⟨alive, refresh, plays⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Pole.Epoch.mill

end

open Ultra ZoomCalc Stage Silo Stave DSL Wax

/-! ## Wax addresses -/

section
open scoped KArith
variable [Zoom]

theorem close_of_run {B : Bay K} {β u : ℝ} {z} {e : Heel.Step}
    (h : Lode.Temper B β)
    (g : (B.air u).run B.ruler (B.step z) e) :
    High u (B.normCoord gloss e.2 - B.normCoord gloss (B.step z).2) := by
  change High u ((B.ofStep e).2 - (B.ofStep (B.step z)).2)
  rw [h.ofStep_step]
  exact (mem_disc.mp (h.run_iff.mp g)).snd

variable [Request] [Design] [Forecast]

theorem stamp_hol {B : Bay K} {β u : ℝ} {z} {k : K → Kit K}
    (h : Lode.Temper B β)
    (g : Hol (fun x => (k x.1).pulse x.2) (disc u z)) :
    Hol (fun e => stamp B (k e.1) e.2) ((B.air u).box B.ruler (B.step z)) :=
  g.comp (B.ofStep_hol _) (fun _ => h.run_iff.mp)

variable [Grain]

omit [Request] [Design] [Forecast] in
theorem incl_le {x} (hood : Room.CapStage.hood Zinc.p 0.60 x) :
    Zinc.u x ^ 2 ≤ 37 / 100 := by
  unfold Zinc.u
  rw [div_pow]
  rcases le_total 0 (1 - (Room.Zones.ray x 3)^2) with h | h
  · rw [K.sq_sqrt h]
    have g := hood (37/100) (by norm_num)
    rw [map_div₀, map_ofNat, map_ofNat] at g
    exact g
  · rw [K.sqrt_nonpos h]
    norm_num

variable [Block] [Yard] {β w : ℝ} {y : Brochure} {b : Bool}

/-- Conversion: at the charged lower addresses the
angular safeguard is still in effect. -/
theorem Supplied.reach (s : Supplied β w y) {e}
    (hood : Room.CapStage.hood Zinc.p 0.60 (landed (kit y b) e).2)
    (g : vector (capBay y b) e ∈ berth) :
    Kit.reach (vector (capBay y b) e) ≤ 0.62^2 := by
  have m := s.seed b e.1
  have jump : (kit y b e.1).jump (vector (capBay y b) e)
      = (landed (kit y b) e).2 := by
    rw [Kit.jump, m.coord, vector, m.positive.param_normCoord]
    rfl
  have close := (s.pack b e.1).reach_jump (berth_cabin g)
  rw [jump] at close
  karith [(abs_le.mp close).2, incl_le hood]

variable [Peaks] [PiecerAll] [Zinc.Iron]
variable {i : Seal} {c : Coupon} {μ : K} {d : Bool}

/-- Earned charge: we can claim motion widths for all
targets for the charge. -/
theorem wet (s : Supplied β w y) (supply : Reservoir c)
    (day : c.day d = y)
    (v : Visits i) (earned : i.earned c μ) (hn : 0 ≤ i.T c)
    {e} (g : Target (capBay y b) (kit y b) i c e) :
    Wet y b e.1 (i.T c) (vector (capBay y b) e) := by
  subst y
  rcases v with rfl | rfl | rfl
  · exact (supply.porch earned d b _ _ g.safe).mono hn
  · exact supply.upper (μ := μ) earned d b _ _ g.safe
  · exact supply.lower earned d b _ _ g.safe (s.reach g.charge.2.2.2 g.safe)

end

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [Rider] [Grain]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {g : Ensemble}

omit [Aperture] [Vista] [Bell] [Rider] [Grain] [AlmanacTables] in
theorem day (g : Ensemble) (d : Bool) :
    g.coupon.day d = (g.day d).b := by cases d <;> rfl

omit [Grain] in
theorem reserve [Cash] (hp : p.OK) (hg : g.OK p) :
    Reservation g where
  fund d := ⟨Cash.audit hp (hg.day d), (hg.day d).nonneg⟩
  solo h := hg.solo (by simp [h])
  interlace := by
    cases e : g.pair with
    | false => exact .inl (hg.solo (by simp [e]))
    | true => exact .inr (Cash.move hp hg e).interlace

omit [Rider] in
theorem coast_grid (hg : g.OK p) (d b) {i : Seal} (v : Visits i) :
    i.grid g.coupon Calendar.slow =
      ((capBay (g.day d).b b).air (i.T g.coupon)).grid := by
  have e : (capBay (g.day d).b b).s = g.coupon.y.hall.s := by
    change (g.day d).b.hall.s = g.y.b.hall.s
    rw [(hg.day d).hall, hg.y.hall]
  unfold Bay.air
  rw [e]
  rcases v with rfl | rfl | rfl <;> rfl

end

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Yard] [Boiler] [PiecerAll] [Dressed] [Geod.Theory] [Wardrobe]
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

/-! ## Running a sharp assay -/

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {a : Stagebill} {g : Ensemble} {r : Take} {t : Toll} {b : Bool}

theorem Lot.runway (L : Lot p a) (hp : p.OK)
    (booked : Booked a r t) (cap : t.cap = 0)
    {u : ℝ} (thin : 2 * a.b.slip.fee.wide ≤ u) (cost : u ≤ bill a)
    {e : Heel.Step} (w : Wet a.b b e.1 u (vector (capBay a.b b) e))
    (h : Bright ((r.half b e.1).haze r.short e.2)) :
    Runway spin (base a) ((capBay a.b b).air u) (capBay a.b b).ruler
      (capBay a.b b) (book a.b) (kit a.b b) (pattern a.b.toTicket) (r.half b)
      (r.gear t) e r.short := by
  have T := (L.seed b 0).temper
  have fuel := Boiler.water hp L.event b
  have s := fuel.shower w
  let z := (e.1, vector (capBay a.b b) e)
  have eq : (capBay a.b b).step z = e := T.step_ofStep _
  exact {
    bright := h
    mug := L.mug booked.toOurs b
    till := (booked.afford L.silk).toTill
    cap := cap
    close := by rw [← eq]; exact close_of_run T
    flies := by rw [← eq]; exact s.flies
    trust := by rw [← eq]; exact s.trust
    enough := T.enough (by linarith only [cost, L.spin_bill, L.bill_nn, booked.bulk])
    silk := by rw [← eq]; exact s.silk
    stamp := by rw [← eq]; exact stamp_hol T (fuel.pulse w.nonneg w.bathed thin _)
    solo := L.solo booked (L.secure hp) b }

variable [Peaks] [Zinc.Iron] [Iris]

theorem Lot.coast {d} (L : Lot p (g.day d)) (hp : p.OK) (hg : g.OK p)
    {i} (slot : Slot g d i) (earned : i.earned g.coupon Calendar.slow)
    (booked : Booked (g.day d) r t) (cap : t.cap = 0) (b) :
    let a := g.day d
    let B := capBay a.b b
    Coast spin (base a) (B.air (i.T g.coupon)) B.ruler B (book a.b)
      (kit a.b b) (pattern a.b.toTicket) (r.half b) i g.coupon Calendar.slow
      (Zinc.token .pole color b) d (r.gear t) r.short := by
  dsimp only
  exact {
    mug := L.mug booked.toOurs b
    choice := slot.visits
    grid := coast_grid hg d b slot.visits
    width := slot.lower
    formula := by
      rw [← day]
      intro hi v u
      exact (Iris.frame hp hg).formula i d b v u earned hi
    launch := fun _ target =>
      L.runway hp booked cap slot.thin slot.cost
        (wet L.toSupplied (Boiler.reservoir hp hg) (day g d)
          slot.visits earned slot.nonneg target) }

end

variable [Peaks] [Zinc.Iron] [Iris] [Drizzle.Theory] [Geod.LensTheory]
variable [Margin] [Province.Trust] [Cash] [Cellar] [Warden.DriftTheory] [Warden.LowTheory]

theorem poleStamp : PoleStamp where
  issues := by
    intro _ _ _ _ p g hp hg
    refine { polish := (Iris.frame hp hg).polish, ride := ?_ }
    intro i d r t earned chooses role cap fees _ b
    have slot := (reserve hp hg).slot d (visits chooses) earned
    have L := lot hp (hg.day d)
    have bed := L.booked role fees.pays
    rw [role, bed.color]
    exact ⟨_, (L.coast hp hg slot earned bed cap b).ride⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Pole.Epoch.poleStamp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch
