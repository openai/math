module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Raid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterFree
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterCalibration

/-!
# Qualifying the annual packets

Here we complete the packet service of `Crown` by validating a license.
See `Factory` there for combining insertions.

* Colors. Bandwidths decrease to faster packets, so the earlier
  packets ask for operations with bandwidth low enough.
* Clearances. Some fees are allowed to be spent many times, throughout
  the ticket budget; others are gigantic within their own pen but still
  cheap enough to leave clearance to insert faster packets later.
* The licensed angular aperture supplies Ether membership and coverage
  as needed for `Aura`.
* These checks give full equipment eligibility. We can use the pen
  engine as is, including its bonus.

This uses the choices made in the economy and geometry design. All of
this concerns ADS breact and the ordinary pens of bchirp.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false

open Pen Counter ZoomCalc

variable [Request] [Design] [Forecast]
variable {p : Plan} {σ β ρ : Type}

/-- Between pens the bandwidth drops by at least the fee. -/
theorem earlier {t : Toll} {y : Year} {u : ℝ} (h : t.Valid y u)
    [Zoom] (e : Terrain p β ρ) {j : p.Leaf} {c : p.tune.Color}
    (hc : c.packet < j.seat.packet) :
    0 ≤ (e.palette t c).band ∧ (e.palette t c).band + t.fee ≤ j.band t := by
  cases c using p.colorCases with
  | pen i b =>
    have lt := Plan.Leaf.packet_mono.lt_iff_lt.mp hc
    rw [Terrain.palette_pen]
    refine ⟨h.fee_nonneg.trans (i.band_range h).1, ?_⟩
    change i.band t + _ ≤ _
    unfold Plan.Leaf.band
    rcases (Plan.Leaf.stand_le lt.le).eq_or_lt with he | hs
    · have hc' := (Plan.Leaf.lt_iff_cell he).mp lt
      rw [he]
      cases j.stand
      · exact h.fast_step hc'
      · exact h.slow_step hc'
    · obtain ⟨hi, hj⟩ := Stand.lt_iff.mp hs
      rw [hi, hj]
      exact (h.fast_guest _).trans
        ((le_add_of_nonneg_right h.fee_nonneg).trans (h.guest_slow _))
  | guest i =>
    rw [Terrain.palette_guest]
    refine ⟨h.guest_nonneg, ?_⟩
    unfold Plan.Leaf.band
    rw [Plan.Leaf.guest_lt_iff.mp hc]
    exact h.guest_slow _

theorem clearance {m : Counter.Meter} (h : p.Good m)
    {i j : p.Leaf} (lt : i < j) (r s : ℕ) :
    (j.key m.m).w s ≤ (i.key m.m).w r := by
  change (j.stand.year m.m).pen _ _ ≤ (i.stand.year m.m).pen _ _
  rcases (Plan.Leaf.stand_le lt.le).eq_or_lt with he | hs
  · rw [he]
    exact (Year.page_lt _ (Year.pen_anti <| (Plan.Leaf.lt_iff_cell he).mp lt) ..).le
  · obtain ⟨hi, hj⟩ := Stand.lt_iff.mp hs
    rw [hi, hj]
    exact (h.long (hi ▸ i.occupied) (hj ▸ j.occupied)).separates ..

variable [Zoom]

namespace Agency.Licensed

variable [Finite σ] {a : Agency p σ β ρ} (h : a.Licensed)
include h

theorem entry (i : p.Leaf) : a.t.charge ≤ (i.key a.m).w 0 :=
  h.meter.ok.charge_shelf (i.here _) ..

theorem room_fee (i : p.Leaf) : (i.key a.m).w 999000 ≤ a.meter.w :=
  h.meter.ok.shelf_w (i.here _) ..

theorem ok : a.board.OK := by
  have ch : a.t.charge ≤ a.meter.w / 100 := calc
    _ ≤ a.wA / 1000 := (le_div_iff₀' (by norm_num)).mpr h.aperture.charge
    _ ≤ _ := by linarith only [h.aperture.budget, a.meter.w_pos]
  have wb := h.aperture.budget.trans a.meter.w_le
  have gain : a.meter.gain ≤ a.meter.w := h.meter.ok.gain_charge.trans
    (ch.trans (div_le_self a.meter.w_pos.le (by norm_num)))
  refine ⟨?_, h.toBasic.counts⟩
  exact {
    down := h.down
    pos := h.meter.ok.gain_pos
    le_w := gain
    le_ow := gain.trans a.meter.w_le
    lambda _ := h.lambda.mono (neg_nonpos.mpr a.meter.w_pos.le)
    fluid := h.aperture.bandwidth.fluid
    covers := (h.aperture.bandwidth.mono wb).covers
    wide b _ hz := (disc_anti wb).trans (h.aperture.ports.wide b _ hz)
    momentum b _ hz := (h.aperture.ports.price b _ hz).mono (neg_le_neg
      (ch.trans (div_le_div_of_nonneg_right a.meter.w_le (by norm_num)))) }

variable [Press]

theorem aligned (i : p.Leaf) :
    Aligned (i.key a.m) (a.terrain.gear a.m a.t i)
      ((a.terrain.leaflet i).mill (i.menu a.m) i.cell) where
  valid := (h.firm.soil i).valid
  fine := (h.firm.leaflet i).fine ..
  ratio := rfl
  entry := h.entry i
  pitch := rfl
  stitch := rfl

/-- Books can use terrain either with guards or with guards freed.
We will check preparedness in both cases at once. -/
theorem assemble (i : p.Leaf) (b : β) (r : Bool) :
    Prepared (i.key a.m) (a.terrain.gear a.m a.t i)
      ((a.terrain.leaflet i).mill (i.menu a.m) i.cell)
      (fun v => ((a.terrain.relax r).stage (b,v) i).snap (i.menu a.m) i.cell)
      (fun v => (a.terrain.soil i).mast (b,v)) :=
  have soil := (h.firm.relax h.one r).soil i
  { good := ⟨soil.stave b, soil.mast b⟩
    aligned := h.aligned i
    mill _ := rfl }

/-! ### Commission for each leaf -/

theorem commission (f book) (i : p.Leaf) :
    (a.rig f i).Commission (a.setup book i) a.board := by
  have t := h.meter.ok.toll
  obtain ⟨hl,hu⟩ := i.band_range t
  have iw := (le_add_of_nonneg_right t.fee_nonneg).trans hu
  have fir := h.firm.relax h.one a.relax
  refine {
    nonneg := sub_nonneg.mpr hl
    band := (sub_add_cancel _ _).le
    entry := iw.trans (t.wide_le.trans (h.entry i))
    base := ?_
    cap := h.meter.ok.offset (h.meter.mass ⊤)
    stocked := (fir.soil i).stocked
    edges := ?_
    installed := ?_
    earlier := ?_ }
  · exact (add_sub_cancel _ _).le.trans (iw.trans t.wide_le_u)
  · exact fun e => congrArg DSL.Palette.edges (a.palette_pen f book i e)
  · intro e
    refine ⟨_, hu, ?_⟩
    rw [← a.palette_pen]
    exact (fir.anchor _).installed'
  · intro c op hc ho
    obtain ⟨hn,he⟩ := earlier t a.land (j := i) hc
    have cw := (le_add_of_nonneg_right t.fee_nonneg).trans (he.trans iw)
    refine ⟨a.palette c, ?_, ho⟩
    have fc := fir.anchor c
    exact {
      quality := ⟨_, _, _, h.entry i, h.entry i, (t.fee_max.trans t.η_le).trans (h.entry i),
        fc.quality' hn⟩
      band := le_sub_iff_add_le.mpr he
      installed := ⟨_, cw, fc.installed'⟩
      against := ⟨_, cw, fir.against i c hc⟩ }

/-- Full checks up to priority and optical verification. -/
theorem sound {f book} (i : p.Leaf) (hf : a.Allows f) (hb : a.Booked book) :
    (a.rig f i).Sound (a.setup book i) a.board where
  aligned := h.aligned i
  mill _ := rfl
  good b := (h.assemble i b a.relax).good
  commission := h.commission f book i
  injective := h.stamps.pen i
  tests hd := (leaves_le_size (h.stamps.pen i) _).trans <|
    (h.depth _ hd).trans (h.meter.ok.mileage.tests (i.here _))
  count {d} _ e := ((a.stamps.count_pen d i e).trans (a.stamps.waves_eq d i)).ge
  wave c hd hc := hb.wave i c hc hd
  air := hb.air _
  frugal := h.frugal
  missing := h.missing i
  veiled := hf i

variable [FocusTheory] [Finite ρ]

theorem illum (i : p.Leaf) (r : Bool) (b : Score.Cases β ρ) :
    (((a.terrain.relax r).stage b i).snap (i.menu a.m) i.cell).Illum (i.key a.m) (a.Ω b) :=
  have hp := h.assemble i b.1 r
  ⟨_, FocusTheory.illum hp.good hp.aligned hp.mill (h.aperture.deserves.relax r i b.1) b.2 _
    (fun _ hz => (h.aperture.ports.price b _ hz).mono (neg_le_neg (h.entry i)))
    (h.aperture.ports.low b)⟩

theorem aura (f : a.Drapes) (i : p.Leaf) :
    Aura (i.key a.m) (a.rig f i).snap a.ether a.Ω :=
  have br : a.wA ≤ (i.key a.m).w 10 :=
    (h.aperture.entry i).trans ((i.key a.m).mono (by decide))
  { illum b := h.illum i a.relax b
    wide b _ hz := (disc_anti br).trans (h.aperture.ports.wide b _ hz)
    covers := (h.aperture.bandwidth.mono br).covers
    χH := h.aperture.χ i (some true)
    χT := h.aperture.χ i none
    ih e := h.aperture.recip i (some e)
    it := h.aperture.recip i none }

theorem eligible {f book} (i : p.Leaf) (hf : a.Allows f) (hb : a.Booked book) :
    (a.rig f i).Eligible (a.setup book i) a.board where
  sound := h.sound i hf hb
  w := h.room_fee i
  ow := (h.room_fee i).trans a.meter.w_le
  gain := h.meter.ok.gain_charge.trans (h.entry i)
  lambda _ := h.lambda.mono (neg_nonpos.mpr
    (h.meter.ok.gain_pos.le.trans (h.meter.ok.gain_charge.trans (h.entry i))))
  aura := h.aura f i

variable [Chief] [Pen.Theory] [HullTheory]

theorem approval : a.Approved :=
  have sta (i) (b) : Static (i.key a.m) (a.snap i b) ((a.snap i b).device (i.key a.m)) :=
    Pen.Theory.static ((h.assemble i b.1 false).ready b.2)
  { licensed := h
    ok := h.ok
    order := a.meter.w_le
    last hg := hg.at_last a.meter.w_le
    room i := ⟨h.room_fee i, Or.inl ((h.room_fee i).trans a.meter.w_le)⟩
    pair lt := Or.inl (clearance h.meter lt ..)
    engine i hf hb := (h.eligible i hf hb).engine
    bound := (h.toBasic.credible sta).bound
    prepared i b := h.assemble i b false
    illum i b := h.illum i false b
    static := sta
    eligible := h.eligible }

end Agency.Licensed

public section
omit [Zoom] in
theorem licensedTheory [Press] [Chief] [Pen.Theory] [FocusTheory] [HullTheory] : Theory where
  approved h := h.approval

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Crown.licensedTheory
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
