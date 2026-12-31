module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Mirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Weather
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Extra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterTally
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Preparing a synthetic WKB call

Given terrain and economy we set up an agency and buy the licenses
from the WKB engine. We can reach many probe conditions by cutting
the terminal grammar.

The receipt we write is good for **every** eligible call under those
conditions, as the bed and program vary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open Ultra ZoomCalc Radial Crown Counter

variable [Request] [Design] [Forecast] [Zoom]

namespace Roster

variable {β ρ : Type} (r : Roster)

variable {r} {w : Year}

/-! ## Shelf widths -/

theorem Band.nibble {b : ℝ} (h : r.Band b) (v : r.Valid) :
    16 * r.toll.charge ≤ b :=
  (mul_le_mul_of_nonneg_right (by norm_num : (16:ℝ) ≤ 10000) v.toll.charge_pos.le).trans h.lo

theorem Band.air {b : ℝ} (h : r.Band b) (v : r.Valid) :
    1000 * r.toll.charge ≤ b :=
  (mul_le_mul_of_nonneg_right (by norm_num : (1000:ℝ) ≤ 10000) v.toll.charge_pos.le).trans h.lo

theorem sip_fee (r : Roster) (b : ℝ) : b + sip r.y ≤ b + r.fee := by
  gcongr
  eprice [r.y.pos]

theorem Bills.budget (j : r.Bills w) :
    r.top + r.fee ≤ (r.meter w).w := by
  have h : r.y.x ≤ w.x := j.mileage.x_mono
  change _ ≤ w.x * c 190
  eprice [r.y.pos, h]

theorem Bills.x_leaf (j : r.Bills w) (i : r.plan.Leaf) :
    r.y.x ≤ (i.year (r.meter w).m).x := by
  change _ ≤ (i.stand.year _).x
  cases i.stand
  · exact j.mileage.x_mono
  · exact le_rfl

theorem Bills.shelf (j : r.Bills w) (i : r.plan.Leaf) (n : ℕ) :
    r.top + r.fee ≤ (i.key (r.meter w).m).w n := by
  let y := i.year (r.meter w).m
  have h : r.y.x ≤ y.x := j.x_leaf i
  apply le_trans _ (y.page_gap (Year.aim_lt_pen i.cell) 0 n)
  apply le_trans _ (mul_le_mul_of_nonneg_right (y.width_bounds _ _).1 (by positivity))
  eprice [r.y.pos, h]

theorem Bills.basic {e : Terrain r.plan β ρ} {A}
    (j : r.Bills w) (v : r.Valid) (one : A 1) (firm : e.Firm (r.meter w).m r.toll A) :
    (r.table w e A).Basic where
  meter := j.plan v
  stamps := Stamps.good_badge ..
  down := MI.down_size _
  depth _ hn := hn
  lambda := v.lam.ofK
  one := one
  firm := firm

end Roster

omit [Request] [Design] [Forecast] in
theorem phase_wide : Avg.Wide 0 phase := by
  intro z hz u hu
  have h : High 0 (u.2 - z.2) := High.snd hu
  constructor
  · rw [← sub_add_cancel u.2 z.2]
    exact h.price.add hz.price
  · intro g
    apply hz.low
    rw [← sub_sub_cancel u.2 z.2]
    exact g.sub h

namespace Roster

variable {r : Roster} {w : Year} {β ρ : Type}

theorem Valid.ports (v : r.Valid) :
    Ports (fun _ : Score.Cases β ρ => phase) r.toll.charge (1000 * r.toll.charge) where
  price _ _ h := h.price.mono (neg_nonpos.mpr v.toll.charge_pos.le)
  low _ _ h := h.low.mono v.toll.charge_pos.le
  wide _ _ hx _ hy :=
    phase_wide _ hx (disc_anti (mul_nonneg (by norm_num) v.toll.charge_pos.le) hy)

variable {e : Terrain r.plan β ρ} {A : DSL.Ground β ρ → Prop}

theorem Bills.aperture [Finite ρ] [ArcTheory] [TransferTheory] [FilterTheory]
    (j : r.Bills w) (v : r.Valid) (hd : e.Deserves (r.meter w).m r.toll) :
    Aperture e (r.meter w) (fun _ => phase) (1000 * r.toll.charge) (Pool.ether e.offers) :=
  let top := (v.band_top.air v).trans (le_add_of_nonneg_right r.fee_pos.le)
  { deserves := hd
    charge := le_rfl
    budget := top.trans j.budget
    entry i := top.trans (j.shelf i 0)
    ports := v.ports
    bandwidth := (hd.qualified v.ports le_rfl).bandwidth
    takes _ h := Pool.seed h }

theorem Bills.license [Finite ρ] [ArcTheory] [TransferTheory] [FilterTheory]
    (j : r.Bills w) (v : r.Valid) (one : A 1) (firm : e.Firm (r.meter w).m r.toll A)
    (hd : e.Deserves (r.meter w).m r.toll) :
    (r.table w e A).Licensed where
  toBasic := j.basic v one firm
  aperture := j.aperture v hd
  frugal h := h.elim
  missing _ h := h.elim

theorem Bills.deserves (j : r.Bills w) (v : r.Valid) (h : e.Deserves r.m r.toll) :
    e.Deserves (r.meter w).m r.toll := by
  intro i
  unfold Terrain.gear
  rw [j.leaf v i]
  exact h i

def reader (G : (r.table w e A).Root) : User (r.table w e A) where
  root := G
  book := (r.table w e A).last G 0
  guest h := (r.cells.no_guest h).elim
  tone h := (r.cells.no_tone h).elim

theorem Bills.booking (j : r.Bills w)
    {b : ℝ} (hb : r.Band b) {G}
    (h : (r.table w e A).Porch G (b + r.fee))
    (one : A 1) (guests : ∀ n f, A f → G 0 n f) :
    (reader G).Booking where
  terminal :=
    let le := add_le_add_left hb.hi r.fee
    h.terminal (le.trans j.budget) (fun i => le.trans (j.shelf i _))
  booked :=
    { air := fun _ ha => ⟨_, guests _ _ ha, rfl⟩
      wave := fun _ _ _ _ => ⟨_, guests _ _ one, rfl⟩ }
  holds := by intro _ _ _ _ hh; exact hh
  guest hh := (r.cells.no_guest hh).elim
  tone hh := (r.cells.no_tone hh).elim
  guest_stays hh := (r.cells.no_guest hh).elim
  tone_stays hh := (r.cells.no_tone hh).elim
  pair hh := (r.cells.no_guest hh).elim

section
omit [Request] [Design] [Forecast]

local notation "Mat" => Matrix (Fin 4) (Fin 4)

theorem det_re (M : Mat K) : ((M.map KC.ofK).det).re = M.det := by
  have h : (M.det : KC) = _ := (algebraMap K KC).map_det M
  exact (congrArg KC.re h).symm.trans (KC.ofK_re _)

theorem price_map {M : Mat K} {p} (h : Price p M) :
    Price p (M.map KC.ofK) :=
  fun i j => (h.entry i j).ofK

theorem arc_map {M : K → Mat K} (h : Arc M) :
    Arc (fun t => (M t).map KC.ofK) :=
  fun i j => (h.entry i j).ofK

theorem clear {g : Score.Cases β ρ → MetricSlice K} {b : ℝ}
    (hw : ∀ n, UniformZ b (fun z : (ρ → K) × K4 => g (n, z.1) z.2))
    (hs : ∀ c x, (g c x).IsSymm)
    (hp : Price 0 g)
    (hd : ∀ c x, (g c x).det < 0)
    (hl : ∀ c x, ExactPrice 0 (g c x).det) :
    ClearBed (fun c => Crew.complexify (g c)) b where
  wide n :=
    ⟨.matrix fun i j => ((hw n).lifts.entry i j).ofK,
     fun z _ ha e => arc_map ((hw n).hol z ha e)⟩
  good c x :=
    { symmetric := (hs c x).map _
      price := price_map (by rw [neg_zero]; exact hp c x)
      negative := (det_re (g c x)).trans_lt (hd c x)
      lower := by unfold Crew.complexify; rw [det_re]; exact (hl c x).low }

end

theorem Bills.accepts [Pen.Press] (j : r.Bills w) (v : r.Valid)
    {g : Score.Cases β ρ → MetricSlice K}
    (close : ∀ (i : r.plan.Leaf) c x,
      Price (i.year r.m).tol (g c x - (e.stage c i).lobby.base x))
    (u : User (r.table w e A)) :
    u.Accepts (fun c => Crew.complexify (g c)) where
  pen i c x _ := by
    let y := i.year (r.meter w).m
    have le : y.pen i.cell 800000 ≤ y.tol :=
      (y.width_bounds ..).2.le.trans (by eprice [y.pos])
    have h := price_map (close i c x)
    rw [← j.leaf v i, Matrix.map_sub _ KC.ofK_sub] at h
    exact h.mono le
  guest h := (r.cells.no_guest h).elim
  tone h := (r.cells.no_tone h).elim

/-- Rebilling predicate for lane-dependent data; this follows
since the active leaves keep their years. -/
theorem Bills.lane (j : r.Bills w) (v : r.Valid) (i : r.plan.Leaf)
    (P : ℕ → Bool → Prop)
    (h : ∀ l : (i.staff r.m).Lane, P l ((i.staff r.m).solo l)) :
    ∀ l : (i.staff (r.meter w).m).Lane, P l ((i.staff (r.meter w).m).solo l) := by
  unfold Plan.Leaf.staff Plan.Leaf.menu
  rw [j.leaf v]
  exact h

end Roster

/-! ## Beds extended with extra spectator variables

We prepare a bed at extra spectator variables that returns the
desired bed when frozen at one value. Use the fastest occupied
stand to extend; we add the small difference at the selected
scenario *constantly through the spectators*. This also preserves
any exact agreement condition (mirror grammar) through another
scenario.
-/

namespace Bed

local notation "Mat" => Matrix (Fin 4) (Fin 4) K

omit [Request] [Design] [Forecast]

theorem det_high {g g' : Mat}
    (hd : High 0 (g' - g)) (hp : Price 0 g) :
    High 0 (g'.det - g.det) := by
  have hp' : Price 0 g' := by rw [← sub_add_cancel g' g]; exact hd.price.add hp
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  apply High.sum
  intro π _
  rw [← mul_sub]
  suffices h : ∀ s : Finset (Fin 4), High 0 (∏ i ∈ s, g' (π i) i - ∏ i ∈ s, g (π i) i) by
    simpa only [zero_add] using (Price.intCast _).mul_high (h Finset.univ)
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self]; exact High.zero
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    apply High.sub_trans (b := g' (π i) i * ∏ j ∈ s, g (π j) j)
    · rw [← mul_sub]; simpa using (hp'.entry _ _).mul_high ih
    · rw [← sub_mul]; simpa using
        (hd.entry (π i) i).mul_price (Price.prod (s := s) (fun j _ => hp.entry (π j) j))

structure Good (g : Mat) : Prop where
  symm : g.IsSymm
  price : Price 0 g
  neg : g.det < 0
  exactPrice : ExactPrice 0 g.det

theorem Good.near {g g' : Mat} (h : Good g)
    (symm : g'.IsSymm) (hd : High 0 (g' - g)) :
    Good g' := by
  have e := det_high hd h.price
  refine ⟨symm, ?_, ?_, ⟨?_, ?_⟩⟩
  · rw [← sub_add_cancel g' g]; exact hd.price.add h.price
  · have b := e.abs_lt h.exactPrice.low
    rw [abs_of_neg h.neg] at b
    simpa using (sub_lt_iff_lt_add.mp (abs_lt.mp b).2)
  · rw [← sub_add_cancel g'.det g.det]
    exact e.price.add h.exactPrice.price
  · intro k
    apply h.exactPrice.low
    rw [← sub_sub_cancel g'.det g.det]; exact k.sub e

theorem fit {g : Sheet} {w : ℝ} (h : Crew.Fit w g) (x) :
    Good (g x) :=
  ⟨h.symm x, h.bound x, h.det_neg x, h.det_price x⟩

theorem fit_near {g g' : Sheet} {w : ℝ} (h : Crew.Fit w g)
    (hw : UniformZ w g') (symm : symmetric g') (hd : ∀ x, High 0 (g' x - g x)) :
    Crew.Fit w g' :=
  let t x := (fit h x).near (symm x) (hd x)
  ⟨hw, symm, fun x => (t x).price, fun x => (t x).neg, fun x => (t x).exactPrice⟩

theorem at_point {X T : Type} [Arcs X] [Reps X T] [AddCommGroup X] [Prices X] [PriceGroup X]
    {f : X × K4 → Matrix (Fin 4) (Fin 4) K} {w : ℝ}
    (h : UniformZ w f) (v : X) :
    UniformZ w (fun x => f (v, x)) :=
  h.comp ((UniformZ.const v).pair .id) fun _ _ hx =>
    High.pair (show High w (v - v) from (sub_self v).symm ▸ High.zero) hx

end Bed

namespace Mirror

variable {ρ : Type} {d : Docket} {e : Scenes ρ} {z z' : ρ → K}

abbrev Big (ρ : Type) := (ρ → K) × K4 → Matrix (Fin 4) (Fin 4) K

structure Extension (d : Docket) (e : Scenes ρ) (h : Big ρ) : Prop where
  width : UniformZ d.top h
  good (x) : Bed.Good (h x)
  close (s) : d.occupied s → Price (d.year s).tol (h - e.nom s)

abbrev Left (d : Docket) (v : K) (e : Scenes ρ) (z : ρ → K) :=
  d.Faces d.scene (fun _ => v) e z .ident (fun _ _ => false)

variable {v : K}

theorem left_nom (l : Left d v e z) (s) (hs : d.occupied s) (x) :
    e.nom s (z, x) = d.nom s (v, x) := by
  obtain ⟨a, ha⟩ := hs
  simpa using! ((l.cell s a ha).nom (Set.mem_univ x))

theorem extend_at {g : Sheet} (hg : d.Trusted g) (l : Left d v e z) (m : d.Echo e z z')
    (s) (hs : d.occupied s) :
    ∃ h : Big ρ, UniformZ d.top h ∧ (∀ x, Bed.Good (h x)) ∧
      Price (d.year s).tol (h - e.nom s) ∧
      (∀ x, h (z, x) = g (v, x)) ∧
      (∀ x, h (z, x) = h (z', x)) := by
  let h : Big ρ := fun x => e.nom s x + (g (v, x.2) - e.nom s (z, x.2))
  have hp : Price (d.year s).tol (h - e.nom s) := by
    intro x
    rw [Pi.sub_apply, show h x = _ + _ from rfl, add_sub_cancel_left, left_nom l s hs]
    exact hg.close s hs (v, x.2)
  refine ⟨h, ?_, fun x => ?_, hp, fun x => add_sub_cancel .., fun x => ?_⟩
  · exact (m.nom s hs).add' ((Bed.at_point hg.width v).sub' (Bed.at_point (m.nom s hs) z)).pre_snd
  · have f : Bed.Good (e.nom s x) :=
      ⟨m.symm s hs x, m.bound s hs x, m.det_neg s hs x, m.det_price s hs x⟩
    exact f.near (f.symm.add ((hg.symm _).sub (m.symm _ hs _)))
      ((hp x).high (by eprice [(d.year s).pos]))
  · have hz : e.nom s (z, x) = e.nom s (z', x) := congrFun (m.eqNom s hs) _
    dsimp only [h]
    rw [hz]

theorem extend {g : Sheet} (valid : d.Valid) (hg : d.Trusted g)
    (l : Left d v e z) (m : d.Echo e z z') :
    ∃ h, Extension d e h ∧ (∀ x, h (z, x) = g (v, x)) ∧ (∀ x, h (z, x) = h (z', x)) := by
  by_cases ha : d.occupied .ahead
  · obtain ⟨h, hw, hf, hp, h₁, h₂⟩ := extend_at hg l m _ ha
    refine ⟨h, ⟨hw, hf, fun s hs => ?_⟩, h₁, h₂⟩
    cases s
    · exact hp
    · rw [← sub_sub_sub_cancel_right h (e.nom .now) (e.nom .ahead)]
      exact (hp.mono (mul_le_mul_of_nonneg_right valid.bills.mileage.x_mono (by positivity))).sub
        (m.both hs ha)
  by_cases hn : d.occupied .now
  · obtain ⟨h, hw, hf, hp, h₁, h₂⟩ := extend_at hg l m _ hn
    refine ⟨h, ⟨hw, hf, fun s hs => ?_⟩, h₁, h₂⟩
    cases s
    · exact (ha hs).elim
    · exact hp
  refine ⟨fun x => g (v, x.2), ⟨(Bed.at_point hg.width v).pre_snd,
    fun x => Bed.fit hg.toFit _, fun s hs => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  cases s
  · exact (ha hs).elim
  · exact (hn hs).elim

/-! ## Cutting the terminal grammar for the mirror argument -/

abbrev mirror (d : Docket) (e : Scenes ρ) (z z' : ρ → K) :=
  d.table d.z (d.terrain e) (d.echoAir z z')

theorem tiled (l : Left d v e z) (m : d.Echo e z z') (i : d.plan.Leaf) (t) :
    (e.stave i.stand i.cell t).tiled = (d.stave i.stand i.cell v).tiled :=
  let soil := (m.firm.soil i).stave ()
  ((soil.legal t).tiled.trans (soil.legal z).tiled.symm).trans
    (l.cell _ _ (Cells.active i)).stave.tiled

theorem one (d : Docket) (z z' : ρ → K) : d.echoAir z z' 1 :=
  ⟨UniformZ.const 1, fun _ => rfl⟩

abbrev trim (G : (mirror d e z z').Root) : (mirror d e z z').Root :=
  fun t n f => G t n f ∧ EqSpike z z' f

abbrev Chalice (G : (mirror d e z z').Root) : Prop :=
  (mirror d e z z').Cup G d.top (d.top + d.fee)

variable [Finite ρ]

theorem license [ArcTheory] [TransferTheory] [FilterTheory] (v : d.Valid) (m : d.Echo e z z') :
    (mirror d e z z').Licensed :=
  v.bills.license v (one ..) m.firm m.deserves

theorem chalice [CupTheory] (v : d.Valid) (m : d.Echo e z z') :
    ∃ G : (mirror d e z z').Root, Chalice G :=
  (v.bills.basic v (one ..) m.firm).cup m.aura (v.band_top.nibble v) (d.sip_fee _)

theorem booking [DSL.ChartTheory] [HullTheory] (v : d.Valid) (m : d.Echo e z z')
    {G : (mirror d e z z').Root} (h : Chalice G) :
    (Roster.reader (trim G)).Booking :=
  v.bills.booking v.band_top
    { ground := echo _ (fun _ hf => hf.2) m.firm m.twin h.ground
      width := fun hn hf => h.width hn hf.1 }
    (one ..) (fun _ _ hf => ⟨h.mem _ _ (fun _ => hf.1.mono' (v.band_top.air v)), hf.2⟩)

abbrev bigBed (h : Big ρ) (c : Score.Cases Unit ρ) :=
  Crew.complexify (fun x => h (c.2, x))

theorem header [ArcTheory] [ElemTheory]
    {G : (mirror d e z z').Root} (hc : Chalice G) {h : Big ρ}
    (b : Extension d e h) (he : ∀ x, h (z, x) = h (z', x)) :
    (mirror d e z z').Header (trim G) (bigBed h) := by
  have hb : ClearBed (bigBed h) d.top :=
    Roster.clear (fun _ => b.width) (fun _ _ => (b.good _).symm)
      (fun _ _ => (b.good _).price) (fun _ _ => (b.good _).neg)
      (fun _ _ => (b.good _).exactPrice)
  have t := hb.header hc (Meter.w_pos _).le (Meter.ow_pos _).le
  have eq : bigBed h ((), z) = bigBed h ((), z') := congrArg Crew.complexify (funext he)
  exact {
    ok i j := ⟨t.ok i j, by intro x; dsimp only; rw [eq]⟩
    det := ⟨t.det, by intro x; dsimp only; rw [eq]⟩
    vol := ⟨t.vol, by intro x; dsimp only; rw [eq]⟩
    vac := t.vac
    opt := t.opt }

end Mirror

/-! ## Putting the ink on the book -/

namespace Pigment

variable {β ρ : Type}

abbrev Sample (π : (ρ → K) → K) (z : (ρ → K) × K4) : Spot := (π z.1, z.2)

structure Projection (π : (ρ → K) → K) : Prop where
  lifts : Lifts (Sample π)
  arc {x} : Arc x → Arc (Sample π ∘ x)
  map {w} (z) : Set.MapsTo (Sample π) (disc w z) (disc w (Sample π z))

omit [Request] [Design] [Forecast] in
theorem Projection.const (v) : Projection (fun _ : ρ → K => v) where
  lifts := (LiftsOn.const v).pair LiftsOn.id.snd
  arc h := (Arc.const v).pair h.snd
  map _ _ hx := High.pair (show High _ (v - v) from (sub_self v).symm ▸ High.zero) (High.snd hx)

omit [Request] [Design] [Forecast] in
theorem Projection.get (i : ρ) : Projection (fun v => v i) where
  lifts := (LiftsOn.id.fst.apply i).pair LiftsOn.id.snd
  arc h := (h.fst.apply i).pair h.snd
  map _ _ hx := High.pair ((High.fst hx).apply i) (High.snd hx)

omit [Request] [Design] [Forecast] in
theorem Projection.pre {V R} [Arcs V] [Reps V R] {g : Spot → V} {w π}
    (h : Projection (ρ := ρ) π) (hg : UniformZ w g) :
    UniformZ w (g ∘ Sample π) :=
  hg.comp ⟨h.lifts, fun _ _ ha _ => h.arc ha⟩ h.map

variable {d : Docket} {ink : Ink} {w : Year} {π : (ρ → K) → K}

abbrev pick (d : Docket) (π : (ρ → K) → K) (ink : Ink) (i : d.plan.Leaf) :
    Pen.Pigment d.plan.tune β ρ :=
  fun c _ => ink (π c.2) i.stand i.cell

abbrev slip (π : (ρ → K) → K) (ink : Ink) (i : d.plan.Leaf)
    (l : ℕ) (e n : Bool) (z : K) : DSL.Ground β ρ :=
  fun _ x => ink.sheet i.stand i.cell l e n z (Sample π x)

theorem lane (v : d.Valid) (j : d.Bills w) (i : d.plan.Leaf)
    (l : (i.staff (d.meter w).m).Lane) :
    ∃ l₀ : (d.staff i.stand).Lane,
      l.val = l₀.val ∧ (i.staff (d.meter w).m).solo l = (d.staff i.stand).solo l₀ :=
  j.lane v i (fun val solo => ∃ l₀ : (d.staff i.stand).Lane,
    val = l₀.val ∧ solo = (d.staff i.stand).solo l₀) (fun l => ⟨l, rfl, rfl⟩) l

theorem lifts (h : d.Usable ink) (p : Projection π) (i : d.plan.Leaf)
    (l : (d.staff i.stand).Lane) (e n : Bool) (b : β) :
    Lifts ((pick d π ink i).joint l e n b) :=
  (h.lifts _ _ (Cells.active i) l e n).comp
    (.pair LiftsOn.id.fst (p.lifts.comp LiftsOn.id.snd.snd (Set.mapsTo_univ ..))) (Set.mapsTo_univ ..)

theorem hol (h : d.Usable ink) (p : Projection π) (i : d.plan.Leaf)
    (l : (d.staff i.stand).Lane) (e n : Bool) (b : β) (z x) {r : ℝ} (le : d.top ≤ r) :
    Hol ((pick d π ink i).joint l e n b) (disc d.u z ×ˢ disc r x) :=
  fun _ ha hx =>
  h.hol _ _ (Cells.active i) l e n z (Sample π x.2)
    (ha.fst.pair (p.arc ha.snd.snd))
    (fun _ ht => ⟨(hx ht).1, p.map _ (High.snd ((disc_anti le) (hx ht).2))⟩)

theorem funded (v : d.Valid) (j : d.Bills w) (h : d.Usable ink)
    (i : d.plan.Leaf) (l : (i.staff (d.meter w).m).Lane) (t : K) :
    Funded d.fare ((i.staff (d.meter w).m).solo l) (d.stave i.stand i.cell t).tiled
      (ink t i.stand i.cell l) := by
  obtain ⟨l₀, val, solo⟩ := lane v j i l
  rw [solo, val]
  exact h.funded _ _ (Cells.active i) t l₀

variable {e : Terrain d.plan β ρ} {A : DSL.Ground β ρ → Prop}

theorem permits [Pen.Press] (v : d.Valid) (j : d.Bills w) (h : d.Usable ink)
    (p : Projection π) (i : d.plan.Leaf) {G : (d.table w e A).Root}
    (tiled : ∀ c, ((e.soil i).stave c).tiled = (d.stave i.stand i.cell (π c.2)).tiled)
    (mem : ∀ n (l : (d.staff i.stand).Lane) s t z, G 0 n (slip π ink i l s t z)) :
    (d.table w e A).Permits (Roster.reader G).book i (pick d π ink i) where
  permit := {
    legible := {
      periodic c _ :=
        { periodic l := (funded v j h i l _).periodic
          plain l e n z x ht :=
            (funded v j h i l _).plain e n z x ((tiled c).symm.trans ht) }
      skip _ _ _ _ _ := .refl _ _
      lifts l := by obtain ⟨l₀, eq, -⟩ := lane v j i l; rw [eq]; exact lifts h p i l₀
      hol l := by
        obtain ⟨l₀, eq, -⟩ := lane v j i l
        rw [eq]
        exact fun _ _ _ _ _ => hol h p i l₀ _ _ _ _ _
          ((le_add_of_nonneg_right d.fee_pos.le).trans (j.shelf i _)) }
    booked l _ _ _ _ := by
      obtain ⟨l₀, eq, -⟩ := lane v j i l
      rw [eq]; exact ⟨_, mem _ l₀ _ _ _, rfl⟩
    guards l s t _ f _ c _ _ _ _ nz :=
      (nz (congrFun (congrFun (congrFun ((funded v j h i l (π c.2)).txn f) s) t) _)).elim
    dry _ _ _ _ _ np := False.elim np }
  bound := ⟨_, fun c _ l => (funded v j h i l (π c.2)).bound⟩

end Pigment

/-! ## Echo bridge -/

namespace Mirror

variable {ρ : Type} {d : Docket} {e : Scenes ρ} {z z' : ρ → K} {i : Ink} {v : K}

abbrev double (d : Docket) (i : Ink) (v : K) (h : Big ρ) :
    Screenplay d.plan Unit ρ where
  program j _ := i v j.stand j.cell
  bed := bigBed h

/-- Ether also respects the mirror test, in phase. -/
theorem agree (m : d.Echo e z z') {f} (hf : (mirror d e z z').ether f)
    (x) (hx : x ∈ phase) :
    f () (z, x) = f () (z', x) := by
  have h := Counter.Pool.agree hf (a := ((), z)) (b := ((), z')) (z := x) (by
    rintro _ (⟨⟨j,k⟩, rfl⟩|⟨⟨j,k⟩, rfl⟩)
    · exact Filter.eventually_of_mem (disc_mem_nhdsZ 0) fun {y} hy =>
        congrArg KC.ofK (m.eqGlass _ _ (Cells.active j) k y (phase_wide x hx hy)).1
    · exact Filter.eventually_of_mem (disc_mem_nhdsZ 0) fun {y} hy =>
        congrArg KC.ofK (m.eqGlass _ _ (Cells.active j) k y (phase_wide x hx hy)).2)
  exact (of_eventually_nhdsZ h :)

variable [Pen.Press] [Finite ρ]
  [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [DSL.ChartTheory] [HullTheory]
  [CupTheory]

theorem bridge {g : Sheet} (valid : d.Valid) (m : d.Echo e z z') (l : Left d v e z)
    (hi : d.Usable i) (hg : d.Trusted g) :
    ∃ h, (∀ x, h (z, x) = g (v, x)) ∧ (∀ x, h (z', x) = g (v, x)) ∧
      ∃ u : User (mirror d e z z'),
        (mirror d e z z').Licensed ∧ u.Booking ∧ u.Use (double d i v h).plays ∧
        (∀ t n f, u.root t n f → EqSpike z z' f) := by
  obtain ⟨h, b, left, eq⟩ := extend valid hg l m
  obtain ⟨G, hc⟩ := chalice valid m
  have bk := booking valid m hc
  refine ⟨h, left, fun x => (eq x).symm.trans (left x), Roster.reader (trim G),
    license valid m, bk, ?_, fun _ _ _ hf => hf.2⟩
  refine Screenplay.usable _ d.cells.no_tone bk (header hc b eq)
    (valid.bills.accepts valid
      (g := fun c x => h (c.2, x))
      (fun j c x => b.close _ (d.filled j) (c.2, x)) _) (fun j => ?_)
  refine Pigment.permits valid valid.bills hi (.const v) j (fun c => tiled l m j _) ?_
  intro n k u p x
  exact ⟨hc.mem _ _ (fun _ => (Pigment.Projection.const v).pre
    (hi.thin _ _ (Cells.active j) k u p x)), fun _ => rfl⟩

end Mirror

/-! ## Activating the weather and replay -/

namespace Docket

variable {d : Docket} {y : Year} {W : Zones.Weather} {w : ℝ}

theorem repeatAir_one : d.repeatAir W 1 :=
  ⟨1, ⟨.const _, fun _ _ _ => .const _⟩, rfl⟩

theorem palette (d : Docket) (y W c) :
    (d.relay y W).palette c =
      (d.map.palette d.toll c).relabel (casePull (fun _ => ()) (fun _ => id)) :=
  d.map.palette_reindex ..

abbrev fix (G : (d.relay y W).Root) : (d.relay y W).Root :=
  fun t n f => G t n f ∧ ∀ a b, f a = f b

abbrev Cloud (w : ℝ) (G : (d.relay y W).Root) : Prop :=
  Zones.Skylit (d.relay y W) G W w (w + d.fee)

variable [ArcTheory]

theorem repeat_firm (r : d.Ready) (b : d.Bills y) (h : d.Windy W) :
    d.repeatTerrain.Firm (d.meter y).m d.toll (d.repeatAir W) :=
  (b.firm r.toValid h.firm).pull _ _ (fun _ => .id) fun f hf => ⟨f, hf, rfl⟩

theorem relay_license [TransferTheory] [FilterTheory]
    (r : d.Ready) (b : d.Bills y) (h : d.Windy W) :
    (d.relay y W).Licensed :=
  b.license r.toValid repeatAir_one (repeat_firm r b h)
    ((b.deserves r.toValid r.deserves).pull _ _ (fun _ => .id) r.toll.charge_pos.le)

theorem become [Zones.WeatherTheory]
    (r : d.Ready) (b : d.Bills y) (h : d.Windy W) (t : d.Band w) :
    ∃ G : (d.relay y W).Root, Cloud w G :=
  Zones.WeatherTheory.skylit
    (b.basic r.toValid repeatAir_one (repeat_firm r b h))
    (r.aura.pull _ _ (fun _ => .id))
    (t.nibble r.toValid) (d.sip_fee _) h.ok
    (fun c => by change Zones.passes W ((d.relay y W).palette c); rw [palette]; exact fun _ => h.passes c ())

variable [HullTheory] {G : (d.relay y W).Root}

section
omit [ArcTheory]

theorem Cloud.porch (h : Cloud w G) :
    (d.relay y W).Porch (fix G) (w + d.fee) where
  ground := h.ground.fixed (fun c a b => by rw [palette]; rfl)
  width hn hf := h.width hn hf.1

theorem Cloud.booking (h : Cloud w G) (r : d.Valid) (b : d.Bills y) (t : d.Band w) :
    (Roster.reader (fix G)).Booking := by
  apply b.booking t h.porch repeatAir_one
  rintro _ _ ⟨_, ⟨hw, hf⟩, rfl⟩
  exact ⟨h.mem _ _ (fun _ => hw.mono' (t.air r)) (fun _ => hf ()), fun _ _ => rfl⟩

end

variable [ElemTheory] {i : Ink} {g : Sheet}

omit [HullTheory] in
theorem Cloud.header (h : Cloud w G) (hg : d.Trusted g)
    (hw : UniformZ w g) (ha : On (W.probes 0) g) :
    (d.relay y W).Header (fix G) (d.screenplay i g).bed := by
  have hb : ClearBed (d.screenplay i g).bed w :=
    Roster.clear (fun _ => (Pigment.Projection.get ()).pre hw)
      (fun _ _ => hg.symm _) (fun _ _ => hg.bound _)
      (fun _ _ => hg.det_neg _) (fun _ _ => hg.det_price _)
  have t := Zones.Skylit.header h hb (fun _ _ hx => Roster.arc_map (ha _ hx))
    (Meter.w_pos _).le (Meter.ow_pos _).le
  exact {
    ok u v := ⟨t.ok u v, fun _ _ => rfl⟩
    det := ⟨t.det, fun _ _ => rfl⟩
    vol := ⟨t.vol, fun _ _ => rfl⟩
    vac := t.vac
    opt := t.opt }

theorem Cloud.receipt [TransferTheory] [FilterTheory] [Pen.Press]
    (h : Cloud w G) (r : d.Ready) (b : d.Bills y) (hW : d.Windy W) (t : d.Band w) :
    d.Receipt y W w (Roster.reader (fix G)) where
  license := relay_license r b hW
  porch := h.porch
  booking := h.booking r.toValid b t
  fixed hf := hf.2
  feeds {u _ _} hf c x hx :=
    h.output hf.1 c x (hW.ok.antitone
      (Nat.succ_le_succ ((b.plan r.toValid).mass u)) hx)
  use {i g} hi hg hw hgw ha hga := by
    refine Screenplay.usable _ d.cells.no_tone (h.booking r.toValid b t) (h.header hg hgw hga)
      (b.accepts r.toValid (g := fun c => slice g (c.2 ())) ?_ _) ?_
    · exact fun j c x => hg.close _ (d.filled j) (c.2 (), x)
    · intro j
      apply Pigment.permits r.toValid b hi (.get ()) j
      · intro c
        rfl
      · intro n k u p z
        refine ⟨h.mem _ _ (fun _ => (Pigment.Projection.get ()).pre
          (hw _ _ (Cells.active j) k u p z)) ?_, fun _ _ => rfl⟩
        exact fun _ => ha _ _ (Cells.active j) k u p z

end Docket

end

section
open ZoomCalc

theorem underwriting [Request] [Design] [Forecast] [Pen.Press]
    [ArcTheory] [TransferTheory] [FilterTheory] [HullTheory] [ElemTheory] [Zones.WeatherTheory] :
    ReceiptTheory where
  receipt r b h t := by
    obtain ⟨_, g⟩ := Docket.become r b h t
    exact ⟨_, g.receipt r b h t⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Marshal.underwriting

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal
