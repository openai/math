module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Shore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoWarrant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterTally
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Short-chord licenses

Inner shells of annual portfolios are backed by layouts of short,
thin chords. We want a year of wave geometries, paid by a certain
budget. Here we coordinate some of the checks we need:

* Stamping for these inner shells (also for non-annual portfolios).
* Putting together the two shells. After stamping we can do this
  in a year or across two years; here the crops, budgets, spectator
  choices, etc., are those of the annual survey.

See also `Crossing`, for the actual crossing criteria.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc D.Geo T.Glide Rotate

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Cropping -/

section
variable [Block] [Relay.Press] [T.Disk.Engine]
variable {b : Brochure} {q : Survey} {a : Year.Cell}

theorem inner_sector (h : a ∈ inner (all b q)) : sector b.hall.lane a = .inner :=
  sector_inner.mpr (mem_inner.mp h).2

theorem inner_cell (h : a ∈ inner (all b q)) : a ∈ b.vintage.cells :=
  ((mem_cells_inner (inner_sector h)).mp (mem_inner.mp h).1).1

theorem inner_high (h : a ∈ inner (all b q)) (hc : q.mild) : row a = .high := by
  have he := ((mem_cells_inner (inner_sector h)).mp (mem_inner.mp h).1).2 hc
  simp [row,he]

end

/-! ## Stamping criterion

Use the annular sleeve placement stems to pass the annual tests. -/

section
open scoped KArith
variable {v : Vintage} {ρ : Type}

/-- Charges and yaw budget. -/
structure MarginD (v : Vintage) (crop : Bool) (s : Finset Year.Cell) (t : Toll)
    (σ : ℝ) : Prop where
  paid (a) : a ∈ inner s → v.slip.Paid t crop a
  width : 0 ≤ t.wide
  yaw : 0 ≤ σ
  limit : 10 * (t.wide + 2 * σ) ≤ v.slip.yaw

variable [Widget]

/-- Weather clearance needed to license this year's inner portfolios.
Only testing probes beyond basic weather. -/
structure ClearD (l : Wiring v) (crop : Bool) (P : Tabs.Weather ρ) (t : Toll)
    (p : Portfolio ρ) (s : Finset Year.Cell) (σ : ℝ) : Prop where
  valid : Tabs.Weather.Valid P
  nominal : ∀ q ∈ P \ broad t, Tabs.Solid q.scale (fun i => p.base (q.visit i).1 (q.visit i).2)
  fair (a) : a ∈ inner s → ∀ e, (l.skein crop a e).Fair (fun v => (p.stave a v).wing e)
    P (t.wide + 2 * σ) t.charge

omit [Request] [Design] [Forecast] [Widget] in
theorem bright_pos {x : K} (h : Stave.Bright x) : 0 < x := by
  obtain ⟨_,hc,h⟩ := h
  rw [← map_zero K.real]
  exact (K.real_strictMono hc).trans_le h

theorem ClearD.broad (l : Wiring v) (crop : Bool) (p : Portfolio ρ) (s) (t : Toll) (σ) :
    ClearD l crop (Passport.broad t) t p s σ where
  valid := Tabs.iso_valid _
  nominal _ h := (h.2 h.1).elim
  fair _ _ _ _ h := (h.2 h.1).elim

/-- Nameplate of this year. The stave itself can vary with spectator;
we ask for the placed geometry in addition to the nameplate. -/
structure Nameplate (v : Vintage) (p : Portfolio ρ) (s : Finset Year.Cell) : Prop where
  year : p.year = v.slip.year
  leaflet : p.leaflet = v.slip.leaflet
  cells : inner s ⊆ v.cells
  band (a) : a ∈ inner s → p.band a = fun _ _ => bandK v.slip
  mast (a) : a ∈ inner s → p.mast a = fun _ => blank

variable {p : Portfolio ρ} {s : Finset Year.Cell} {l : Wiring v} {crop : Bool}
variable {P : Tabs.Weather ρ} {t : Toll} {σ : ℝ}

omit [Widget] in
/-- The range of *every* row fits in the zone. -/
theorem ballast_zone (h : v.Fresh) {a x} (hx : v.ann.level x ∈ v.ballast a) :
    x ∈ zone v := by
  have ha : (row a).diam v.dial ≤ v.dial.Hdiam := (h.seq.diam_bounds _).2
  have hp : 0 < (row a).diam v.dial := v.slip.diam_pos _
  have hl : -0.25 * (row a).diam v.dial ≤ v.ann.level x := hx.1
  have hu : v.ann.level x ≤ 1.2 * (row a).diam v.dial := hx.2
  change |v.ann.level x| ≤ 2 * v.dial.Hdiam
  exact abs_le.mpr ⟨by karith [hl,hp,ha], by karith [hu,hp,ha]⟩

variable [ArcTheory] [Finite ρ] [D.Geo.Pair] [Warrant]

/-- Stamp the inner cells, supplied with a schedule, nomination, and
clearance. -/
theorem ClearD.issue
    (hc : ClearD l crop P t p s σ)
    (name : Nameplate v p s)
    (post : ∀ a ∈ inner s, Posted l.toLayout crop a (p.stave a))
    (margin : MarginD v crop s t σ)
    (nom : Lining t.charge p.base v.ann (zone v)) :
    Inner P t p s v.ann (zone v) σ (l.skein crop) := by
  have occupies {a} (ha : a ∈ inner s) (e) :
      Skein.Occupies (fun v => (p.stave a v).wing e) (occ (zone v)) := by
    intro u x h
    exact ballast_zone l.fresh
      ((l.stamp crop (name.cells ha)).bound ((post a ha).holds u e) (bright_pos h)).1
  have tender {a} (ha : a ∈ inner s) :
      Tender l.toLayout crop a (p.stave a) p.base t :=
    ⟨margin.paid a ha, nom.healthy, nom.uniform, nom.inv,
     fun e u x h => nom.quiet u (occupies ha e u x h)⟩
  have bill {a} (ha : a ∈ inner s) :
      Skein.Bill (l.skein crop a) P (p.gear t a) t.wide σ p.base (p.stave a) (p.mast a) := by
    rw [Portfolio.gear,name.year,name.leaflet,name.mast a ha]
    exact (post a ha).bill (tender ha)
      ⟨hc.valid, margin.width, margin.yaw, margin.limit, hc.fair a ha, hc.nominal⟩
  refine ⟨?_,nom.quiet,bill,occupies,fun _ _ => rfl⟩
  constructor
  · rw [name.leaflet,name.year]; exact fun _ => l.fresh.leaflet
  · intro a ha
    rw [Portfolio.gear,name.year,name.leaflet,name.mast a ha,name.band a ha]
    exact (post a ha).equip (tender ha)
  · exact fun ha => (bill ha).solo
  · intro a b ha hb h e
    exact (bill ha).cross (tender ha).agrees ((bill hb).funded e)
      (fun e' => l.distinct crop crop (name.cells ha) (name.cells hb) h.ne.symm e' e)

/-- Without changes of observer. -/
theorem inner_dry
    (name : Nameplate v p s)
    (st : ∀ a ∈ inner s, p.stave a = fun _ => v.stave crop a)
    (nom : Lining t.charge p.base v.ann (zone v))
    (margin : MarginD v crop s t σ)
    (hc : ClearD l crop P t p s σ) :
    Inner P t p s v.ann (zone v) σ (l.skein crop) :=
  hc.issue name (by
    intro a ha
    rw [st a ha]
    exact (l.stamp crop (name.cells ha)).dry ρ) margin nom

end

/-! ## In the sky -/

section
variable [Widget] [Block] [Relay.Press] [T.Disk.Engine]
variable {b : Brochure} {q : Survey} {s : Finset Year.Cell}

theorem stave_inner {a} (ha : a ∈ inner (all b q)) :
    b.stave q a = fun _ => b.vintage.stave q.mild a := by
  funext v
  rw [Brochure.stave,Ticket.stave, inner_sector ha]
  rfl

omit [Widget] in
theorem band_inner {a} (ha : a ∈ inner (all b q)) :
    b.band q a = fun _ _ => bandK b.slip := by
  funext v
  rw [Brochure.band,Ticket.band,inner_sector ha]

variable [Relay.Head] {short : Bool}

omit [Widget] in
theorem masts_inner {a} (ha : a ∈ inner (all b q)) :
    masts b q short a = fun _ => blank := by
  funext v
  rw [masts,mastOf,inner_sector ha]

theorem name_file (h : s ⊆ all b q) : Nameplate b.vintage (file b q short) s where
  year := rfl
  leaflet := rfl
  cells _ ha := inner_cell (inner_mono h ha)
  band a ha := by
    change band (b.band q a) = _
    rw [band_inner (inner_mono h ha)]
    rfl
  mast a ha := by
    change mast (masts b q short a) = _
    rw [masts_inner (inner_mono h ha)]
    rfl

variable [ArcTheory] [D.Geo.Pair] [Warrant]

/-- Licensing the actual portfolios with changes of observer. -/
theorem inner_file {P t σ} {l : Wiring b.vintage}
    (h : s ⊆ all b q)
    (nom : Lining t.charge (base b.nom) b.hall.ann (zone b.vintage))
    (margin : MarginD b.vintage q.mild s t σ)
    (hc : ClearD l q.mild P t (file b q short) s σ) :
    Inner P t (file b q short) s b.hall.ann (zone b.vintage) σ (l.skein q.mild) :=
  hc.issue (name_file h) (by
    intro a ha
    have hi := inner_mono h ha
    change Posted _ _ _ (stave (b.stave q a))
    rw [stave_inner hi]
    exact (l.stamp _ (inner_cell hi)).sky) margin nom

end

/-! ## Margins for annual tolls

Even in the lowest mileage use we can afford a little yaw
clearance. -/

section
variable {v : Vintage} (h : v.slip.Sequence) {s : Finset Year.Cell} {t : Toll} {u σ : ℝ}

include h

/-- Yaw budget at the year's own rate. -/
theorem yaw_limit (ht : t.Valid v.slip.year u) (hs : σ ≤ t.η) :
    10 * (t.wide + 2 * σ) ≤ v.slip.yaw := by
  have he : t.η ≤ v.slip.x / v.slip.oldPage.v 244.9 :=
    ht.η.le.trans (div_le_div_of_nonneg_left v.slip.pos.le
      (Nat.cast_pos.mpr (v.slip.oldPage.pos (by decide +kernel)))
      (Nat.cast_le.mpr (h.page.le 244.9)))
  refine le_trans (b := 10 * (t.wide + 2 * t.η)) (by gcongr) ?_
  eprice [he, v.slip.pos, ht.fee_max]

theorem MarginD.self (ht : t.Valid v.slip.year u) (hw : v.slip.x * c 69 ≤ t.charge)
    (hs : σ ∈ Set.Icc 0 t.η) (crop) :
    MarginD v crop s t σ where
  paid a _ := h.paid ht hw crop a
  width := ht.wide_nonneg
  yaw := hs.1
  limit := yaw_limit h ht hs.2

/-- For using one year's rate on the next year's cropped layer. -/
theorem MarginD.old (ha : v.slip.age ≠ 0) {y : Year} (hx : v.slip.old = y.x)
    (hm : v.slip.oldPage = y.menu) (ht : t.Valid y u) (hw : y.x * c 69 ≤ t.charge)
    (hs : σ ∈ Set.Icc 0 t.η) (hr : ∀ a ∈ inner s, row a = .high) :
    MarginD v true s t σ where
  paid a hi := h.paid_old ha hx hm ht hw (hr a hi)
  width := ht.wide_nonneg
  yaw := hs.1
  limit := by
    refine le_trans (b := 10 * (t.wide + 2 * t.η)) (by gcongr; exact hs.2) ?_
    rw [Slip.yaw,h.rate,hx,hm]
    eprice [y.pos, ht.fee_max, ht.η]

end

theorem MarginD.lite [Block] [Relay.Press] [T.Disk.Engine]
    {z : Brochure} (h : z.slip.Sequence) {y : Slip} (step : y.SendsTo z.slip)
    {t : Toll} {u σ} (ht : t.Valid y.year u) (hw : y.x * c 69 ≤ t.charge)
    (hs : σ ∈ Set.Icc 0 t.η) :
    MarginD z.vintage true (all z .lite) t σ :=
  MarginD.old (y := y.year) h step.age_ne_zero step.old step.page ht hw hs (fun _ hi => inner_high hi rfl)

/-! ## Combining shells -/

variable [Widget] [Block] [Relay.Press] [T.Disk.Engine] [Relay.Head]

/-- Two halves of an annual survey using the same toll,
weather and yaw clearance. -/
structure License (b : Brochure) (q : Survey) (P : Tabs.Weather (Fin 3))
    (t : Toll) (σ : ℝ) : Prop where
  weather : Tabs.Weather.Valid P
  yaw : σ ∈ Set.Icc 0 t.η
  healthy (v x) : Healthy ((folio b q).base v x)
  inside : ∃ l : Wiring b.vintage, Inner P t (folio b q) (all b q)
    b.hall.ann (zone b.vintage) σ (l.skein q.mild)
  outside : Outer P t (folio b q) (all b q) b.hall.ann (zone b.vintage) σ

variable [D.Geo.Pair]
variable {y z : Brochure} {q : Survey} {P : Tabs.Weather (Fin 3)} {t : Toll} {σ : ℝ}

theorem License.valid (h : License y q P t σ) :
    (folio y q).Valid P t (all y q) := by
  obtain ⟨_,l⟩ := h.inside
  exact l.merge h.outside

/-- Mixed-year validity. The second year uses cropped chords at a new
price, and keeps clearance against the *first* year's short chords. -/
theorem License.after {q' : Survey} (h : License y q P t σ)
    (h' : License z q' P t σ) (hc : q'.mild)
    (hb : y.hall.ann = z.hall.ann) (hs : y.slip.SendsTo z.slip)
    (ha : Allow P t (folio z q') (all z q') y.hall.ann (zone y.vintage) σ)
    (ho : (folio y q).After P t (outer (all y q)) (folio z q') (outer (all z q'))) :
    (folio y q).After P t (all y q) (folio z q') (all z q') := by
  obtain ⟨l,r⟩ := h.inside
  obtain ⟨l',r'⟩ := h'.inside
  exact r.after h.outside (hb ▸ r') (hb ▸ h'.outside)
    (zone_shrink (v' := z.vintage) hb hs l.fresh)
    (fun _ _ _ hi => l.distinct_old l'.toLayout hs.age_ne_zero hs.old hb.symm l.fresh.seq
      _ _ _ (inner_high hi hc))
    ha ho

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
