module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs.BinderPassportTabs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterSoil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Glass.Core

/-!
# Portfolio: pens of one year

Convenience checks for licensing sectors in the exterior WKB solver.
A portfolio keeps the data from one year (stand): the nominal metric,
the pens and masts, and the inputs for making the optical probes (`band`).

Criteria:
* `Equipped`: a pen is legal at the common toll and weather-independent.
  This includes the conditioning token for repeated moves.
* `Tabs.Solo`: the weather-dependent part.
* `Against`: relative to a ruling from an *earlier* packet.
* `Admitted`: ruling from outside the pens (guest).
* `Portfolio.Valid`: checks all the active cells and the relevant
  interactions within the year.
* `Portfolio.Beats`, `Portfolio.After`: interaction with a palette, or with
  another year.

See `Counter.Soil` and `Tabs`. One can weaken all criteria to smaller
weather (testing fewer arcs). They do **not** require valid weather,
or that the toll is balanced. With those additional assumptions we show
how to get baseline weather automatically and how to derive the firm
soil and aura checks, taking for coefficients exactly the fields that pass
the weather tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Silo.Passport

open ZoomCalc DSL Tabs Counter Pen
open Stave (Gear)
open Wing (M4)

variable [Zoom]
variable {ρ : Type}
local notation "V" => (ρ → K)

abbrev ruling (s : V → Stave K) (e : Bool) : V → Ruling :=
  fun v => Tabs.ruling ((s v).wing e)

/-- Conditioning token (one-family version). -/
abbrev Token (t : Toll) (f : V → Ruling) := t.Token (fun _ : Unit => f)

structure Equipped (t : Toll) (r : Gear) (g : V → K4 → M4) (s : V → Stave K)
    (band : V → K4 → K) (m : V → Mast) : Prop where
  quality : Stave.Quality r g s
  mast : Mast.Quality r s m
  good : Glass.GoodBand r.b s band
  token (e) : Token t (ruling s e)

variable [Request] [Design]

abbrev Against (P : Weather ρ) (t : Toll) (r : Gear) (g : V → K4 → M4)
    (s : V → Stave K) (m : V → Mast) (c : V → Ruling) :=
  Cross P r t.wide g s m (fun v => (c v).chart) (fun v => (c v).velocity)

/-- Criteria for a standalone ruling. -/
structure Admitted (P : Weather ρ) (t : Toll) (f : V → Ruling) : Prop where
  quality : Palette.Quality t.charge t.charge t.fee (palette f 0)
  ready : Ready P t.wide f
  token : Token t f

/-- Arithmetic for portfolio criteria. -/
structure Balanced (t : Toll) : Prop where
  wide_nonneg : 0 ≤ t.wide
  wide_le : t.wide ≤ t.charge
  fee_le : t.fee ≤ t.charge

/-- Default weather. -/
abbrev broad (t : Toll) : Weather ρ := iso (1000*t.charge)

/-- Augment default weather. -/
abbrev plus (t : Toll) (E : Weather ρ) : Weather ρ := broad t ∪ E

/-! ### Standalone ruling -/

variable {P Q : Weather ρ} {t : Toll} {f : (ρ → K) → Ruling}

theorem Admitted.sub (h : Admitted P t f) (s : Q ⊆ P) : Admitted Q t f :=
  ⟨h.quality, h.ready.sub s, h.token⟩

theorem Admitted.standard (h : Admitted P t f) (ht : Balanced t) :
    Standard t.charge f where
  nonneg := h.quality.nonneg
  chart := h.quality.chart ()
  warp := { h.quality.warp () with
    sec_g_inv := fun v l y z =>
      ((h.quality.warp ()).sec_g_inv v l y z).mono (neg_le_neg ht.fee_le) }

theorem Admitted.anchor [Tabs.Theory] [Finite ρ]
    (h : Admitted P t f) (ht : Balanced t) (hP : Weather.Valid P) :
    Anchor t (Air P) (fun _ => f) :=
  ⟨h.quality, h.ready.installed (h.standard ht) hP 0⟩

theorem Admitted.plus [Tabs.Theory] [Finite ρ] (h : Admitted P t f) (ht : Balanced t) :
    Admitted (plus t P) t f :=
  ⟨h.quality, (ready_iso (h.standard ht) ht.wide_le).union h.ready, h.token⟩

section
variable [Tabs.Theory] [Finite ρ] {r : Gear} {g : (ρ → K) → K4 → M4}
  {s : (ρ → K) → Stave K} {band : (ρ → K) → K4 → K} {m : (ρ → K) → Mast}

theorem Equipped.broad (h : Equipped t r g s band m) (ht : Balanced t)
    (hcharge : r.b = t.charge) :
    Solo (broad t) r t.wide g s m := by
  unfold Passport.broad
  rw [← hcharge]
  exact solo_iso h.quality h.mast (hcharge.symm ▸ ht.wide_le)

theorem Equipped.plus (h : Equipped t r g s band m) (ht : Balanced t)
    (hcharge : r.b = t.charge) (hs : Solo P r t.wide g s m) :
    Solo (plus t P) r t.wide g s m :=
  (h.broad ht hcharge).union hs

end

/-! ## Portfolio -/

variable [Forecast]

structure Portfolio (ρ : Type) where
  year : Year
  leaflet : Leaflet K
  base : (ρ → K) → K4 → M4
  stave : Year.Cell → (ρ → K) → Stave K
  band : Year.Cell → (ρ → K) → K4 → K
  mast : Year.Cell → (ρ → K) → Mast

abbrev gear (t : Toll) (year : Year) (leaflet : Leaflet K) (a : Year.Cell) (s : V → Stave K) :=
  t.gear year leaflet a (s 0).port (s 0).tiled

namespace Portfolio

variable (p : Portfolio ρ)

abbrev gear (t : Toll) (a : Year.Cell) := Passport.gear t p.year p.leaflet a (p.stave a)

abbrev ruling (a : Year.Cell) := Passport.ruling (p.stave a)

variable {p}

structure Valid (P : Weather ρ) (t : Toll) (p : Portfolio ρ) (cells : Finset Year.Cell) :
    Prop where
  leaflet : cells.Nonempty → p.leaflet.Good p.year
  each {a} : a ∈ cells → Equipped t (p.gear t a) p.base (p.stave a) (p.band a) (p.mast a)
  solo {a} : a ∈ cells → Solo P (p.gear t a) t.wide p.base (p.stave a) (p.mast a)
  pair {a b} : a ∈ cells → b ∈ cells → b < a → ∀ e,
    Against P t (p.gear t a) p.base (p.stave a) (p.mast a) (p.ruling b e)

/-- Checks against one ruling. -/
def Beats (P : Weather ρ) (t : Toll) (p : Portfolio ρ) (cells : Finset Year.Cell)
    (f : V → Ruling) : Prop :=
  ∀ a ∈ cells, Against P t (p.gear t a) p.base (p.stave a) (p.mast a) f

/-- Checks against another portfolio. -/
def After (P : Weather ρ) (t : Toll) (p : Portfolio ρ) (c : Finset Year.Cell)
    (q : Portfolio ρ) (d : Finset Year.Cell) : Prop :=
  ∀ b ∈ d, ∀ e, p.Beats P t c (q.ruling b e)

variable {q : Portfolio ρ} {c c' d d' : Finset Year.Cell}

theorem Beats.sub (h : p.Beats P t c f) (s : Q ⊆ P) : p.Beats Q t c f :=
  fun a ha => (h a ha).sub s

theorem Beats.mono (h : p.Beats P t c f) (s : c' ⊆ c) : p.Beats P t c' f :=
  fun a ha => h a (s ha)

theorem After.sub (h : p.After P t c q d) (s : Q ⊆ P) : p.After Q t c q d :=
  fun b hb e => (h b hb e).sub s

theorem After.mono (h : p.After P t c q d) (sc : c' ⊆ c) (sd : d' ⊆ d) :
    p.After P t c' q d' :=
  fun b hb e => (h b (sd hb) e).mono sc

theorem Valid.sub (h : p.Valid P t c) (s : Q ⊆ P) : p.Valid Q t c where
  leaflet := h.leaflet
  each := h.each
  solo ha := (h.solo ha).sub s
  pair ha hb o e := (h.pair ha hb o e).sub s

theorem Valid.mono (h : p.Valid P t c) (s : c' ⊆ c) : p.Valid P t c' where
  leaflet hne := h.leaflet (hne.mono s)
  each ha := h.each (s ha)
  solo ha := h.solo (s ha)
  pair ha hb := h.pair (s ha) (s hb)

theorem valid_empty : p.Valid P t ∅ := by constructor <;> simp

theorem beats_empty : p.Beats P t ∅ f := by simp [Beats]

theorem after_empty : p.After P t c q ∅ := by simp [After]

theorem empty_after : p.After P t ∅ q d := fun _ _ _ => beats_empty

theorem Valid.admitted (h : p.Valid P t c) {a} (ha : a ∈ c) (e) :
    Admitted P t (p.ruling a e) :=
  let hf := (h.each ha).quality
  let hv := (hf.legal 0).valid
  let hb := hv.cost_nonneg.trans hv.cost_le
  ⟨⟨le_refl 0, hb, hb, hv.cost_nonneg, fun _ => (hf.wing e).chart, fun _ => (hf.wing e).warp⟩,
    (h.solo ha).ready e, (h.each ha).token e⟩

theorem Valid.guard (h : p.Valid P t c) {a} (ha : a ∈ c) :
    Glass.Guard (p.gear t a) (p.leaflet.tau a) p.base (p.stave a) (p.band a) :=
  let hl := h.leaflet ⟨_,ha⟩
  ⟨(h.each ha).quality, hl.knob_pos .., hl.knob .., (h.each ha).good⟩

def soil (p : Portfolio ρ) (a : Year.Cell) : Soil Unit ρ where
  stave z := p.stave a z.2
  base z := p.base z.2
  mast z := p.mast a z.2
  port := (p.stave a 0).port
  tiled := (p.stave a 0).tiled

theorem Valid.aura (h : p.Valid P t c) {a} (ha : a ∈ c) :
    (p.soil a).Aura t := (h.each ha).token

variable [Tabs.Theory] [Finite ρ]

theorem Valid.firm (h : p.Valid P t c) {a} (ha : a ∈ c) (hP : Weather.Valid P) :
    (p.soil a).Firm t p.year p.leaflet a (Air P) where
  valid := ((h.each ha).quality.legal 0).valid
  stave _ := (h.each ha).quality
  mast _ := (h.each ha).mast
  stocked := (h.solo ha).stocked (h.each ha).quality (h.each ha).mast hP
  installed e := (h.solo ha).installed (h.each ha).quality hP e 0

theorem Valid.against (h : p.Valid P t c) {a} (ha : a ∈ c) (hP : Weather.Valid P)
    (ht : Balanced t) (hf : Admitted P t f)
    (cross : Against P t (p.gear t a) p.base (p.stave a) (p.mast a) f) (band) :
    (p.soil a).Against t p.year p.leaflet a (Air P) (palette f band) :=
  cross.against (h.solo ha) (h.each ha).quality (h.each ha).mast
    hP (hf.standard ht) ht.wide_nonneg ht.wide_le

end Portfolio

omit [Zoom] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Toll.Valid.balanced {y u} (h : t.Valid y u) :
    Balanced t := by
  have hlt : c 60 ≤ c 72 :=
    (Slot.lt_step _).le.trans (c_step (by decide) (by decide) (by decide))
  have hw : t.wide ≤ t.charge := calc
    _ ≤ t.fee * c 72 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlt) h.fee_nonneg
    _ ≤ u := h.start
    _ ≤ _ := (le_add_of_nonneg_right (mul_nonneg h.fee_nonneg (Nat.cast_nonneg _))).trans
      (h.finish.trans h.cap)
  exact ⟨mul_nonneg h.fee_nonneg (Nat.cast_nonneg _), hw,
    (le_mul_of_one_le_right h.fee_nonneg (Nat.one_le_cast.mpr (c_pos (by decide)))).trans hw⟩

end Silo.Passport

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
