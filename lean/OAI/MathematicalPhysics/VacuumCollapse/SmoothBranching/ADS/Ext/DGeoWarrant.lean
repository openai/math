module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.DGeoMeasure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Skein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Facing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportPortfolio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Ordinary annular pens: geometry verification

Ordinary pens with short-chord geometry (ADS dann), as used in
the exterior WKB pass. Assume the wiring of these pens in one year
(`Vintage`); we want to see them as ordinary pens fitting the WKB
ops and solver criteria.

* `Stamp`: placement, symmetry, equivariance (including comparing
  crops), placement also with changes of observer.
* In particular pens have the `Skein` structure for testing crossings.
* `Posted`: checks on **families**, both with and without changes of
  observer. Geometry licensing as ordinary pens given basic criteria
  (`Tender`: schedule of tolls, nominal metric). Weather-dependent
  test given width criteria (`ProbeFee`).
* `Warrant`: given wiring, get these verifications.

## Mileage for the pens

* The pen's year `z` sets its geometry widths, by row.
* The mileage year `y` sets the analytic tolls available for that geometry.

We can afford all rows for `y = z`; for `y` the previous year we can
still afford the H row using the crop.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Slip
open ZoomCalc D.Geo

variable [Request] [Design] [Forecast] [Zoom]

/-- Overhead on the sharp pose fees; margin for bandwidth. -/
abbrev yaw (s : Slip) : ℝ := s.x / s.oldPage.v 244.85

/-- Tile pitch budget (not the pitch of the annular rays). -/
abbrev tone (s : Slip) (a : Year.Cell) : ℝ := s.year.pen a 20000

abbrev dGear (s : Slip) (t : Toll) (a : Year.Cell) : Stave.Gear :=
  t.gear s.year s.leaflet a (1/10) false

structure Paid (s : Slip) (t : Toll) (crop : Bool) (a : Year.Cell) : Prop where
  gear : (s.dGear t a).Valid
  charge : 100 * (row a).cut s crop ≤ t.charge
  η : 1000 * s.annulusFee ≤ t.η

namespace Sequence

variable {s : Slip} (h : s.Sequence) {t : Toll} {u : ℝ} {y : Year}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.gear_valid
    (hx : y.x ≤ s.x) (ht : t.Valid y u) (a : Year.Cell) :
    (s.dGear t a).Valid := by
  have b : t.η ≤ t.charge := ht.η.le.trans (le_trans (by eprice [y.pos]) ht.charge_min)
  have f := ht.fee_nonneg
  refine { η_nonneg := f.trans ht.fee_max
           cost_nonneg := f
           offset_nonneg := f
           cap_nonneg := (add_nonneg ((mul_nonneg f (Nat.cast_nonneg _)).trans ht.start)
             (mul_nonneg f (Nat.cast_nonneg _))).trans ht.finish
           η_le := b
           cost_le := ht.fee_max.trans b
           offset_le := ht.fee_max.trans b
           cap_le := ht.cap
           lt_pitch := ?_
           lt_stitch := ?_
           port_pos := show 0 < (1/10 : K) by norm_num
           port_le := le_rfl
           port_low := ?_ }
  · change 10 ^ 6 * t.charge < s.year.pen a 20000
    have i : t.charge ≤ s.year.charge :=
      ht.charge_max.trans (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
    apply lt_of_lt_of_le _ (s.year.width_bounds (Year.penPage a) 20000).1
    eprice [s.year.pos, i]
  · change 10 ^ 6 * s.year.pen a 20000 < _
    apply lt_of_lt_of_le _ (s.year.width_gap (Year.penPage a) 20000 45000)
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (by eprice []) (s.year.width_pos _ _)
  · have p := (ExactPrice.real (by norm_num : (1/10 : ℝ) ≠ 0)).low
    rw [map_div₀,map_one,map_ofNat] at p
    exact p.mono f

private theorem cost_page (s : Slip) : s.annulusFee ≤ s.x / s.page.v 245 :=
  div_le_div_of_nonneg_left s.pos.le (Nat.cast_pos.mpr (s.page.pos (by decide)))
    (le_self_pow₀ (by eprice []) (by decide))

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.paid_of (ht : t.Valid s.year u)
    {crop a} (hc : 100 * (row a).cut s crop ≤ t.charge) : s.Paid t crop a where
  gear := gear_valid le_rfl ht _
  charge := hc
  η := by
    rw [ht.η]
    change _ ≤ s.x / s.page.v 244.9
    exact (mul_le_mul_of_nonneg_left (cost_page s) (by norm_num : (0:ℝ) ≤ 1000)).trans
      (by eprice [s.pos])

include h

theorem paid (ht : t.Valid s.year u) (hc : s.x * c 69 ≤ t.charge)
    (crop : Bool) (a : Year.Cell) : s.Paid t crop a :=
  Slip.paid_of ht (by eprice [s.pos,(h.cut_bounds (row a) crop).2,hc])

theorem old_le : s.old ≤ s.x :=
  h.rate.ge.trans' (le_mul_of_one_le_right h.old_pos.le
    (Nat.one_le_cast.mpr s.oldPage.one_lt_ratio.le))

theorem paid_old (ha : s.age ≠ 0) (hx : s.old = y.x) (hm : s.oldPage = y.menu)
    (ht : t.Valid y u) (hc : y.x * c 69 ≤ t.charge) {a} (hr : row a = .high) :
    s.Paid t true a where
  gear := gear_valid (hx.ge.trans h.old_le) ht _
  charge := by
    rw [hr, Row.cut_eq (fun _ => rfl), Row.fee, Slip.dialPrices,
        show (s.age == 0) = false by simpa using ha]
    change 100 * (2 * ((2 * (s.old * c 63)) / 2)) ≤ _
    rw [hx]
    exact le_trans (by eprice [y.pos]) hc
  η := by
    have v := (cost_page s).trans (div_le_div_of_nonneg_left s.pos.le
      (Nat.cast_pos.mpr (s.oldPage.pos (by decide))) (Nat.cast_le.mpr (h.page.le 245)))
    apply (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 1000)).trans
    rw [h.rate,ht.η,hm,hx]
    eprice [y.pos]

theorem wide (ht : t.Valid s.year u) : 1e10 * t.wide ≤ s.yaw := by
  have e : t.fee ≤ s.x / s.oldPage.v 244.9 :=
    (ht.fee_max.trans ht.η.le).trans <| div_le_div_of_nonneg_left s.pos.le
      (Nat.cast_pos.mpr (s.oldPage.pos (by decide +kernel)))
      (Nat.cast_le.mpr (h.page.le 244.9))
  eprice [s.pos,e]

theorem wide_old (hx : s.old = y.x) (hm : s.oldPage = y.menu)
    (ht : t.Valid y u) : 1e10 * t.wide ≤ s.yaw := by
  rw [yaw,h.rate,hx,hm]
  eprice [y.pos,ht.fee_max.trans ht.η.le]

theorem yaw_bounds :
    1e8 * s.dialPrices.χ ≤ s.yaw ∧ s.yaw ≤ s.dialPrices.pi := by
  rw [s.prices_chi]
  refine ⟨by eprice [s.pos], le_trans ?_ h.room_pitch.le⟩
  rw [s.prices_room]
  eprice [s.pos]

end Sequence
end Slip
end

/-! ## Placement, weather, symmetries -/

namespace D.Geo
open ZoomCalc DSL Wing Silo Silo.Passport Silo.Tabs Rotate

section
variable [Request] [Design] [Forecast] [Zoom]
variable {v : Vintage} {ρ : Type}

/-- Setting the widths on the coil. -/
def Layout.skein (l : Layout v) (crop : Bool) (a : Year.Cell) (e : Bool) : Skein :=
  ⟨l.coil crop a e, (row a).cut v.slip crop, v.slip.yaw⟩

/-- Distinct across years by length alone. -/
theorem Layout.distinct_old {v' : Vintage} (l : Layout v) (l' : Layout v')
    (ha : v'.slip.age ≠ 0) (hx : v'.slip.old = v.slip.x)
    (he : v'.ann = v.ann) (h : v.slip.Sequence)
    (crop crop') (a) {b} (hb : row b = .high) (e e') :
    (l.skein crop a e).Distinct (l'.skein crop' b e') where
  same := he.symm
  split eq := by
    change (row a).fee v.slip = (row b).fee v'.slip at eq
    rw [hb, Row.fee, Slip.dialPrices, show (v'.slip.age == 0) = false by simpa using ha] at eq
    change (row a).fee v.slip = 2 * (v'.slip.old * c 63) / 2 at eq
    rw [hx] at eq
    exact False.elim <| ((h.fee_bounds (row a)).2.trans_lt
      (by eprice [v.slip.pos] : 5 * v.slip.x < 2 * (v.slip.x * c 63) / 2)).ne eq

/-- Input for the solver geometry check: schedule of tolls
and nominal, for a family of pens. -/
structure Tender (l : Layout v) (crop : Bool) (a : Year.Cell)
    (s : (ρ → K) → Stave K) (g : (ρ → K) → K4 → M4) (t : Toll) : Prop where
  paid : v.slip.Paid t crop a
  healthy (z x) : Healthy (g z x)
  uniform : UniformZ t.charge (Function.uncurry g)
  inv : UniformZ t.charge (fun z : (ρ → K) × K4 => (g z.1 z.2)⁻¹)
  agrees (e) : (l.skein crop a e).Agrees (fun z => (s z).wing e) g

/-- Additional criteria when testing at precise rates: width
budget, fairness at encounters and nominal-field test. -/
structure ProbeFee (l : Layout v) (crop : Bool) (a : Year.Cell)
    (s : (ρ → K) → Stave K) (g : (ρ → K) → K4 → M4) (t : Toll)
    (P : Weather ρ) (W σ : ℝ) : Prop where
  valid : Weather.Valid P
  width : 0 ≤ W
  yaw : 0 ≤ σ
  limit : 10 * (W + 2 * σ) ≤ v.slip.yaw
  fair (e) : (l.skein crop a e).Fair (fun z => (s z).wing e) P (W + 2 * σ) t.charge
  nominal : ∀ q ∈ P \ iso (1000 * t.charge),
    Solid q.scale (fun i => g (q.visit i).1 (q.visit i).2)

/-- Placement and checks for the solver and the probing geometry. -/
structure Posted (l : Layout v) (crop : Bool) (a : Year.Cell)
    (s : (ρ → K) → Stave K) : Prop where
  port (z) : (s z).port = 1 / 10
  tiled (z) : (s z).tiled = false
  sail (z) : (s z).sail = ⟨0,0⟩
  gear (t) : Passport.gear t v.slip.year v.slip.leaflet a s = v.slip.dGear t a
  holds (z e) : (l.skein crop a e).Holds ((s z).wing e)
  equip {g t} : Tender l crop a s g t →
    Equipped t (Passport.gear t v.slip.year v.slip.leaflet a s)
      g s (fun _ _ => bandK v.slip) (fun _ => ⟨0,0⟩)
  bill {g t P W σ} : Tender l crop a s g t → ProbeFee l crop a s g t P W σ →
    Skein.Bill (l.skein crop a) P (Passport.gear t v.slip.year v.slip.leaflet a s)
      W σ g s (fun _ => ⟨0,0⟩)

/-- Depth range even for the light apertures. -/
abbrev Vintage.ballast (v : Vintage) (a : Year.Cell) : Set K :=
  Set.Icc (-0.25 * (row a).diam v.dial) (1.2 * (row a).diam v.dial)

variable [Widget]

/-- Solver checks on families, placement, comparison across observers
and across crops. -/
structure Stamp (l : Layout v) (cut : Bool) (a : Year.Cell) : Prop where
  spun (e) : (l.skein cut a e).Spun
  holds (e) : (l.skein cut a e).Holds ((v.stave cut a).wing e)
  /-- Families without observer change. -/
  dry (ρ : Type) [Finite ρ] : Posted l cut a (fun _ : ρ → K => v.stave cut a)
  /-- Family with observer changes. -/
  sky : Posted l cut a (Passport.stave (fun _ => v.stave cut a))
  az {f : K} : f ≠ 0 → IntK f⁻¹ → ∀ μ,
    FacingAz (v.slip.tone a) (v.slip.leaflet.ratio a) μ v.hall.mz f
      (fun _ => v.stave cut a) (fun _ _ => bandK v.slip)
  flip : v.lane = .main →
    Facing (v.slip.tone a) (v.slip.leaflet.ratio a) Set.univ Iso.rev true true
      (v.stave cut a) (v.stave cut a) (fun _ => bandK v.slip) (fun _ => bandK v.slip)
  crop : row a = .high → ∀ crop',
    Facing (v.slip.tone a) (v.slip.leaflet.ratio a)
      {x | Lap v.dial.W (1e-6 * v.dial.W) (v.ann.level x)} Iso.ident false false
      (v.stave cut a) (v.stave crop' a) (fun _ => bandK v.slip) (fun _ => bandK v.slip)
  legal {e w} : (l.skein cut a e).Holds w → w.chart.Legal
  bound {e w} : (l.skein cut a e).Holds w → ∀ {x}, 0 < w.chart.pad x →
    v.ann.level x ∈ v.ballast a ∧
      ∃ q ∈ v.ann.pocketBand, v.ann.pocketChart q = x ∧ q 2 = v.ann.level x
  glint {e u} : 0 < (l.skein cut a e).wing.chart.light u →
    (l.skein cut a e).pocket u 2 ∈ v.ballast a
  light {e w w'} : (l.skein cut a e).Holds w → (l.skein cut a e).Holds w' →
    ∀ t z, LightMatch (Iso.az t z) Set.univ w.chart w'.chart
  twin {e w w'} : (l.skein cut a e).Holds w → (l.skein cut a e).Holds w' →
    Room.Marshal.TwinDeck w w'
end

/-- Contract to verify the ordinary pens. -/
class Warrant : Prop where
  stamp : ∀ [Request] [Design] [Forecast] [Widget] [Zoom] {v : Vintage} (w : Wiring v)
    (crop) {a}, a ∈ v.cells → Stamp w.toLayout crop a
  distinct : ∀ [Request] [Design] [Forecast] [Widget] [Zoom] {v : Vintage} (w : Wiring v)
    (crop crop') {a b}, a ∈ v.cells → b ∈ v.cells → a ≠ b →
    ∀ e e', (w.skein crop a e).Distinct (w.skein crop' b e')

variable [Request] [Design] [Forecast] [Zoom] [Widget] {v : Vintage}

namespace Wiring
export Warrant (stamp distinct)

theorem spun [Warrant] (w : Wiring v) (crop) {a} (ha : a ∈ v.cells) (e) :
    (w.skein crop a e).Spun :=
  (w.stamp crop ha).spun e

end Wiring

namespace Stamp
variable {l : Layout v} {crop : Bool} {a} (h : Stamp l crop a)
include h

theorem child {e x y} (leg : (l.skein crop a e).Leg x y) : y 2 ∈ v.ballast a := by
  obtain ⟨z,_,s⟩ := leg.steps
  obtain ⟨l,i,j,hp,_,eq,_,_⟩ := s 0 0
  have := h.glint hp
  rw [eq, Pi.add_apply] at this
  change y 2 + 0 ∈ v.ballast a at this
  rwa [add_zero] at this

open Pen.Glass in
/-- Band and speed match for arbitrary changes of observer on this pen.
Valid even with different nominals because untiled. -/
theorem glass {s s' : Stave K}
    (holds : ∀ e, (l.skein crop a e).Holds (s.wing e))
    (holds' : ∀ e, (l.skein crop a e).Holds (s'.wing e))
    (flag : s.sail.flag = 0) (flag' : s'.sail.flag = 0)
    (t z τ) (g g') (b : K) :
    BandMatch (.az t z) Set.univ τ false g g' s s' (fun _ => b) (fun _ => b) := by
  intro x hx j
  cases j with
  | none =>
    intro _ _ hp
    change 1/8 ≤ s.sail.flag _ ∨ 1/8 ≤ s'.sail.flag _ at hp
    rw [flag,flag',Pi.zero_apply,Pi.zero_apply] at hp
    norm_num at hp
  | some e =>
    simp only [Option.map_some, show wingPerm false e = e from Bool.xor_false e]
    intro hp
    obtain ⟨he, hv⟩ := (h.light (holds e) (holds' e) t z).gate_velocity
      (τ := τ) (g := g) (g' := g') (h.legal (holds e)) (h.legal (holds' e)) hx hp
    refine ⟨he,?_⟩
    rw [indexSign,one_smul]
    exact ⟨trivial,hv⟩

end Stamp
end D.Geo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
