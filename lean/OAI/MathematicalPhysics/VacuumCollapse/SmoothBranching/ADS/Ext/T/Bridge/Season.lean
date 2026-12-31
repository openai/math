module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Freeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Slide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Curtain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllCRTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Preview
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The actual season

Here we choose the metrics and backdrop data after the final campaigns
(`Freeze`). This realizes the anchor/geometry interface and supplies
ingredients for iteration.

* `Breeze`: elliptic far width.
* Fees (`Pays`): sharp low derivatives by taking them piecewise.
* `Kitchen`: preparing all metrics, signing off (`Signature`) and
  stocking the scenery (`Pantry`). Here for assembly convenience we
  parameterize by **arbitrary** gates (`Signposts`). The background
  itself is ready. `Dressed` records the choices on main.
* `Origin`: backdrop checked and source estimates, carried even
  through late years. Thus also `Root` and `Stock`, the resources.
* `Farm`: realizing the backdrop specifications. Recalling support
  estimates to leave margins.
* Preview: feeding the exterior pilot via the main solution retained
  on an extended belt.

Solstice and Fill.Full will be obtained elsewhere once we construct
the gate marks.
-/

/-!
## Far widths after the freeze

Geometric separation from all sources in a single criterion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix KArith
section

open ZoomCalc Ell J.Anchor Glide Stage

open Annual Ultra

variable [Request] [Design] [Block]

/-- Clear of the cluster on a disc of width p. -/
structure Air (p : ℝ) (x : KV 4) : Prop where
  nonneg : 0 ≤ p
  narrow : p ≤ sVal
  low : Low p (Opening.dist x)

variable {x y : KV 4} {p w : ℝ}
namespace Air

lemma screw [Screw.Theory] (h : Air p x) (c : Screw K) : Air p (c.map x) :=
  ⟨h.nonneg, h.narrow, by
    rw [Opening.dist, Screw.Theory.zoom.radius, Screw.Theory.zoom.height]
    exact h.low⟩

lemma patch (h : Air p x) : Patch hZ p x := by
  rcases le_or_gt hVal (4*p) with v|v
  · exact .inl ((ExactPrice.mon _).low.mono v)
  right
  by_contra! g
  have r : High p (Atlas.rad-3) := by
    rw [Atlas.rad, add_sub_cancel_left]; zprice [v]
  exact h.low (((not_not.mp g.1).sub_trans r.sub_symm).abs.add (not_not.mp g.2).abs)

end Air

lemma high_rad_sub [AxK.Theory] (h : High p (x-y)) : High p (AxK.srad x - AxK.srad y) :=
  let ⟨q, r, t⟩ := h
  ⟨q, r, AxK.price_srad_sub t⟩

variable [Ridge] [Loop]
section
variable [GenericTheory] [Belt.Geometry] [Atlas.Geometry]

lemma Water.cluster (h : Water x) :
    High sVal (AxK.srad x-Atlas.rad) ∧ High sVal (x 3) := by
  obtain ⟨l, h⟩ := h
  let b := Belt.base l
  let Z := b.find x
  have box : Price 0 Z := fun i =>
    (Price.ofNat 2).of_abs_le (((Cart.size_le_iff.mp h.box).2 ⟨i, ()⟩).trans (le_abs_self _))
  have D : Price DVal b.mag.D := Price.mon _
  have m : Atlas.mer (b.x Z) ∈ disc sVal (Atlas.mer 0) :=
    (Atlas.Geometry.mer_disc (by price []) (show 0 ∈ Mer.thin from Shadows.zero)).mapsTo
      (by
        rw [mem_disc, sub_zero, Belt.x, Belt.origin, Belt.len]
        apply Price.high _ (show sVal < DVal by price [])
        apply Price.add
        · intro i
          fin_cases i
          · change Price _ (b.mag.D * _)
            zprice [D]
          · exact Price.zero
        · zprice [box, D])
  rw [Atlas.mer_zero] at m
  have mer : High sVal (b.toPolar Z - vec2 Atlas.rad 0) := mem_disc.mp m
  have r : High sVal (b.toPolar Z 0 - Atlas.rad) := mer.apply 0
  have lat : High sVal (b.toPolar Z 1 - 0) := mer.apply 1
  have s : High sVal (K.sin (b.toPolar Z 1)) := by
    simpa only [K.sin_zero, sub_zero] using lat.of_abs_le (K.abs_sin_sub_sin_le ..)
  have p : Price 0 (b.toPolar Z 0) := by
    rw [← sub_add_cancel (b.toPolar Z 0) Atlas.rad]
    unfold Atlas.rad at *
    zprice [r]

  obtain ⟨t, y, e⟩ := h.send
  rw [← e, (map_base.reg _).srad_send t y h.fits]
  exact ⟨r, show High sVal (b.toPolar Z 0 * K.sin (b.toPolar Z 1)) by zprice [p, s]⟩

lemma Air.dry [AxK.Theory] (h : Air p x) (m : y ∈ disc p x) : ¬Water y := by
  intro k
  obtain ⟨r, z⟩ := k.cluster
  have v := (mem_disc.mp m).sub_symm
  have t : High p (x 3) := (sub_add_cancel (x 3) (y 3)) ▸ (v.apply 3).add (z.mono h.narrow)
  exact h.low (((high_rad_sub v).sub_trans (r.mono h.narrow)).abs.add t.abs)

end

section
omit [Ridge] [Loop]

/-- Width control (before stitching). -/
def Breeze (w : ℝ) (f : KFieldM) :=
  ∀ {x}, x ∈ kBelt → ∀ {p}, 0 ≤ p → (w ≤ p ∨ Air p x) → Hol f (disc p x)

namespace Breeze

variable {f g : KFieldM}

lemma add (b : Breeze w f) (c : Breeze w g) : Breeze w (f+g) :=
  fun h _ s k => (b h s k).add (c h s k)

lemma widen (b : Breeze w f) {v} (e : w ≤ v) : Breeze v f :=
  fun h _ s k => b h s (k.imp_left e.trans)

variable [AxK.Theory]

lemma pad [TransferTheory] (hp : 0 ≤ p) (hf : x ∈ kBelt → Hol f (disc p x)) :
    Hol (Hem.padZ f) (disc p x) := by
  by_cases k : x ∈ kBelt
  · exact ((Hem.fabric_hol x).mono (disc_anti hp)).smul (hf k)
  · refine (Hol.const 0).congr ?_
    intro y h
    rw [Hem.padZ, Hem.off (kBelt_disc_compl k (disc_anti hp h)), zero_smul]

lemma stitch [TransferTheory] (b : Breeze w f) (hp : 0 ≤ p) (h : w ≤ p ∨ Air p x) :
    Hol (Hem.stitchZ f) (disc p x) :=
  (Hol.const _).add (pad hp (fun k => (b k hp h).sub (.const _)))

open Screw.Theory
variable [Screw.Theory] {c : Screw K}

lemma screw (m : c.Mild) (k : x ∈ kBelt) (hp : 0 ≤ p)
    (h : Hol f (disc p (c.map x))) : Hol (c.pull f) (disc p x) :=
  have j := (hol_jet m.b x).mono (disc_anti hp)
  have a := (hol_map m.b x).mono (disc_anti hp)
  (j.transposeZ.mul (h.comp a (map_disc hp m (Deck.sp_price k)))).mul j

lemma pull (b : Breeze w f) (m : c.Mild) : Breeze w (c.pull f) :=
  fun k _ hp h => screw m k hp (b (Deck.round_belt.map _ k) hp (h.imp_right (fun i => i.screw _)))

end Breeze
end

variable [GenericTheory] [Belt.Geometry] [Atlas.Geometry] [AxK.Theory]
variable [KRespond]

lemma Works.breeze [LightTheory] [SlideTheory] {g} (v : Works w g) (a : FromWater g) :
    Breeze w g.metric := by
  rintro x k p hp (b|h)
  · exact ((LightTheory.sol v.light).hol x k).mono (disc_anti b)
  · exact SlideTheory.hol v.light hp k h.patch
      ((Hol.const 0).congr (fun _ m => (of_not_not (fun j => h.dry m (a.S _ j))).symm))
      ((Hol.const 0).congr (fun _ m => (of_not_not (fun j => h.dry m (a.H _ j))).symm))

lemma Fire.Lit.breeze [Ridge.Valid] [Loop.Layout] [Radii.Spec] [RawFamily]
    [Screw.Theory] [ArcTheory] [FourierTheory] {a : Fire} (g : a.Lit) (j) :
    Breeze Turn.speed (a.spark j) := by
  rintro x _ p _ (b|h)
  · exact ((g.uniform j).hol x).mono (disc_anti b)
  · exact (Hol.const 0).congr (fun _ m => (of_not_not (fun k => h.dry m ⟨_, (g.live k).toHalo⟩)).symm)

end

/-!
## Fee schedule

Charging three derivatives to each feather separately recovers
the sharp bounds. The enormous width losses in the bridge need not
be borne by the much bigger naked correction.
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open Annual Hem

variable [Request] [Design] [Block]

abbrev original := KerrK.bl Atlas.spin

/-- Expense for each piece, relative to its widest affordable scale.
We include here the low derivatives of the final, padded correction. -/
structure Pays (l : Lane) (f : KFieldM) : Prop where
  price : ∀ x ∈ kBelt, Price (2*hVal) (f x)
  pad (x) : HolAt (padZ f) x
  charge (x) (n : ℕ) : n ≤ 3 → ∀ z, Price 0 z →
    Price (2*hVal - n*cost l) (iterZ n (padZ f) x z)

/-- The K-side criteria before stitching to Minkowski. -/
structure Lightly (l : Lane) (v : KFieldM) : Prop where
  pays : Pays l (v-original)
  breeze : Breeze (wage l) v

variable {l : Lane} {f g : KFieldM} {p w : ℝ}

lemma pad_price (h : ∀ x ∈ kBelt, Price p (f x)) (x) : Price p (padZ f x) := by
  by_cases k : x ∈ kBelt
  · have a : Price 0 (fabricZ x) := .smoothTransition _
    exact (a.smul (h x k)).mono (by rw [zero_add])
  · rw [padZ, Hem.off k, zero_smul]; exact .zero

lemma pad_add (f g : KFieldM) : padZ (f+g) = fun x => padZ f x + padZ g x :=
  funext fun _ => smul_add ..

lemma stitch_sub (f g : KFieldM) : stitchZ f - stitchZ g = padZ (f-g) := by
  rw [stitchZ, stitchZ, add_sub_add_left_eq_sub]
  funext x
  simp only [Pi.sub_apply, padZ]
  rw [← smul_sub, sub_sub_sub_cancel_right]

variable [AxK.Theory] [TransferTheory]

open Ultra in
open scoped Matrix.Norms.Elementwise in
lemma Lightly.opening (h : Lightly l f) {m : Hy ℝ} {r : Hy FieldM}
    (u : Ultra.Ev (Finish l m r)) (d : ∀ x, DrawsAt (stitchZ f) r x) :
    Opening l m (stitchZ f) r where
  finish := u
  draws := d
  hol _ := Breeze.stitch h.breeze (by cases l <;> simp only [wage] <;> price []) (.inl le_rfl)
  charge x n k := by
    rw [kref, stitch_sub]; exact h.pays.charge x n k
  crisp p hp k i := Breeze.stitch h.breeze hp (.inr ⟨hp, (by rwa [one_mul] at k), i⟩)
  close x := by
    rw [one_mul, kref, ← Pi.sub_apply, stitch_sub]
    exact pad_price h.pays.price _

variable [ArcTheory]

omit [AxK.Theory] [TransferTheory] in
lemma Pays.add (a : Pays l f) (b : Pays l g) : Pays l (f+g) where
  price _ h := (a.price _ h).add (b.price _ h)
  pad x := by rw [pad_add]; exact (a.pad x).add (b.pad x)
  charge x n k z h := by
    rw [pad_add, (a.pad x).iterZ_add (b.pad x)]
    exact (a.charge x n k z h).add (b.charge x n k z h)

/-- Affine fee: compare endpoints (zero and three derivatives). -/
lemma Feather.pays (a : Feather w p f) (e : 0 ≤ w)
    (s : 2*hVal ≤ p) (t : 2*hVal - 3*cost l ≤ p - 3*w) :
    Pays l f :=
  have h (x) : Hol (padZ f) (disc w x) := Breeze.pad e (a.width x)
  { price := fun _ k => (a.price _ k).mono s
    pad := fun x => ⟨_, h x⟩
    charge := fun x n k z hz =>
      ((h x).price_iterZ_disc' (fun _ _ => pad_price a.price _) mem_disc_self n hz).mono
        (by interval_cases n <;> karith [s, t]) }

section
omit [TransferTheory] [ArcTheory]

variable [Screw.Theory] {c : Screw K}

lemma Feather.pull (a : Feather w p f) (e : 0 ≤ w) (m : c.Mild) :
    Feather w p (c.pull f) :=
  ⟨fun _ k => Breeze.screw m k e (a.width _ (Deck.round_belt.map _ k)),
    fun _ k => Deck.pull_price m k (a.price _ (Deck.round_belt.map _ k))⟩

end

variable [KerrK.Theory]

namespace Original
omit [TransferTheory] [ArcTheory]

variable {x : KV 4}

omit [AxK.Theory] [KerrK.Theory] in
lemma spin : |Atlas.spin| ≤ 1/2 :=
  (Opening.small (Opening.spin.high (by price []))).le.trans (by karith)

omit [AxK.Theory] [KerrK.Theory] in
lemma radius (h : x ∈ kBelt) : 2.1 ≤ AxK.srad x := by karith [(kBelt_margin h).1]

omit [AxK.Theory] in
lemma price (h : x ∈ kBelt) : Price 0 (original x) :=
  KerrK.price_bl spin (radius h)

omit [AxK.Theory] in
lemma toric (h : x ∈ kBelt) : AxK.ToricAt original x :=
  KerrK.toric_bl ⟨spin.trans_lt (by karith), (KerrK.rplus_le _).trans_lt (by karith [radius h])⟩

omit [AxK.Theory] in
lemma hol (h : x ∈ kBelt) : Hol original (disc 0 x) := by
  have k : Hol (fun y => (Atlas.spin, y)) (disc 0 x) := (Hol.const _).pair .id
  have m : Set.MapsTo (fun y => (Atlas.spin, y)) (disc 0 x) (disc 0 (Atlas.spin, x)) := fun y m =>
    High.pair (show High 0 (Atlas.spin - Atlas.spin) by rw [sub_self]; exact .zero) (mem_disc.mp m)
  have q := (KerrK.hol_bl spin (radius h)).comp k m
  exact q

variable [Screw.Theory] {c : Screw K}
open Screw.Theory
open scoped Matrix

lemma roll (m : c.Mild) (e : Screw.Close (2*hVal) c 1) :
    Feather 0 (2*hVal) (c.pull original - original) := by
  refine ⟨fun _ k => (Breeze.screw m k le_rfl (hol (Deck.round_belt.map _ k))).sub (hol k), ?_⟩
  intro x k
  let d : Screw K := 1
  have a (u : Screw K) := u.pull_toro (toric k) (fun _ => toric (Deck.round_belt.time _ k))
  have h : original x = d.pullToro original x := by
    simpa only [d, zoom.pull_one] using a d
  have s := Deck.sp_price k
  have f : Price _ (c.roll x - d.roll x) := roll_close e s
  rw [Pi.sub_apply, h, a c, Screw.pullToro, Screw.pullToro]
  refine Price.sub_trans (b := (d.roll x)ᵀ * original x * c.roll x) ?_ ?_
  · rw [← sub_mul, ← sub_mul, ← Matrix.transpose_sub]
    exact ((f.transposeZ.mul (price k)).mul (roll_price m s)).mono (by simp)
  · rw [← mul_sub]
    have n : d.Mild := ⟨ExactPrice.one, .zero⟩
    exact (((roll_price n s).transposeZ.mul (price k)).mul f).mono (by simp)

end Original

omit [AxK.Theory] [TransferTheory] [ArcTheory] [KerrK.Theory] in
lemma slower (l : Lane) : hVal + s 310 ≤ cost l := by
  unfold cost; split <;> price []

variable [Forecast] [Ridge] [Loop] [Fleet]
variable [Radii.Spec] [RawFamily] [KRespond] [Freeze] [Solid]
variable [Round.Silver]

omit [AxK.Theory] [TransferTheory] [ArcTheory] in
lemma naked_fee : Feather (hVal+s 310) (2*hVal) (bare - original) :=
  ⟨fun x k => (Round.Silver.hol Solid.tuned x k).sub
      ((Original.hol k).mono (disc_anti (by price []))),
    Round.Silver.close Solid.tuned⟩

variable [Screw.Theory]

lemma Pair.pays (a : Pair bare f) {c : Screw K} (e : Screw.Close (2*hVal) c 1) (l) :
    Pays l (c.pull f - original) := by
  obtain ⟨u, v, i, j, rfl⟩ := a
  have h := slower l
  have m := Screw.Theory.mild (by price []) e
  have b : Pays l (c.pull bare - original) := by
    have a := naked_fee.pull (by price []) m
    rw [Screw.pull_sub] at a
    rw [← sub_add_sub_cancel _ (c.pull original)]
    exact (a.pays (by price []) le_rfl (by karith [h])).add
      ((Original.roll m e).pays le_rfl le_rfl (by price [h]))
  rw [Screw.pull_add, Screw.pull_add, add_sub_right_comm, add_sub_right_comm]
  exact (b.add ((i.pull (by price []) m).pays (by price []) (by price []) (by price [h]))).add
    ((j.pull (by price []) m).pays (by price []) (by price []) (by price [h]))

omit [AxK.Theory] [TransferTheory] [ArcTheory] [KerrK.Theory] [Forecast] [Loop] [Fleet] [Solid]
    [Round.Silver] [Screw.Theory] in
lemma Pair.nearby (a : Pair bare f) (x) (h : x ∈ kBelt) : Price (s 410) (f x - bare x) := by
  obtain ⟨u, v, i, j, rfl⟩ := a
  rw [Pi.add_apply, Pi.add_apply, add_assoc, add_sub_cancel_left]
  exact ((i.price x h).mono (by price [])).add ((j.price x h).mono (by price []))

variable [GenericTheory] [Belt.Geometry] [Atlas.Geometry] [LightTheory] [SlideTheory]

lemma lightly_main (b) : Lightly .main (latePlate b).metric := by
  refine ⟨?_, (Solid.main b).works.breeze (Solid.main b).water⟩
  simpa only [Screw.Theory.zoom.pull_one] using (Solid.expense b).pays (.refl _) .main

variable [Ridge.Valid]

omit [AxK.Theory] [TransferTheory] [ArcTheory] [KerrK.Theory] [Round.Silver] [Screw.Theory]
    [GenericTheory] [Belt.Geometry] [Atlas.Geometry] [LightTheory] [SlideTheory] in
lemma close_twist (j) : Screw.Close (2*hVal) (Freeze.fire.twist j) 1 :=
  Round.cog_close j (Solid.lit.quality.detune j)

lemma lightly_disk (j) : Lightly (.disk j) (Freeze.fire.hearth j) :=
  have m := Screw.Theory.mild (by price []) (close_twist j)
  ⟨Solid.stock.pays (close_twist j) _, Breeze.widen
    (Breeze.pull (Solid.disk.breeze Solid.waves) m) (by simp only [wage]; price [])⟩

lemma lightly_hot [Loop.Layout] [FourierTheory] (j) :
    Lightly (.disk j) (Freeze.fire.hearth j + Freeze.fire.spark j) := by
  refine ⟨?_, Breeze.add (lightly_disk j).breeze
    (Breeze.widen (Solid.lit.breeze j) (by simp only [wage, Turn.speed]; price []))⟩
  have k : Feather Turn.speed (2*hVal+2*τVal) (Freeze.fire.spark j) :=
    ⟨fun x _ => (Solid.lit.uniform j).hol x, fun x _ => Solid.lit.price j x⟩
  rw [add_sub_right_comm]
  exact (lightly_disk j).pays.add (k.pays (by unfold Turn.speed; price []) (by price [])
    (by simp only [cost, Turn.speed, reduceCtorEq, ↓reduceIte]; price []))

end

/-!
## The actual metrics

Here we choose the representatives. There are several combinations:
in particular, use the quiet metric also on the inner disk for
the quiet glider; through a satellite sleeve we only forecast. Both
facts are expressed in terms of `Table`, `Vista`, etc.
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open Ultra Annual Hem Warrant Silo
open Room.Station (Backdrop)
open Fill (Table Flask bed gate)
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Request] [Design] [Forecast] [Block]

/-- Exclusion marks for the satellites; constructed separately. -/
class Signposts [Request] [Design] [Forecast] [Block] where
  gate : Center → Hy (V 4 → ℝ)
  off : Hy (V 4 → ℝ)

section

variable [Vista] [Flask]

/-- Reference to the exclusion mark choice. -/
class Posted [Signposts] : Prop where
  gate (i) [UIdx] : gate i = Signposts.gate i
  off [UIdx] : Vista.off = Signposts.off

class Pantry [Table] : Prop where
  screws (i) : Ev (centered (Table.screw i))
  opening (l) : Opening l (wind l) (venue l) (Vista.venue l)
  clean (l) : Ev (ContDiff ℝ ∞ (bed l) ∧ SymM (bed l))
  bed (l) : Stays 0 (Fill.seed l) (bed l)

end

variable [Ridge] [Loop] [Fleet] [Radii.Spec] [RawFamily] [KRespond]
variable [Freeze] [Respond] [Breakfast]

abbrev tray := Breakfast.platter

abbrev portion (b : Bool) : Hy FieldM := stitch ((tray b).g b)

/-- Our main choices. -/
class Dressed [Table] [Vista] [Backdrop] : Prop where
  quiet [UIdx] : Table.q = portion false
  active [UIdx] : Vista.venue .main = portion true
  source [UIdx] : Backdrop.S = (tray true).S
  disk [UIdx] : Backdrop.SD = (tray true).D
  gauge [UIdx] : Backdrop.H = (tray true).H

namespace Kitchen

def screw (j : Center) : Hy (Screw ℝ) := rep (Freeze.fire.twist j)

abbrev soft (j : Center) : Hy FieldM := (screw j).pull (Breakfast.disk.metric 0)
abbrev hot (j : Center) : Hy FieldM := soft j + Breakfast.spark j

@[instance_reducible] def table : Table := ⟨portion false, screw⟩

@[instance_reducible] def backdrop : Backdrop :=
  ⟨(tray true).S, (tray true).D, (tray true).H⟩

@[instance_reducible] def flask [Signposts] : Flask :=
  ⟨Signposts.gate, fun j => stitch (soft j)⟩

@[instance_reducible] def vista [Signposts] : Vista where
  venue
  | .main => portion true
  | .disk j => stitch (hot j)
  off := Signposts.off

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Kitchen.table
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Kitchen.backdrop
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Kitchen.flask
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Kitchen.vista

attribute [local instance] table vista backdrop flask

omit [KRespond] in
theorem dressed [Signposts] : Dressed :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [KRespond] in
theorem posted [Signposts] : Posted :=
  ⟨fun _ => rfl, rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Kitchen.dressed
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Kitchen.posted

end Kitchen

/-! ### Characterizing what we get -/

section
omit [Forecast] [Ridge] [Loop] [Fleet] [Radii.Spec] [RawFamily] [KRespond]
  [Freeze] [Respond] [Breakfast]

/-- Estimates and agreement before stitching; finishing properties
of stitched representative. -/
structure Dish (l : Lane) (g : KFieldM) (f : Hy FieldM) : Prop where
  lightly : Lightly l g
  draws : ∀ x ∈ kBelt, DrawsAt g f x
  finish : Ev (Finish l (wind l) (stitch f))

omit [Request] [Design] [Block] in
lemma done {f} (a : Ready f) (l : Lane) (m : ℝ) : Finish l m (stitch f) :=
  let ⟨c, b⟩ := a.stitched
  ⟨c, .stationary b m, fun _ => b, fun _ => Hem.inert f⟩

omit [Request] [Design] [Block] in
lemma toasted {f g m} (j) (a : Ready f) (c : ContDiff ℝ ∞ g)
    (r : Rotor m g) : Finish (.disk j) m (stitch (f+g)) := by
  have u : stitch (f+g) = stitch f + pad g := by
    rw [stitch, stitch, add_sub_right_comm, add_assoc]
    exact congrArg (_+·) (funext fun _ => smul_add ..)
  have v := done a (.disk j) m
  exact ⟨u.symm ▸ v.smooth.add (fabric_cd.smul c), u.symm ▸ v.rotor.add (rotor_pad r), by simp, fun _ => Hem.inert _⟩

namespace Dish

variable [AxK.Theory] [TransferTheory] {l : Lane} {g : KFieldM} {f : Hy FieldM} (a : Dish l g f)
include a

lemma fresh : Opening l (wind l) (stitchZ g) (stitch f) :=
  a.lightly.opening a.finish (draws_stitch a.draws)

lemma eq : Fill.readCloth (stitch f) = stitchZ g :=
  funext fun _ => a.fresh.model.shadowZ_eq (Set.mem_univ _)

lemma stitch_opening : Opening l (wind l) (Fill.readCloth (stitch f)) (stitch f) :=
  a.eq.symm ▸ a.fresh

lemma stretch : Set.EqOn (Fill.readCloth (stitch f)) g stretch :=
  a.eq.symm ▸ (fun _ h => centerZ g (le_trans h (by karith)))

lemma stays [KerrK.Theory] : Stays 0 (wage l) (stitch f) :=
  ⟨by simpa only [one_mul] using a.fresh.rate, a.finish.mono fun h => h.tail⟩

end Dish
end

variable [AxK.Theory] [TransferTheory] [Threshold] [SealTheory]

section
omit [Forecast] [Ridge] [Loop] [Fleet] [Radii.Spec] [RawFamily] [Freeze] [Breakfast]
lemma cooked {w p t l} (a : Serves w p t l) (x) (h : x ∈ kBelt) :
    DrawsAt p.metric (t.metric l) x :=
  a.models.drawsAt a.rate.tame ⟨0, kBelt_disc h⟩

end

namespace Kitchen

omit [AxK.Theory] [TransferTheory] in
lemma ready_main (b) : Ev (Ready ((tray b).g b)) :=
  (Breakfast.main b).result.sol.mono raw

variable [Screw.Theory]

omit [AxK.Theory] [TransferTheory] in
lemma ready_disk (j) : Ev (Ready (soft j)) :=
  Breakfast.soft.sol.mono fun h => (Hem.raw h).screw _

lemma disk_draws (j) (x) (h : x ∈ kBelt) :
    DrawsAt (Freeze.fire.hearth j) (soft j) x :=
  draws_screw (cooked Breakfast.soft) (Reads.rep _) x h

variable [Solid] [Ridge.Valid]

omit [Respond] [Breakfast] [AxK.Theory] [TransferTheory] [Threshold] [SealTheory] [Screw.Theory] in
lemma center (j) : Ev (centered (screw j)) := by
  have a := (close_twist j).1.high (by exact mul_pos (by norm_num) hVal_pos : 0 < 2*hVal)
  have b := (close_twist j).2.high (by exact mul_pos (by norm_num) hVal_pos : 0 < 2*hVal)
  obtain ⟨u, v⟩ := abs_lt.mp (Opening.small a)
  obtain ⟨r, s⟩ := abs_lt.mp (Opening.small b)
  rw [Screw.one_a] at u v
  rw [Screw.one_b, sub_zero] at r s
  have c : Reads _ (screw j) := Reads.rep (Freeze.fire.twist j)
  have t : Reads (2:K) 2 := .ofNat 2
  filter_upwards [(decimal ..).ev_lt c.1 (by karith [u] : (0.5 : K) < (Freeze.fire.twist j).a),
    c.1.ev_lt t (by karith [v]), c.2.abs.ev_lt t
      (abs_lt.mpr ⟨by karith [r], by karith [s]⟩)] with _ h i k
  exact ⟨h.le, i.le, k.le⟩

variable [Round.Silver] [LightTheory] [GenericTheory] [Belt.Geometry] [Atlas.Geometry]
variable [ArcTheory] [SlideTheory] [KerrK.Theory]

omit [Ridge.Valid] in
lemma primary (b) : Dish .main (latePlate b).metric ((tray b).g b) :=
  ⟨lightly_main b, cooked (Breakfast.main b).result, (ready_main b).mono fun h => done h ..⟩

lemma private_dish (j) : Dish (.disk j) (Freeze.fire.hearth j) (soft j) :=
  ⟨lightly_disk j, disk_draws j, (ready_disk j).mono fun h => done h ..⟩

variable [Loop.Layout] [FourierTheory]

lemma burning (j) : Dish (.disk j) (Freeze.fire.hearth j + Freeze.fire.spark j) (hot j) :=
  ⟨lightly_hot j, fun x k => (disk_draws j x k).add ((Breakfast.sparkling j).1 x),
    ((ready_disk j).and (Breakfast.sparkling j).2).mono
      fun ⟨a, b, c⟩ => toasted _ a b (by simpa [wind] using c)⟩

attribute [local instance] table vista flask

variable [Signposts]

theorem pantry : Pantry where
  screws := center
  opening l := by
    cases l with
    | main => exact (primary true).stitch_opening
    | disk j => exact (burning j).stitch_opening
  clean l := by
    cases l with
    | main => exact (ready_main false).mono fun h => h.stitched
    | disk j => exact (ready_disk j).mono fun h => h.stitched
  bed l := by
    cases l with
    | main => exact (primary false).stays
    | disk j => exact (private_dish j).stays

theorem signature : Signature where
  lock j :=
    (read_center (center j)).1.uniq (Reads.rep _)
  central := (primary false).stretch
  main := (primary true).stretch
  disk j := (burning j).stretch
  rest j := (private_dish j).stretch

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Kitchen.pantry
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Kitchen.signature

end Kitchen

end

/-!
## Ground sources through late years

The real ground, still the *zero*-cosmological solution, persists.
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open Ultra Room.Station EE.Spot Warrant Silo
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Request] [Design] [Forecast] [Block] [Backdrop] [Vista]

/-- The initial ground estimates. -/
class Origin [Respond] : Prop where
  checked : Ev (dawnGround.Checked clearance)
  source : Stays (-wageM) wageM Backdrop.S
  gauge : Stays (-wageM) wageM Backdrop.H
  large : Stays (-wageM) wageM Backdrop.SD
  div : divDen dawnVenueK dawnGroundK.S = 0

/-- Available through years. -/
class Root : Prop where
  dawn : Resources wageM dawnGroundK

attribute [local instance] Scenario.calendar

class Stock [Script] : Prop where
  later [Zoom] [Desk] [Desk.Compact] [Scenario] :
    Scenario.lane = .main → Resources (Calendar.dw * wageM) Scenario.ground

section

omit [Backdrop] [Vista] [Forecast]
namespace Origin

lemma slack : 4*wageM < clearanceFee := by
  unfold wageM clearanceFee
  simp only [Lane.startWt]
  price []

section
variable [Zoom]

/-- Source regularity transferred to K in any year. -/
structure Sap (w : ℝ) (g : Hy (Ground ℝ)) : Prop where
  source : RateZ g.S (Set.univ : Set (KV 4)) (-w) w
  gauge : RateZ g.H (Set.univ : Set (KV 4)) (-w) w
  large : RateZ g.SD (Set.univ : Set (KV 4)) (-w) w

variable {w : ℝ} [AxK.Theory]

section
variable {A R : Type} [Zero A] [Zero R] [Reps A R]

/- Capture support in the interior. -/

omit [Request] [Design] [Block] in
lemma held {s : KV 4 → A} {f : Hy (V 4 → R)}
    (z : Reads (0 : A) (fun [_] => (0 : R))) (m : ModelsOn s f Set.univ)
    (h : Ev (Function.support f ⊆ rawShell 0.29)) :
    Function.support s ⊆ kSourceAnn := by
  intro x hx
  have e : Ev (f (rep x) ≠ 0) := ev_not.mpr (fun a => hx
    ((m (Set.mem_univ x) (.rep x)).uniq (z.congr (a.mono Eq.symm))))
  have a := ((AxK.model_srad (Set.mem_univ x) (.rep x)).sub (.ofNat 3)).abs
  have k : |AxK.srad x - 3| ≤ 0.29 :=
    a.le (Hem.decimal ..) ((h.and e).mono fun ⟨i, j⟩ => i j)
  obtain ⟨u, v⟩ := abs_le.mp k
  exact ⟨by karith [u], by karith [v]⟩

end

omit [Request] [Design] [Block] in
lemma resources [TransferTheory] [CRToolsTheory] [Respond] {g : Hy (Ground ℝ)} (a : Sap w g)
    {θ : Hy ℝ} (c : Ev (g.Checked θ)) :
    Resources w (Ground.shadow g) :=
  have s := a.source.tame.models_shadowZ
  have h := a.gauge.tame.models_shadowZ
  have d := a.large.tame.models_shadowZ
  { source := ⟨s.symM (c.mono fun c => c.allowed.sourceS.toSymM), s.lifts,
      fun _ => (a.source.mono (Set.subset_univ _)).hol_shadowZ,
      held .zero s (c.mono fun c => c.source_support)⟩
    gauge := ⟨h.symV (c.mono fun c => c.allowed.sourceH.toSymV), h.lifts,
      fun _ => (a.gauge.mono (Set.subset_univ _)).hol_shadowZ,
      held .zero h (c.mono fun c => c.gauge_support)⟩
    disk := ⟨d.symM (c.mono fun c => c.separate.toSymM), d.lifts,
      fun _ => (a.large.mono (Set.subset_univ _)).hol_shadowZ,
      held .zero d (c.mono fun c => c.large_support)⟩ }

omit [AxK.Theory]
variable [GenericTheory] [ArcTheory]

omit [Request] [Design] [Block] in
lemma dm_small {v : KFieldM} {C : ℝ} {x} (h : HolAt v x) (b : Bound 1 v x (K.real C))
    (i : Fin 4) : Price 0 (dm v x i) := by
  have k := b (fun _ => Pi.single i 1) (fun _ =>
    Cart.size_le_iff.mpr ⟨zero_le_one, by
      rintro ⟨j, ⟨⟩⟩
      change |(Pi.single i 1 : KV 4) j| ≤ 1
      rw [Pi.single_apply];split <;> simp⟩)

  have e : dm v x i = difZ v x (Pi.single i 1) :=
    Matrix.ext (fun j l => h.difZ_linear (Matrix.entryLinearMap K K j l) _)
  rw [e]
  rw [iterZ_one] at k
  exact Cart.price_size.mp ((Price.real _).of_le (Cart.size_nonneg _) k)

lemma sap_open {g : Hy (Ground ℝ)} {m : Magnitude} {C : ℝ} {z : K} {e : ℝ}
    (t : 0 ≤ e) (a : Sap (e*wageM) g)
    (v : View m e C .main z (Ground.shadow g).venue g.venue) :
    Ground.Open g (clearanceFee*e) :=
  have i : e*wageM ≤ clearanceFee*e := by
    rw [mul_comm clearanceFee]
    exact mul_le_mul_of_nonneg_left (by unfold wageM; price [slack]) t
  have h := v.firm.wholes
  have c : ExactPrice 0 (1e-6 : K) := Annual.decimal_low _ _ _ (by norm_num)
  have b : Price 0 (Ground.shadow g).venue := fun x j k =>
    (by simpa using c.inv.price : Price 0 (1e-6 : K)⁻¹).of_abs_le (((h x).size j k).trans (le_abs_self _))
  have w : Warm (clearanceFee*e) ∅ (Ground.shadow g).venue :=
    { lifts := v.firm.width.lifts
      hol := fun x => (v.firm.width.hol x).mono (disc_anti i)
      watches := fun _ j => j.elim
      symm := v.firm.symm
      toric := v.firm.toric rfl
      rev := v.firm.rev rfl
      bound := b
      dm_bound := fun x => dm_small ⟨_, v.firm.width.hol x⟩ ((v.span rfl).one x)
      det_neg := fun x => (h x).det.trans_lt (by karith)

      det_price := fun x => ⟨by simpa using (b.apply x).detZ, c.low.of_abs_le (by
        rw [abs_of_pos (by karith)]
        exact (le_neg.mpr (h x).det).trans (neg_le_abs _))⟩ }
  ⟨a.source.weaken (neg_le_neg i) i, a.large.weaken (neg_le_neg i) i, a.gauge.weaken (neg_le_neg i) i,
    v.firm.tame, w, h⟩

end
end Origin
end

namespace Origin

variable [Respond] [Origin]

lemma sap : Sap wageM dawnGround :=
  ⟨source.rate, gauge.rate, large.rate⟩

theorem root [AxK.Theory] [TransferTheory] [CRToolsTheory] : Root :=
  ⟨resources sap checked⟩

theorem fit [GenericTheory] [ArcTheory] [Outlook] : BackdropFit where
  checked := checked
  div := div
  isOpen := by simpa only [mul_one] using sap_open zero_le_one (go) (Outlook.view .main)
where
  go : Sap (1*wageM) dawnGround := by rw [one_mul]; exact sap

def record : Claim :=
  fun z => dawnGround.Checked clearance ∧
    Kept d (floor (-wageM) wageM) Backdrop.S z ∧
    Kept d (floor (-wageM) wageM) Backdrop.H z ∧
    Kept d (floor (-wageM) wageM) Backdrop.SD z

lemma available : Can record :=
  (Can.fixed checked).and (source.keep.and (gauge.keep.and large.keep))

def request := available.reserve
def test := check record

stage_reserve request
stage_ok test

theorem funded [Agenda] [request.Filed] [Play] [Grants] : request.Honored :=
  Grants.reserve request request.Filed.mem

theorem runMain [Agenda] [request.Filed] [Script] [Play] [MainEnv] [Grants] :
    test.Main :=
  ⟨available.good funded .main MainEnv.env⟩

theorem runDisk [Agenda] [request.Filed] [Script] [Play] [DiskEnv] [Grants] :
    test.Disk :=
  ⟨fun i => available.good funded (.disk i) (DiskEnv.env i)⟩

open Stage.Scenario Calendar
variable [Script] [test.Read]

lemma reload [Zoom] [Desk] [Desk.Compact] [Scenario] (l : Scenario.lane = .main) :
    Sap (dw*wageM) point.ground ∧ Ev (point.ground.Checked (visit clearance)) := by
  have e : Ev (visit record Desk.here) := point_good.mono (fun h => test.Read.get point h)
  have a := source.visit (e.mono fun h => h.2.1)
  have b := gauge.visit (e.mono fun h => h.2.2.1)
  have c := large.visit (e.mono fun h => h.2.2.2)
  rw [mul_neg] at a b c
  refine ⟨⟨a, b, c⟩, ?_⟩
  have v : Ev ((visit dawnGround).Checked (visit clearance)) := e.mono (fun h => h.1)
  have i : Ev (visit dawnGround = point.ground) := by
    unfold point
    rw [l]
    exact .of_forall rfl
  exact (i.and v).mono (fun h => h.1 ▸ h.2)

theorem stock [TransferTheory] [CRToolsTheory] [AxK.Theory] : Stock :=
  ⟨fun l => resources (reload l).1 (reload l).2⟩

theorem noon [GenericTheory] [ArcTheory] [Outlook] [Survey] : BackdropNoon where
  isOpen l :=
    by
      have v := Survey.view
      rw [l] at v
      exact sap_open dw_nonneg (reload l).1 v

end Origin

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Bridge.Origin.fit
  SmoothBranching.ADS.Ext.T.Bridge.Origin.root
  SmoothBranching.ADS.Ext.T.Bridge.Origin.noon
  SmoothBranching.ADS.Ext.T.Bridge.Origin.stock
  SmoothBranching.ADS.Ext.T.Bridge.Origin.runMain
  SmoothBranching.ADS.Ext.T.Bridge.Origin.runDisk

/-!
## Checking the stock
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open Ultra Room.Station EE.Spot Warrant Silo
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section
variable [Zoom]

lemma read_small (x : Hy (V 4)) (b : Ev (‖x‖ ≤ 10)) : ∃ y : KV 4, Reads y x :=
  ((Moderate.const 10).of_bound (.of_le (.of_forall (norm_nonneg _)) b)).exists_norm_value

lemma for_small {P : Hy (V 4 → Prop)}
    (h : ∀ (x : KV 4) (y : Hy (V 4)), Reads x y → Ev (P y)) :
    Ev (∀ x, ‖x‖ ≤ 10 → P x) :=
  ev_forall.mpr fun y => ev_imp.mpr fun b => (read_small y b).elim fun _ => h _ _

end

/-- Support sharply focused. -/
def Focus {E : Type} [Zero E] (f : V 4 → E) : Prop :=
  ∀ ⦃x⦄, f x ≠ 0 → |Ax.srad x - 3| ≤ 0.01

section
variable {E : Type} [Zero E] {f : V 4 → E}

lemma Focus.support (h : Focus f) : Function.support f ⊆ rawShell 0.29 :=
  fun _ k => (h k).trans (by norm_num : (0.01:ℝ) ≤ 0.29)

lemma Focus.low (h : Focus f) (x) (r : Ax.srad x ≤ 2.8) : f x = 0 :=
  of_not_not fun k => by karith [r, (abs_le.mp (h k)).1]

end

variable [Request] [Design] [Block] [Ridge] [Loop]

lemma focused [AxK.Theory] [Belt.Geometry] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)}
    (r : Ev (ContDiff ℝ ∞ f ∧ (∀ x, Ax.StationaryAt f x) ∧ Function.support f ⊆ sourceAnn))
    (w : ∀ x ∈ hull (Function.support f), Water x) :
    Ev (Focus f ∧ Annual.Tail f) := by
  have a : Ev (∀ x, ‖x‖ ≤ 10 → f x ≠ 0 → x ∈ rawShell 0.01) :=
    for_small fun x y e => ev_imp.mpr fun m =>
      (((AxK.model_srad (Set.mem_univ x) e).sub (.ofNat 3)).abs.ev_lt (Hem.decimal ..)
        ((w _ ⟨_, e, m⟩).close.1.trans_lt (by karith))).mono (fun i => i.le)
  filter_upwards [r, a] with _ r a
  have t : Focus f := by
    intro x k
    obtain ⟨i, h⟩ := Annual.unit x ((r.2.2 k).2.trans (by norm_num))
    have b := a _ h (by rwa [Annual.warp, r.2.1 x])
    change |Ax.srad (Ax.shiftT _ _) - 3| ≤ _ at b
    rwa [Ax.srad_shiftT] at b
  exact ⟨t, r.1, fun _ x => r.2.1 x _, fun x h =>
    (show f x = 0 from of_not_not fun k => (lt_of_le_of_lt (t k) (by norm_num)).not_ge h).trans
      (t.low _ (by norm_num [Ax.srad, sp])).symm⟩

lemma Water_near [Belt.Geometry] [AxK.Theory] {x} (h : Water x) : disc 0 x ⊆ stretch := by
  intro y e
  have m := abs_lt.mp ((high_rad_sub (mem_disc.mp e)).abs_lt
    ((Annual.decimal_low _ _ _ (by norm_num) : ExactPrice 0 (0.1:K)).low))
  rw [abs_of_pos (by norm_num : (0:K)<0.1)] at m
  obtain ⟨a, b⟩ := abs_le.mp h.close.1
  exact abs_le.mpr ⟨by karith [a, m.1], by karith [b, m.2]⟩

namespace Farm
omit [Ridge] [Loop]
variable [Forecast] [Backdrop] [Vista]

lemma height : dawnGroundK.h = hZ := hZ_reads.of_eq

lemma spin : dawnGroundK.a = Atlas.spin := Atlas.spin_reads.of_eq

end Farm

variable [Forecast] [Fleet] [Radii.Spec] [RawFamily] [Freeze]

namespace Farm
abbrev fruit := latePlate true

section
variable [KRespond]
lemma lam [Solid] : fruit.lam = 0 := (Solid.main true).cosmo

variable [Fill.Table] [Vista] [Fill.Flask] [Signature]

omit [Loop] [Fleet] in
lemma agrees : Set.EqOn dawnVenueK fruit.metric stretch :=
  Signature.toManifest.main

variable [Belt.Geometry] [AxK.Theory] [GenericTheory] [Solid]
lemma conserving : divDen dawnVenueK fruit.S = 0 := by
  rw [← show divDen fruit.metric fruit.S = 0 from (Solid.main true).conserve]
  funext x
  by_contra k
  have w := (Solid.main true).water.S x (support_div_pair fruit.S dawnVenueK fruit.metric
    (show x ∈ Function.support _ from sub_ne_zero.mpr k))
  exact k (div_eq ⟨0, fun _ h => agrees (Water_near w h)⟩)

end

end Farm

variable [Respond] [Breakfast]

section
variable [Belt.Geometry] [AxK.Theory] [GenericTheory]

lemma focus_source (b) : Ev (Focus (tray b).S ∧ Annual.Tail (tray b).S) :=
  let g := Breakfast.main b
  focused (g.result.matches_s.source.mono fun h => ⟨h.cd, fun x => (h.toric x).time, h.support⟩)
    (fun _ k => Wick.wet (g.source k))

omit [GenericTheory] in
lemma focus_gauge (b) : Ev (Focus (tray b).H ∧ Annual.Tail (tray b).H) :=
  let g := Breakfast.main b
  focused (g.result.matches_h.source.mono fun h => ⟨h.cd, h.time, h.support⟩)
    (fun _ k => ⟨_, (g.gauge k).halo (by price [])⟩)

lemma focus_disk (b) : Ev (Focus (tray b).D ∧ Annual.Tail (tray b).D) :=
  let g := Breakfast.main b
  focused (g.disk.source.mono fun h => ⟨h.cd, fun x => (h.toric x).time, h.support⟩)
    (fun _ k => (g.hide k).water)

end

namespace Farm

abbrev crop : Hy (Ground ℝ) :=
  ⟨h, holeSpin, (tray true).S, (tray true).D, (tray true).H, portion true⟩

section
variable [Backdrop] [Fill.Table] [Vista] [Dressed]

lemma farm : (@dawnGround _ _ _ _ _ _) = (crop : Hy (Ground ℝ)) := by
  funext i
  change Ground.mk h holeSpin Backdrop.S Backdrop.SD Backdrop.H (Vista.venue .main) = _
  rw [Dressed.source, Dressed.disk, Dressed.gauge, Dressed.active]

lemma source : dawnGroundK.S = fruit.S := by
  rw [dawnGroundK, farm]
  exact funext fun _ => (Breakfast.main true).result.matches_s.models.shadowZ_eq (Set.mem_univ _)

lemma gauge : dawnGroundK.H = fruit.H := by
  rw [dawnGroundK, farm]
  exact funext fun _ => (Breakfast.main true).result.matches_h.models.shadowZ_eq (Set.mem_univ _)

end

variable [KRespond] [Belt.Geometry] [AxK.Theory] [GenericTheory]
variable [TransferTheory] [Solid]

lemma stays :
    Stays (-wageM) wageM crop.S ∧ Stays (-wageM) wageM crop.H ∧ Stays (-wageM) wageM crop.SD :=
  let g := Breakfast.main true
  ⟨⟨g.result.rate_s, (focus_source true).mono (fun p => p.2)⟩,
    ⟨g.result.rate_h, (focus_gauge true).mono (fun p => p.2)⟩,
    (Wick.disk_glaze (Solid.main true) g.disk).rate_s, (focus_disk true).mono (fun p => p.2)⟩

lemma checked [Threshold] [SealTheory] [BoxTheory] [Kerr.BLTheory] :
    Ev (crop.Checked clearance) := by
  have g := Breakfast.main true
  have cheap := Wick.cheap (Solid.main true)
    (show MatchesM _ (crop.S-crop.SD) by
      simpa [Shot.plate] using g.result.matches_s.sub g.disk)
    (show ↑(10^12:ℕ) * clearanceFee < Lane.main.startWt/2 by
      unfold clearanceFee; simp only [Lane.startWt]; price [])
  filter_upwards [g.result.small, g.result.bench.fine, g.disk.source,
      focus_source true, focus_gauge true, focus_disk true, cheap,
      g.result.nominal Origin.slack] with _ a k r s i d c n
  exact ⟨a.mono (Real.rpow_le_rpow_of_exponent_ge h_pos (SealTheory.rawOK k).lt_one.le (by norm_num)),
    r, s.1.support, d.1.support, i.1.support, i.1.low, c, n,
    fun _ h => Hem.center _ (le_trans h (by norm_num))⟩

variable [Backdrop] [Fill.Table] [Vista] [Dressed]

lemma season :
    Stays (-wageM) wageM dawnGround.S ∧ Stays (-wageM) wageM dawnGround.H ∧ Stays (-wageM) wageM dawnGround.SD := by
  rw [farm]; exact stays

variable [Fill.Flask] [Signature]

theorem origin [Threshold] [SealTheory] [BoxTheory] [Kerr.BLTheory] : Origin where
  source := season.1
  gauge := season.2.1
  large := season.2.2
  checked := by rw [farm]; exact checked
  div := by rw [source]; exact conserving

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Farm.origin

end Farm
end

/-!
## Preview before the exterior pilot

The pledge for the early main solution absent the dressing to Minkowski.
Beyond the principal sharp estimates we also have the log term in
the yard. The frozen solution is the actual elliptic solution, so
we see the vacuum equation even beyond where the dressed metric agrees.
-/

open ZoomCalc Ell J.Anchor Glide Stage

namespace Farm
open Harbor EE.Spot Silo Room.Station

variable [Request] [Design] [Block]

lemma same : original = Harbor.kerr := by
  unfold original Harbor.kerr spinRef Atlas.spin
  rw [← K.sqrt_real, map_ofNat]

lemma rad : Atlas.rad = 3 + sZ*(1/200) := by
  simp [Atlas.rad, ridgeR, map_ofNat]

variable {x : KV 4}

lemma aired (p : 3+0.03*sZ ≤ AxK.srad x) : Air sVal x := by
  have a : ExactPrice 0 (0.01:K) := Annual.decimal_low _ _ _ (by norm_num)
  have b : Low sVal (0.01*sZ) := by simpa using a.low.mul (ExactPrice.mon sVal).low
  refine ⟨sVal_pos.le, le_rfl, b.of_abs_le ?_⟩
  have t : 0 < sZ := mon_pos _
  rw [abs_of_pos (mul_pos (by karith) t), Annual.Opening.dist, rad]
  exact le_trans (le_trans (by karith [p, t]) (le_abs_self _)) (le_trans
    (le_add_of_nonneg_right (abs_nonneg _)) (le_abs_self _))

lemma spying (w : x ∈ Harbor.wide 4.5) : x ∈ kBelt ∧ Air sVal x := by
  have t : 0 < sZ := mon_pos _
  have u : 3+0.03*sZ ≤ AxK.srad x := by
    rcases w.2 with k|k
    · karith [k, t]
    · have a : ExactPrice 0 (0.001:K) := Annual.decimal_low _ _ _ (by norm_num)
      have b := k.abs_lt ((a.low.mul (ExactPrice.mon sVal).low).mono (by unfold Harbor.width; price []))
      change _ < |0.001*sZ| at b
      rw [abs_of_pos (mul_pos (by karith) t)] at b
      karith [(abs_lt.mp b).1, t]
  refine ⟨.inl ⟨by karith [u, t], ?_⟩, aired u⟩
  rcases w.1 with k|k
  · karith [k]
  · have h := abs_lt.mp (Annual.Opening.small (k.mono (by unfold Harbor.width; price [])))
    karith [h.2]

lemma tiny : sZ < 0.5 :=
  (le_abs_self _).trans_lt (Annual.Opening.small ((Price.mon _).high sVal_pos))

lemma yard [AxK.Theory] (w : x ∈ G.Aurora.yard) :
    AxK.polar x ∈ kBelt ∧ Air sVal (AxK.polar x) := by
  have t : 0 < sZ := mon_pos _
  have a := (le_div_iff₀ t).mp w.1.1
  have b := (div_le_iff₀ t).mp w.1.2
  have j : 3.1 < K.pi := by
    have := K.real_strictMono (lt_trans (show 3.1 < (3.14 : ℝ) by norm_num) Real.pi_gt_d2)
    erw [NNRatCast.toOfScientific_def, map_nnratCast] at this
    exact this

  have e := AxK.srad_polar (q := x) ⟨by karith [a, t], w.2.trans_lt (by karith [j])⟩
  exact ⟨.inl ⟨by karith [e, a, t], by karith [e, b, tiny]⟩, aired (by karith [e, a, t])⟩

lemma beyond (r : AxK.srad x ∈ Set.Icc 3.19 4.7) :
    x ∈ kBelt ∧ Air 0 x := by
  have a : ExactPrice 0 (0.1:K) := Annual.decimal_low _ _ _ (by norm_num)
  refine ⟨.inl ⟨by karith [r.1], by karith [r.2]⟩, le_rfl, sVal_pos.le, a.low.of_abs_le ?_⟩
  rw [abs_of_pos (by karith), Annual.Opening.dist, rad]
  exact le_trans (le_trans (by karith [r.1, tiny]) (le_abs_self _)) (le_trans
    (le_add_of_nonneg_right (abs_nonneg _)) (le_abs_self _))

variable [Forecast] [Ridge] [Loop] [Fleet]
variable [Radii.Spec] [RawFamily] [KRespond] [Freeze]

abbrev view := fruit.metric

section
variable [Backdrop] [Fill.Table] [Vista] [Respond] [Breakfast] [Dressed] [Solid]

lemma early : preview = view := by
  rw [preview, Ground.kcr, height, spin, source, gauge, view, Plate.metric, lam]

lemma light :
    Light wageM dawnGroundK.h dawnGroundK.a 0 dawnGroundK.S dawnGroundK.H := by
  rw [height, spin, source, gauge, ←lam]
  exact (Solid.main true).works.light

end

variable [Solid] [Round.Silver] [LightTheory] [SlideTheory]
variable [GenericTheory] [Belt.Geometry] [Atlas.Geometry] [KerrK.Theory]
variable [AxK.Theory] [TransferTheory] [ArcTheory] [Screw.Theory]

lemma close (r : x ∈ kBelt) : Price (2*hVal) (view x - Harbor.kerr x) :=
  same ▸ (lightly_main true).pays.price x r

lemma glow (r : x ∈ kBelt) (e : Air sVal x) :
    Hol view (disc sVal x) :=
  (lightly_main true).breeze r sVal_pos.le (.inr e)

lemma log : G.Aurora.Log (chart AxK.polar view) :=
  Round.Silver.logNearby Solid.tuned view (Pair.nearby (Solid.expense true))
    (fun _ w => (glow (yard w).1 (yard w).2).mono (disc_anti (by price [])))

lemma belt [Cal.ZoomTheory] : Harbor.Belt (Harbor.wide 4.5) view :=
  have r := Solid.main true
  have g := LightTheory.sol r.works.light
  have d := Deck.resume g.solves (Deck.recover r.works.light
    (fun _ _ => congrFun r.conserve _))
  { symm := fun _ h => (g.metric _ (spying h).1).isSymm
    toric := fun _ h => g.toric _ (spying h).1
    rev := fun _ h => g.rev _ (spying h).1
    lifts := g.lifts.mono (fun _ h => (spying h).1)
    hol := fun _ h => (glow (spying h).1 (spying h).2).mono (disc_anti (by unfold Harbor.width; price []))
    close := fun _ h => close (spying h).1

    vacuum := fun x h => by
      obtain ⟨k, a⟩ := spying h
      have v : ricci view x = fruit.lam • view x :=
        (Deck.vacuum_iff (g.metric x k)).mp
          ((d k).trans (of_not_not fun e => a.dry mem_disc_self (r.water.S _ e)))
      rwa [lam, zero_smul] at v }

variable [Backdrop] [Vista] [Fill.Table] [Fill.Flask] [Respond] [Breakfast] [Dressed] [Signature]

theorem sees [Cal.ZoomTheory] : Preview where
  light := light
  belt := by rw [early]; exact belt
  halo := by rw [early]; exact log
  venue h := by rw [early]; exact (agrees h).symm
  close h := by rw [early]; exact close h
  far h := by rw [early]; exact (lightly_main true).breeze (beyond h).1 le_rfl (.inr (beyond h).2)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Farm.sees

end Farm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
