module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.PatchCabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.View

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Mint

/-!
# Solving on the private disk up to the phase test

Cf. ADS `tprivate`. Here are both price iterations of effective
recovery on the private disk.

* First we do the **last prices**: assuming the blank (non-programmable)
problem solved at its lower price, raise the effective residual to its
full price (`refuel`).
* Then we do the blank iteration (`Fit.ticket`). We restore from the
raw criterion, repeatedly recharging the force. Work with the sharp
class. In particular the geometric interface goes both ways (force
to disk, metric back to the world) including extension from the
closed disk.
* Come back to the raw criterion. Up to the blank goal price, the
raw residual in the restoration frame and effective residual in
world coordinates are equivalent price problems. Verify the divergence
test from a divergence gain in the studio. This gives blank recovery
modulo a pair of phase tests (`Ticket.paid_of_phase`). Compute their
observable (`moment_eq`) for testing with Ward identities.
* On any playback state (in particular at a final solution), read
the optical surrogate if available. Angular regularity follows by
collage in the sharp profile class.

## Last prices

Remaining corrections are by both metric edits and slot programming.
At each step, divergence compatibility of the demand follows from WKB
recovery (and comparison to the lower nominal operator). This demand
splits among the booths. Each can repair its share to higher price
with a metric and program edit. The steps are on smaller and smaller
rooms with porch control along rays by the pin. We track the surrogate
equation to stay in the sharp class for all demands. The studio
windows secure recovery for the genuine density.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Patch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc
open D D.Studio D.Studio.Rescue
open scoped ComplexConjugate

public theorem advance {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
    {x y : A} {q : ℝ} (p : Price q x) (e : Price q (x - y)) : Price q y := by
  simpa only [sub_sub_cancel] using p.sub e

/-- Finite price induction, capping the last increment. -/
public theorem climb {P : ℝ → Prop} {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b) (h : P a)
    (step : ∀ q, P q → P (min b (q+r))) : P b := by
  have iter (n : ℕ) : P (min b (a + n • r)) := by
    induction n with
    | zero => rwa [zero_smul, add_zero, min_eq_right hab]
    | succ n ih =>
      have k := step _ ih
      rw [← min_add_add_right, ← min_assoc, min_eq_left (le_add_of_nonneg_right hr.le)] at k
      rwa [succ_nsmul, ← add_assoc]
  obtain ⟨n,hn⟩ := Archimedean.arch (b-a) hr
  simpa only [min_eq_left (show b ≤ a + n • r by linarith only [hn])] using iter n

variable [Request] [Design] [Forecast] [Block]

omit [Forecast] in
public theorem div_real [Cal.ZoomTheory] {g f : Mass} {a x} {p : ℝ}
    (h : HolAt (g a) x) (k : HolAt (f a) x) :
    Price p (Raw.div (complex g a) (complex f a) x) ↔
    Price p (EE.Spot.divDen (g a) (f a) x) := by
  have eq (i) : Raw.div (complex g a) (complex f a) x i =
      KC.ofK (EE.Spot.divDen (g a) (f a) x i) :=
    (EE.Spot.scalarMap_algebraMap K KC).divDen_map (Cal.niceM_zoom.mpr h) (Cal.niceM_zoom.mpr k) _
  simp only [price_pi_iff, eq, price_ofK_iff]

/-! ## Playback estimates -/

namespace Site.Plays

variable [RawTheory]
variable {s : Site} {b : Studio} {y : Year} {drive : Set b.Stamp} {g : Mass} {f : Sky → b.Program}
variable (h : s.Plays b y drive g f)
include h

omit [RawTheory] in
public theorem g0 (a) : (take b g f a).g0 = complex g a := b.single_g0 _ _ _ h.mint.cap_pos

public theorem patch (a x) : Raw.Patch b.w (complex g a) x := by
  rw [← h.g0 a]
  exact h.mint.patch (h.fine a) (h.warm a) (h.symm a) x

omit [RawTheory] in
public theorem venue_patch (a x) : Raw.Patch b.w (b.venue a) x :=
  ⟨h.mint.w_pos.le,
    ((h.mint.venue_uniform a).hol x).mono (disc_anti h.mint.room_le),
    fun z _ => h.mint.venue_price a z,
    fun z _ => (h.mint.venue_background a z).symmetric,
    by rw [KC.neg_re, neg_pos]; exact (h.mint.venue_background a x).negative,
    by rw [KC.neg_re]; exact (h.mint.venue_background a x).lower.neg⟩

public theorem F_wide [Logic.Theory] (a) : UniformZ b.w (take b g f a).F :=
  UniformZ.sum fun _ hd => (h.mint.upright (h.fine a)).eff (MI.mem_cap.mp hd)

public theorem div {U q r a} (win : b.Window y 3 a (f a) U q)
    (price : Raw.PriceOn U r (take b g f a).F) :
    Raw.PriceOn U (min q (r + gain y 3)) (Raw.div (complex g a) (take b g f a).F) := by
  rw [← h.g0 a]
  exact (win.recover _ rfl rfl (h.fine a) (h.symm a) (h.warm a) r price).1

end Site.Plays

namespace Cabin

/-! ## Prices

All rescue costs are computed with the year rates at rank three.
`step` can be any positive increment well below the reply margin.
We start from 41 and go up to 56.5 (in units `p`).
-/

variable (b : Cabin)

abbrev start : ℝ := 41 * b.p
abbrev goal : ℝ := 56.5 * b.p
abbrev step : ℝ := b.year.x * c 175
public abbrev margin : ℝ := b.year.x * c 190

theorem step_pos : 0 < b.step := by eprice [b.year.pos]

theorem got (hc : b.Fit) :
    b.step ≤ b.year.x * c 176 - Site.loss := by eprice [hc.year]

theorem got_edit : b.year.x * c 176 ≤ b.year.x * c 200 := by eprice [b.year.pos]

public theorem rates :
    0 < hot b.year ∧
    100000*b.margin ≤ hot b.year ∧
    b.year.x * c 194 ≤ hot b.year ∧
    100000*hot b.year ≤ b.year.cheap 3 ∧
    b.year.cheap 3 ≤ b.p :=
  ⟨hot_pos _, by eprice [b.year.pos], by eprice [b.year.pos], hot_cheap .., cheap_p ..⟩

public theorem p_pos : 0 < b.p := by linarith only [b.rates]

theorem request_floor (hc : b.Fit) : 40*b.p ≤ b.start - Site.loss := by
  have : Site.loss ≤ b.margin := by eprice [hc.year]
  unfold start
  linarith only [this, b.rates]

theorem metric_floor : b.fee ≤ 40*b.p - b.year.x * c 194 := by
  unfold fee; linarith only [b.rates]

theorem offer_floor (m) :
    b.studio.offer b.year 3 b.drive (b.studio.stamp m) ≤
      40*b.p - b.year.x * c 194 - charge b.drive b.year 3 m := by
  unfold offer charge
  split <;> linarith only [b.rates]

/-! ## Preparing a split demand -/

abbrev residue (g : Mass) (f : b.Program) : Site.CMass :=
  fun a => (b.take g f a).F1

/-- Intermediate accomplishment at room index `t` and price `q`. -/
structure Level (t q : ℝ) (g : Mass) (f : b.Program) : Prop extends b.Warm g f where
  time : t ∈ Set.Icc 0 1
  reach : q ∈ Set.Icc b.start b.goal
  price1 (a) : Raw.PriceOn (b.room t) q (b.residue g f a)

variable {b}
variable {t q u v : ℝ} {g : Mass} {f : b.Program} {a : Sky} {x : K4}

section
variable [RawTheory] [Logic.Theory]

namespace Level
variable (hc : b.Fit) (h : b.Level t q g f)
include hc h

theorem price (a) : Raw.PriceOn (b.room t) q (b.take g f a).F :=
  (h.price_iff hc (h.reach.2.trans b.terminal) a).mpr (h.price1 a)

theorem reserve [ArcTheory] [BonusTheory] (hx : x ∈ b.room t) :
    Price b.margin (Raw.E b.studio.Λ (b.studio.venue a) x) := by
  have k := h.plays hc
  have p := Raw.E_sub (k.patch a x) (k.venue_patch a x) k.mint.price_Λ
    (fun z _ => (h.bid a).g.apply z)
  have e := k.mint.F_price (k.fine a) (k.warm a)
  rw [k.g0] at e
  have e' := (e.apply x).mono (show b.margin ≤ _ by linarith only [b.rates])
  have m : b.margin ≤ q := le_trans (by unfold start; linarith only [b.rates]) h.reach.1
  have p' := p.mono (show b.margin ≤ _ by rw [k.mint.w]; linarith only [b.rates])
  exact advance (advance ((h.price hc a x hx).mono m) e') p'

variable [HullTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [AxK.Theory]
variable [Cal.ZoomTheory]

theorem compatible (hx : x ∈ b.room t) :
    Price (q + b.margin) (Raw.div (b.studio.venue a) (b.residue g f a) x) := by
  have k := h.plays hc
  have p := k.div (hc.lit.window (hc.covered.housed h.time) (hc.covered.sheltered.wide h.time)
    (h.clean a)) (h.price hc a) x hx
  have w := ((k.F1_solid.sharp.wide.mono (k.room.trans k.mint.room_le)).freeze a).hol x
  have e := div_error (k.patch a x) ((k.F_wide a).hol x) w
    (fun z _ => (k.mint.price_drop k.mint.fancy (k.fine a) (h.bid a)).apply z)
  have v := div_move (k.patch a x) (k.venue_patch a x)
    (fun z _ => (h.bid a).g.apply z) (h.price1 a x hx)
  have endpt : q ≤ 56.5*b.p := h.reach.2
  refine advance (advance (p.mono ?_) (e.mono ?_)) (v.mono ?_)
  · unfold gain
    exact le_min (by linarith only [endpt, b.rates]) (by linarith only [b.rates])
  all_goals rw [k.mint.w]; linarith only [endpt, b.rates]

end Level
end

/-! ### Cutting fields -/

variable (b) in
abbrev Pad := b.Cushion b.wing b.room

omit [Forecast] in
def crop (pin : K4 → K) (m : Mass) : Mass := fun a x => pin x • m a x

namespace Cut

variable {m : Mass} {pin : K4 → K} (hp : b.Pad u v pin)

include hp

theorem reg [ArcTheory] [FourierTheory] (k : b.Regular m) : b.Regular (crop pin m) :=
  k.smul hp.sharp (fun _ => hp.period)

theorem price (p : Raw.PriceOn (b.room v) q (m a)) : Price q (crop pin m a) := by
  intro x
  unfold crop
  by_cases z : pin x = 0
  · rw [z, zero_smul]
    exact Price.zero
  have one : Price 0 (pin x) :=
    Price.one.of_le (hp.range x).1 (hp.range x).2
  simpa only [zero_add] using one.smul (p x (hp.support x z))

theorem crop_eq (hx : x ∈ b.room u) :
    complex (crop pin m) a x = complex m a x := by
  unfold complex crop; rw [hp.one x hx, one_smul]

theorem crop_price (p : Raw.PriceOn (b.room v) q (complex m a)) :
    Price q (complex (crop pin m) a) :=
  fun x => price_complex_at.mpr
    (price hp (fun z hz => price_complex_at.mp (p z hz)) x)

theorem subset : b.room u ⊆ b.room v := fun x hx =>
  hp.support x (by rw [hp.one x hx]; exact one_ne_zero)

theorem holds (z : 0.39 ≤ pin x) : x ∈ b.room v :=
  hp.support x ((show (0:K) < 0.39 by norm_num).trans_le z).ne'

end Cut

theorem Fit.room_one (hc : b.Fit) (ht : t ∈ Set.Icc 0 1) : b.room t ⊆ b.room 1 := by
  rcases ht.2.lt_or_eq with h|h
  · obtain ⟨_,hp⟩ := hc.covered.sheltered.cushion ht.1 h le_rfl
    exact Cut.subset hp
  rw [h]

theorem Fit.locality (hc : b.Fit) (ht : t ∈ Set.Icc 0 1) (hx : x ∈ b.room t) :
    b.room t ∈ Cal.hood x := by
  rw [Cal.hood_zoom]
  exact ⟨width, hc.covered.sheltered.wide ht x hx⟩

variable (b) in
structure Job (v q : ℝ) (i : b.ι) (m : Mass) : Prop where
  reg : b.Regular m
  price : Price q (complex m)
  support (a : Sky) (x : K4) : complex m a x ≠ 0 → There (b.wing i a) x
  compat (a : Sky) : Raw.PriceOn (b.room v) (q + b.margin) (Raw.div (b.studio.venue a) (complex m a))

section
variable [RawTheory]

theorem Fit.nom_hol (hc : b.Fit) : HolAt (b.nom a) x := by
  have k := ((hc.ground.warm hc).plays hc).venue
  rw [hc.lit.venue] at k
  have e : b.Sharp b.nom := by
    rw [← Site.real_complex b.nom]
    exact Lamp.Spectrum.matrix (fun i j => (k.entry i j).re)
  exact ⟨_, (e.wide.freeze a).hol x⟩

theorem mass_hol {m : Mass} (k : b.Regular m) : HolAt (m a) x :=
  ⟨_, (k.sharp.wide.freeze a).hol x⟩

variable [Logic.Theory] [HullTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
  [FourierTheory] [AxK.Theory] [Cal.ZoomTheory]

theorem Level.split (hc : b.Fit) (h : b.Level t q g f) (hv : 0 ≤ v) (hlt : v < t) :
    ∃ e : b.ι → Mass, (∀ i, b.Job v (q - Site.loss) i (e i)) ∧
      ∀ a x, x ∈ b.room v →
        ∑ i, complex (e i) a x = - b.residue g f a x := by
  have hv' : v ∈ Set.Icc 0 1 := ⟨hv, hlt.le.trans h.time.2⟩
  obtain ⟨pin,hp⟩ := hc.covered.sheltered.cushion hv hlt h.time.2
  let m := Site.real (- b.residue g f)
  let d := crop pin m
  have neg : b.Solid (- b.residue g f) := (h.plays hc).F1_solid.neg
  have cm : complex m = - b.residue g f := neg.to_real
  have kd : b.Regular d := Cut.reg hp neg.regular
  have pd : Price q d := price_complex.mp (fun a => Cut.crop_price hp (by
    rw [cm]; exact (h.price1 a).neg))
  have de (a x) (hx : x ∈ b.room v) : complex d a x = - b.residue g f a x := by
    rw [Cut.crop_eq hp hx, cm]; rfl
  have price (a x) (hx : x ∈ b.room v) :
      Price (q + b.margin) (EE.Spot.divDen (b.nom a) (d a) x) := by
    apply (div_real hc.nom_hol (mass_hol kd)).mp
    have nice : Cal.niceM (b.residue g f a) x := Cal.niceM_zoom.mpr
      ⟨_, (((h.plays hc).F1_solid.sharp.wide).freeze a).hol x⟩
    have lin := EE.Spot.divDen_linear (b.studio.venue a)
    rw [← hc.lit.venue, Raw.div, ← lin.congr nice.neg (k := complex d a)
      (Filter.mem_of_superset (hc.locality hv' hx) (fun _ hy => (de a _ hy).symm)),
      lin.neg nice]
    exact (h.compatible hc (Cut.subset hp hx)).neg
  obtain ⟨e,w⟩ := hc.covered.split kd pd
  refine ⟨e, fun i => ⟨w.reg i, price_complex.mpr (w.price i), ?_, ?_⟩, ?_⟩
  · intro a x hne
    apply w.support i a x
    intro z
    exact hne (Matrix.ext fun _ _ => by rw [complex, z]; exact KC.ofK_zero)
  · intro a x hx
    rw [hc.lit.venue, sub_add_eq_add_sub]
    exact (div_real hc.nom_hol (mass_hol (w.reg i))).mpr
      (w.compat i a x (hc.room_one hv' hx) _ (price a x hx))
  · intro a x hx
    rw [← de a x hx, complex, ← w.sum a x (hc.room_one hv' hx)]
    exact (map_sum (algebraMap K KC).mapMatrix _ _).symm

end

/-! ## Booth replies -/

local notation "Row" => Fin 3

variable (b) in
def order : Rescue.Order Unit Row where
  sky := Prod.snd
  tape := b.tape Unit
  pair i j φ := i = j ∧ Ward.Lattice b.mz φ

theorem tensor_iff (F : Seat Unit Row → MF) :
    Tensor b.order F ↔ b.Solid (fun a => F ((), a)) := by
  constructor
  · intro h
    exact ⟨fun _ => h.symm _, fun _ => h.real _, Lamp.Spectrum.matrix (fun i j => h.rows i j ()),
      fun a φ hp => (Site.pull_iff ..).mpr (h.rotate ⟨rfl,hp⟩)⟩
  · intro h
    refine ⟨fun i => h.symm i.2, fun i => h.reality i.2, fun i j _ => h.sharp.entry i j, ?_⟩
    rintro i j φ ⟨rfl,hp⟩
    exact (Site.pull_iff ..).mp (h.period i.2 φ hp)

variable {pin : K4 → K}
section
variable [RawTheory] [HullTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
  [FourierTheory] [AxK.Theory]

theorem Fit.armor (hc : b.Fit) (i) : Armor b.year (b.booth i) b.order where
  mild := mild_sky
  sound := hc.lit.weather.sound hc.toGood ⟨trivial, fun _ _ => trivial⟩
  star h t := (h t).conjKC
  wide h t := (h t).wide.mono hc.allow
  sync := by
    rintro j k φ ⟨rfl,hp⟩
    exact hc.covered.sync i _ _ hp

variable [Logic.Theory] [BonusTheory]

theorem Level.demand (hc : b.Fit) (h : b.Level t q g f)
    (hu : u ∈ Set.Icc 0 1) (hv : b.room v ⊆ b.room t) (hp : b.Pad u v pin)
    {i m r} (j : b.Job v r i m) :
    Demand b.year (b.booth i) b.order r (fun k => complex m k.2) (b.room u) pin where
  armor := hc.armor i
  tensor := (tensor_iff _).mpr j.reg.solid
  price k := j.price.apply k.2
  support k x := j.support k.2 x
  compatible k x hx := j.compat k.2 x (Cut.holds hp hx.1)
  porch := {
    range := hp.range
    wide := (hp.sharp.wide.mono hc.allow).freeze 0
    band := ⟨fun _ => hp.sharp.ofK, fun hξ _ =>
      hp.sharp.phase (fun x => Price.one.of_le (hp.range x).1 (hp.range x).2)
        (by rwa [neg_zero] at hξ)⟩
    rotate := fun hh => hp.period _ hh.2
    preserves := fun k => hp.preserves i k.2
    covers := fun k p hx h₁ h₂ => ⟨hc.covered.sheltered.covers i k.2 hu p hx h₁ h₂,
      by rw [hp.one _ hx]; norm_num⟩
    reserve := fun _ _ hx => h.reserve hc (hv (Cut.holds hp hx.1))
  }

end

/-! ### Combining signals -/

theorem Clean.add [RawTheory] [ArcTheory] (hc : b.Fit) {f' : b.Program}
    (s : ∀ m, b.Sharp (fun a => f a m))
    (s' : ∀ m, b.Sharp (fun a => f' a m))
    (k : b.Clean a (f a)) (k' : b.Clean a (f' a)) :
    b.Clean a ((f+f') a) where
  off m h := by rw [Pi.add_apply, Pi.add_apply, k.off m h, k'.off m h, add_zero]
  pale m hm := by
    intro w p h₁ h₂
    by_cases hout : ∀ i, m ∉ (b.booth i).slots
    · rw [Pi.add_apply, Pi.add_apply, k.off m hout, k'.off m hout, add_zero]
      exact difZ_const ..
    obtain ⟨i,hi⟩ := not_forall_not.mp hout
    have reg : HolAt w.chart.pos p := by
      unfold w
      rw [hc.covered.owner i m hi]
      obtain ⟨_,z⟩ := hc.covered.positions i a
      exact ⟨_,z.hol _⟩
    have r : HolAt (f a m) (w.chart.pos p) := ⟨_, ((s m).wide.freeze a).hol _⟩
    have r' : HolAt (f' a m) (w.chart.pos p) := ⟨_, ((s' m).wide.freeze a).hol _⟩
    exact ((r.comp reg).difZ_add (r'.comp reg) _).trans (by
      rw [k.pale m hm p h₁ h₂, k'.pale m hm p h₁ h₂, add_zero])

/-! ### Fuel

A shipment from a booth, to add to any warm state.
-/

variable (b) in
structure Fuel (q : ℝ) (d : Mass) (l : b.Program) : Prop where
  reg : b.Regular d
  outside (a' x') : x' ∉ Ell.Mer.tube → d a' x' = 0
  paired (a') : b.studio.PairedProgram (l a') (l a')
  sharp (m) : b.Sharp (fun a => l a m)
  period (a' m i) : Ward.Lattice b.mz i → ∀ x, l a' m (i.pos x) = l a' m x
  clean (a') : b.Clean a' (l a')
  cost (a') : Cost b.drive b.year 3 q (complex d a') (l a')

theorem Fuel.heat [RawTheory] [ArcTheory] (hc : b.Fit) {d l}
    (k : b.Fuel q d l) (hq : 40*b.p ≤ q) (w : b.Warm g f) :
    b.Warm (g+d) (f+l) := by
  have cool : b.Cool (g+d) := {
    toRegular := w.cool.toRegular.add k.reg
    close := by
      rw [add_sub_right_comm]
      exact w.cool.close.add (price_complex.mp fun a =>
        (k.cost a).metric.mono (b.metric_floor.trans (sub_le_sub_right hq _)))
    exterior := fun a x hx => by
      rw [Pi.add_apply, Pi.add_apply, w.cool.exterior a x hx, k.outside a x hx, add_zero]
  }
  exact {
    cool := cool
    paired := fun a m x => by
      simp only [Pi.add_apply, map_add, w.paired a m x, k.paired a m x]
    sharp := fun m => (w.sharp m).add (k.sharp m)
    period := fun a m i hi x =>
      congrArg₂ (· + ·) (w.period a m i hi x) (k.period a m i hi x)
    clean := fun a => (w.clean a).add hc w.sharp k.sharp (k.clean a)
    bid := fun a => {
      g := by rw [hc.lit.venue]; exact cool.hot hc _
      f := fun m => ((w.bid a).f m).add (((k.cost a).program m).mono
        ((b.offer_floor m).trans (by gcongr)))
    }
  }

section
variable [Atlas.Geometry] [RawTheory] [ArcTheory] [FourierTheory] [Cal.ZoomTheory]

variable (b) in
def Fits (u q : ℝ) (m d : Mass) (l : b.Program) : Prop :=
  ∀ a, Raw.PriceOn (b.room u) (q + b.year.x * c 176)
    (b.studio.response b.drive a (complex d a) (l a) - complex m a)

/-- Filling up. The reply tensor can itself be cropped to the room;
this enforces the exact exterior condition. -/
theorem Fit.redeem (hc : b.Fit) (hq : 40*b.p ≤ q)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) (hp : b.Pad u v pin)
    {i m} (job : Demand b.year (b.booth i) b.order q
      (fun k => complex m k.2) (b.room u) pin) :
    ∃ d l, b.Fuel q d l ∧ b.Fits u q m d l := by
  obtain ⟨H,L,k⟩ := (hc.covered.card i).rescue (le_trans (by linarith only [b.p_pos]) hq) job
  have hs := (tensor_iff _).mp k.space
  let d := Site.real (fun a => H ((),a))
  have cd : complex d = fun a => H ((),a) := hs.to_real
  refine ⟨crop pin d, fun a => L ((),a), ?_, ?_⟩
  · exact {
      reg := Cut.reg hp hs.regular
      outside := fun a x hx => by
        have : pin x = 0 := by
          by_contra he
          exact hx (hc.tube (hc.covered.housed hv (hp.support x he)))
        rw [crop, this, zero_smul]
      paired := fun a => k.signal.real _
      sharp := fun i => k.signal.fields i ()
      period := fun a m j hj => k.signal.rotate ⟨rfl,hj⟩ m
      clean := fun a => {
        off := fun m no => k.signal.outside _ (no i)
        pale := fun m hm => by
          by_cases he : m ∈ (b.booth i).slots
          · rw [hc.covered.owner i m he]
            exact k.clean ((),a) m hm
          · rw [k.signal.outside _ he]
            exact fun _ _ _ => difZ_const ..
      }
      cost := fun a => ⟨Cut.crop_price hp (by
        rw [cd]
        exact fun x _ => (k.cost _).metric.apply x), (k.cost _).program⟩
    }
  · intro a x hx
    rw [Pi.sub_apply, response, Pi.add_apply, Raw.L]
    have nice : Cal.niceM (complex d a) x := by
      rw [cd]
      exact Cal.niceM_zoom.mpr ⟨_,(hs.sharp.wide.freeze a).hol _⟩
    rw [← (EE.Spot.linDensity_linear ..).congr nice (k := complex (crop pin d) a)
        (Filter.mem_of_superset (hc.locality hu hx) (fun _ hy => (Cut.crop_eq hp hy).symm)), cd]
    exact k.fit ((),a) x hx

end

/-! ## Through the last price -/

variable [RawTheory] [Logic.Theory] [HullTheory] [ArcTheory]

theorem Fuel.fill (hc : b.Fit) (hq : 40*b.p ≤ q)
    {m d l} (k : b.Fuel q d l) (pay : b.Fits u q m d l)
    (w : b.Warm g f) :
    ∃ g' f', b.Warm g' f' ∧ ∀ a, Raw.PriceOn (b.room u) (q + b.year.x * c 176)
      (b.residue g' f' a - b.residue g f a - complex m a) := by
  have w' := k.heat hc hq w
  refine ⟨_,_,w',fun a x hx => ?_⟩
  have h := w.plays hc
  have h' := w'.plays hc
  have e := h.mint.edit
    (h.fine a) (h.warm a) (h'.fine a) (h'.warm a) (k.cost a)
    (by rw [complex_add, Pi.add_apply, add_sub_cancel_left])
    (by rw [Pi.add_apply, add_sub_cancel_left])
  rw [← sub_add_sub_cancel _ (b.studio.response b.drive a (complex d a) (l a))]
  exact ((e.mono (add_le_add_right b.got_edit _)).apply x).add (pay a x hx)

variable [BonusTheory] [Cal.ZoomTheory] [Atlas.Geometry]
  [ElemTheory] [IntegrationTheory] [FourierTheory] [AxK.Theory]

theorem Level.refuel (hc : b.Fit) (h : b.Level t q g f)
    (hu : 0 ≤ u) (hlt : u < t) :
    ∃ g' f', b.Level u (min b.goal (q + b.step)) g' f' := by
  classical
  have hus : u ∈ Set.Icc 0 1 := ⟨hu,hlt.le.trans h.time.2⟩
  obtain ⟨v, hv, hvt⟩ := exists_between hlt
  have hvs : v ∈ Set.Icc 0 1 := ⟨hu.trans hv.le, hvt.le.trans h.time.2⟩
  have shell := hc.covered.sheltered
  obtain ⟨pin,hp⟩ := shell.cushion hu hv hvs.2
  obtain ⟨_,hv'⟩ := shell.cushion hvs.1 hvt h.time.2
  obtain ⟨m,j,eq⟩ := h.split hc hvs.1 hvt
  have hq : 40*b.p ≤ q - Site.loss :=
    (b.request_floor hc).trans (sub_le_sub_right h.reach.1 _)
  have use (s : Finset b.ι) :
      ∃ g' f', b.Warm g' f' ∧ ∀ a, Raw.PriceOn (b.room u)
        (q - Site.loss + b.year.x * c 176)
        (b.residue g' f' a - b.residue g f a - ∑ i ∈ s, complex (m i) a) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨_,_,h.toWarm,fun a => ?_⟩
      rw [sub_self, Finset.sum_empty, sub_zero]
      exact fun _ _ => Price.zero
    | @insert i s hi ih =>
      obtain ⟨G,F,w,paid⟩ := ih
      obtain ⟨_,_,k,pay⟩ := hc.redeem hq hus hvs hp (h.demand hc hus (Cut.subset hv') hp (j i))
      obtain ⟨_,_,w',paid'⟩ := k.fill hc hq pay w
      refine ⟨_,_,w',fun a => ?_⟩
      rw [Finset.sum_insert hi, ← sub_add_sub_cancel _ (b.residue G F a) (b.residue g f a),
        add_sub_add_comm]
      exact (paid' a).add (paid a)
  obtain ⟨_,_,w,paid⟩ := use Finset.univ
  have r := h.reach
  have lo : b.start ≤ min b.goal (q + b.step) :=
    r.1.trans (le_min r.2 (le_add_of_nonneg_right b.step_pos.le))
  refine ⟨_,_,w,hus,⟨lo,min_le_left ..⟩, fun a x hx => ?_⟩
  have p := paid a x hx
  rw [Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, eq a x (Cut.subset hp hx),
    sub_neg_eq_add, sub_add_cancel] at p
  exact p.mono ((min_le_right ..).trans (by linarith only [b.got hc]))

/-- Once the blank problem is solved at its target on the sleeve,
refuel through the last price. -/
public theorem Fit.refuel (hc : b.Fit) (cool : b.Cool g)
    (blank : ∀ a, Raw.PriceOn b.sleeve (41 * b.p) (Site.take b.blank g 0 a).F) :
    ∃ g f, b.Solution g f := by
  have low : b.start ≤ b.goal := by unfold start goal; linarith only [b.p_pos]
  have one : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have base : b.Level 1 b.start g 0 := by
    have w := cool.warm hc
    refine ⟨w, one, ⟨le_rfl,low⟩,fun a => (w.price_iff hc (low.trans b.terminal) a).mp ?_⟩
    rw [take, Pi.zero_apply, hc.link]
    exact (blank a).subset (hc.covered.housed one)
  have top : ∃ t, 0 < t ∧ ∃ g f, b.Level t b.goal g f := by
    apply climb (P := fun q => ∃ t, 0 < t ∧ ∃ g f, b.Level t q g f)
      b.step_pos low ⟨_, zero_lt_one, _, _, base⟩
    rintro _ ⟨t,ht,_,_,h⟩
    obtain ⟨u,hu,hlt⟩ := exists_between ht
    exact ⟨u, hu, h.refuel hc hu.le hlt⟩
  obtain ⟨t,ht,_,_,h⟩ := top
  obtain ⟨_,hp⟩ := hc.covered.sheltered.cushion le_rfl ht h.time.2
  exact ⟨_,_,h.toWarm,fun a => (h.price hc a).subset (Cut.subset hp)⟩

end Cabin

/-! ## Returning to the blank problem: the finite iteration -/

open Ward
open scoped Matrix

/-! ### Extension of the metric correction

The raw solver works on a closed pupil with thickness. We keep all that
area in the extension. Sharp regularity across the edge is easy: the phase
components near that edge are all constant.
-/

section
omit [Forecast]

namespace Globe

abbrev full (b : Globe) : Space := { b.space with region := Set.univ }

def peel (g : Tensor) (ψ z) := g (εZ⁻¹ • z) ψ

def fill (b : Globe) (g : Tensor) : Tensor :=
  fun Z ψ => b.cup.fill (peel g ψ) (εZ • Z)

theorem fill_sub (b : Globe) (g g' : Tensor) :
    b.fill (g - g') = b.fill g - b.fill g' :=
  funext fun Z => funext fun ψ => congrFun (map_sub b.cup.fillLinear (peel g ψ) (peel g' ψ)) (εZ • Z)

variable {b : Globe} (h : b.Ready) {g : Tensor}
include h
namespace Ready

theorem unscale {z} (hz : z ∈ b.cup.through radius) : εZ⁻¹ • z ∈ b.space.region := by
  rw [h.disk, Set.mem_ofPred_eq]
  rwa [smul_inv_smul₀ (mon_pos _).ne']

theorem peel_regular (hg : Page b.space width g) (ψ) : RegularZ radius (peel g ψ) b.cup.inside where
  lifts := hg.lifts.comp (((LiftsOn.const _).smul .id).pair (.const ψ))
    (fun _ hz => ⟨h.unscale hz,trivial⟩)
  hol _ hz := by
    refine (hg.width (h.unscale (subset_kThick hz)) ψ).comp ((Hol.const _).smul .id) ?_
    intro z k
    show High _ (_ - _)
    rw [← smul_sub, show width-rVal = -εVal + radius by rw [radius_eq]; ring]
    exact (ExactPrice.mon _).inv.price.smul_high k

variable [Soft.CupTheory]

theorem laws (hg : Page b.space width g) (ψ) : b.cup.Laws radius (peel g ψ) :=
  h.cup.extends.laws (h.peel_regular hg ψ).liftsOn

theorem fill_eq (hg : Page b.space width g) {Z} (hz : Z ∈ b.space.region) :
    b.fill g Z = g Z := by
  rw [h.disk] at hz
  funext ψ
  rw [fill, (h.laws hg ψ).agree (h.peel_regular hg ψ) hz, peel, inv_smul_smul₀ (mon_pos _).ne']

theorem sample {y z} (hz : z ∈ b.cup.window y) : εZ⁻¹ • z ∈ b.space.region :=
  h.unscale (subset_kThick (h.cup.facts.window_sub _ hz))

theorem fill_cost (hg : Page b.space width g) {p} (k : b.space.Cost p g) :
    b.full.Cost p (b.fill g) :=
  fun _ _ ψ => (h.laws hg ψ).price fun _ hz => k (h.sample hz) _

theorem fill_sym (k : b.space.Sym g) : b.full.Sym (b.fill g) := by
  intro Z _ ψ
  refine (congrFun (b.cup.fill_map (peel g ψ)
    (Matrix.transposeLinearEquiv _ _ K K).toLinearMap) (εZ • Z)).symm.trans ?_
  exact b.cup.fill_congr fun _ hz => k (h.sample hz) _

theorem off {z} (hz : z ∈ b.cup.rim) : ¬ Luma.Ring (εZ⁻¹ • z) := by
  intro r
  have k := (Price.mon εVal).smul r.price
  rw [add_zero, smul_inv_smul₀ (mon_pos _).ne'] at k
  have t := (((h.cup.facts.price_ratio ..).mpr k).high eps_pos).shadows
  linarith only [t.lt ((Shadows.ofNat 2).inv (by norm_num)) (by norm_num),hz.1]

theorem flat (hg : Page b.space width g) {Z} (hz : Z ∉ b.space.region) (ψ) :
    b.fill g Z ψ = b.fill g Z 0 := by
  rw [h.disk] at hz
  have n : εZ • Z ∉ b.cup.inside := fun e => hz (subset_kThick e)
  exact b.cup.fill_congr fun _ hx => hg.reg.soft (h.sample hx)
    (h.off (h.cup.facts.window_rim n hx)) ψ

variable [FourierTheory]

theorem fill_reg (hg : Page b.space width g) : Luma.Reg b.space.wind Set.univ (b.fill g) where
  trig {Z} _ := by
    by_cases hz : Z ∈ b.space.region
    · rw [h.fill_eq hg hz]; exact hg.reg.trig hz
    rw [funext (h.flat hg hz)]; exact .const _
  soft {Z} _ r := by
    by_cases hz : Z ∈ b.space.region
    · rw [h.fill_eq hg hz]; exact hg.reg.soft hz r
    exact h.flat hg hz
  arc {z} hz _ ψ := by
    have m : Set.MapsTo z delta b.space.region := fun _ ht => h.price_region (hz.core_at ht).price
    exact (hg.reg.arc hz m ψ).congr fun _ ht => congrFun (h.fill_eq hg (m ht)).symm _

theorem fill_page (hg : Page b.space width g) : Page b.full width (b.fill g) where
  lifts := by
    have l : LiftsOn (Function.uncurry (peel g)) (Set.univ ×ˢ b.cup.inside) :=
      hg.lifts.comp (((LiftsOn.const εZ⁻¹).smul LiftsOn.id.snd).pair LiftsOn.id.fst)
        (fun _ hz => ⟨h.unscale (subset_kThick hz.2),trivial⟩)
    exact ((h.cup.extends.lifts l).comp (LiftsOn.id.snd.pair ((LiftsOn.const εZ).smul LiftsOn.id.fst))
      (fun _ _ => ⟨trivial,trivial⟩)).congr (fun _ _ => rfl)
  width {Z} _ ψ := by
    refine (((h.laws hg ψ).regular (h.peel_regular hg ψ)).hol (εZ • Z) trivial).comp
      ((Hol.const εZ).smul .id) ?_
    intro z k
    show High _ (_ - _)
    rw [← smul_sub, radius_eq]
    exact (Price.mon _).smul_high k
  reg := h.fill_reg hg

theorem encodable (hg : Page b.space width g) : Encodable b.full b.frame width (b.fill g) where
  all := rfl
  frame := h.fits.frame
  nonneg := by eprice []
  slope := h.fits.price_slope h.small
  loop := h.fits.loop h.strobe
  page := h.fill_page hg
  small := by
    refine ⟨b.space.center, by rw [← h.fits.center]; exact h.center,
      rVal - εVal, by eprice [], fun Z ψ k => b.cup.fill_far _ ?_⟩
    by_contra! n
    have p : Price 0 (εZ • Z) := by
      by_cases m : b.cup.ratio (εZ • Z) ≤ 1
      · exact h.cup.facts.price_through (subset_kThick m)
      exact (h.cup.facts.price_ratio ..).mp ((Price.ofNat 2).of_le (by linarith only [m]) (by
        linarith only [n]))
    have t := (Price.mon rVal).smul ((ExactPrice.mon εVal).inv.price.smul p)
    rw [add_zero, inv_smul_smul₀ (mon_pos _).ne'] at t
    exact k (by rw [add_sub_cancel_left]; exact t)

end Ready

/-- Metric restored in the chart: extend the change and return to Cartesian. -/
def jacket (b : Globe) (G : Tensor) : Mass :=
  b.ground + fun a => pack b.full b.frame (b.fill (G - b.active)) (Lamp.hue a)

@[expose] public def Worn (b : Globe) (G : Tensor) (g : Mass) : Prop :=
  ∀ ⦃p⦄, b.space.ring p ∈ b.space.region → ∀ a,
    b.space.view G (Lamp.hue a) p = (Ward.jac b.frame p)ᵀ * g a (cart b.frame p) * Ward.jac b.frame p

public theorem Ready.worn : b.Worn b.active b.ground :=
  fun _ hp _ => h.shows hp _

variable [Soft.CupTheory] [FourierTheory] [Atlas.Geometry]
variable {G G' : Tensor} (hg : Page b.space width G)

include hg
namespace Ready

theorem jacket_worn : b.Worn G (b.jacket G) := by
  intro p hp a
  have e := (h.encodable (hg.sub h.raw.page)).pack_cart (h.dom hp) (Lamp.hue a)
  change b.space.view _ _ _ = _ at e
  rw [Space.view_eq, h.fill_eq (hg.sub h.raw.page) hp] at e
  simp only [jacket, Pi.add_apply, mul_add, add_mul, ← e, ← h.worn hp]
  exact (add_sub_cancel _ _).symm

theorem jacket_close {q} (k : b.space.Cost q (G - b.active)) :
    Price q (b.jacket G - b.ground) := by
  rw [jacket, add_sub_cancel_left]
  have t := hg.sub h.raw.page
  exact fun _ _ => (h.encodable t).cost (h.fill_cost t k) _ _

theorem jacket_lip (hg' : Page b.space width G') {q} (k : b.space.Cost q (G - G')) :
    Price q (b.jacket G - b.jacket G') := by
  rw [jacket, jacket, add_sub_add_left_eq_sub]
  intro a x
  refine (h.encodable (hg.sub h.raw.page)).cost_sub (h.encodable (hg'.sub h.raw.page)) ?_ _ _
  rw [← fill_sub, sub_sub_sub_cancel_right]
  exact h.fill_cost (hg.sub hg') k

variable [AxK.Theory] [ArcTheory]

theorem jacket_regular (k : b.space.Sym G) : b.Regular (b.jacket G) := by
  have e := h.encodable (hg.sub h.raw.page)
  exact h.regular.add
    ⟨fun _ _ => e.symm (h.fill_sym (fun _ hz ψ => (k hz ψ).sub (h.raw.sym hz ψ))) _ _,
      e.spectrum (h.fits.region _) (fun _ => h.lamp.mer),
      fun _ => e.runs (h.fits.region _) h.strobe _⟩

end Ready
end Globe

theorem jacket_exterior (b : Globe) (G a x) (hx : x ∉ Ell.Mer.tube) :
    b.jacket G a x = b.ground a x := by
  simp only [Globe.jacket, Pi.add_apply, pack_zero _ _ _ _ hx, add_zero]

/-! ### Sending a force in -/

namespace Globe

def send (b : Globe) (f : Mass) : Tensor :=
  seatDen b.lamp b.frame (Function.uncurry f ∘ Lamp.raise 0)

@[expose] public def Seats (b : Globe) (F : Tensor) (f : Mass) : Prop :=
  ∀ ⦃p⦄, b.space.ring p ∈ b.space.region → ∀ a,
    b.space.view F (Lamp.hue a) p = den (Ward.jac b.frame p) (f a (cart b.frame p))

theorem send_sub (b : Globe) (f g : Mass) : b.send (f - g) = b.send f - b.send g :=
  seatDen_sub ..

namespace Ready

variable [Atlas.Geometry] {b : Globe} (h : b.Ready) {f : Mass}

include h

theorem send_cost {q} (k : Price q f) : b.space.Cost q (b.send f) :=
  h.fits.cost_seatDen (fun _ => h.small.mer) (fun _ _ _ => (k.apply _).apply _)

variable [ArcTheory] [FourierTheory] [ElemTheory]

theorem send_allowed (r : b.Regular f) (k : Price (s 520) f) :
    Allowed b.space width (b.send f) :=
  ⟨h.fits.page_seatDen h.small ((r.sharp.shines 0).mono h.inside) (Lamp.uniform_raise r.sharp.wide 0),
    seatDen_symm _ _ _ (fun _ => r.symm ..), h.send_cost k⟩

theorem seats [AxK.Theory] [IntegrationTheory] (r : b.Regular f) : b.Seats (b.send f) f := by
  intro p hp a
  refine (h.fits.view_seatDen h.small h.strobe ((r.sharp.shines 0).mono h.inside)
    (Lamp.uniform_raise r.sharp.wide 0) (fun φ => r.period (Lamp.addSeat 0 φ)) hp _).trans ?_
  exact congrArg _ (r.sharp.tie (Lamp.hue_addSeat ..) _)

end Ready
end Globe
end

/-! ### Combined iteration

We iterate on metrics in the weather space: each blank force produced
by the correction gets sent, restored, extended and worn back into this
space. The difference estimate does not count iterations.
-/

namespace Cabin

variable (b : Cabin)

public abbrev still (g : Mass) (a) := Site.take b.blank g 0 a

@[expose] public def gust (g : Mass) : Site.CMass :=
  fun a => -(b.still g a).corr.eval b.blank.cap

/-- A pair: metric restored from a force in the chart, and worn. -/
public structure Slip (G F : Tensor) (g f : Mass) : Prop where
  page : Page b.space width G
  allowed : Allowed b.space width F
  recover : Recover b.space G (b.space.density G - F)
  cool : b.Cool g
  force : b.Regular f
  cost : Price b.fee f
  worn : b.Worn G g
  seats : b.Seats F f

/-- Such a pair with the force accurate to high price. -/
public structure Ticket (G F : Tensor) (g f : Mass) : Prop extends b.Slip G F g f where
  steady : Price (70 * b.p) (b.gust g - complex f)

abbrev swell (g : Mass) : Mass := Site.real (b.gust g)
abbrev premium : ℝ := 0.999 * b.year.cheap 3

variable {b} (hc : b.Fit)

include hc

public theorem Fit.sizes : 0 ≤ (s 510 : ℝ) ∧ (s 510 : ℝ) ≤ s 520 ∧ s 520 ≤ b.margin :=
  ⟨by eprice [], by eprice [], by eprice [hc.year]⟩

theorem premium_net : b.fee ≤ b.premium - s 510 := by
  unfold fee premium; linarith only [hc.sizes,b.rates]

theorem premium_raw : s 520 ≤ b.premium := by
  unfold premium; linarith only [hc.sizes,b.rates]

variable [HullTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [AxK.Theory]
  [RawTheory]
variable {g g' : Mass}

namespace Cool

theorem solid (h : b.Cool g) : b.Solid (b.gust g) :=
  ((h.blank hc).corr_solid hc.blank.silent).neg

theorem swell_regular (h : b.Cool g) : b.Regular (b.swell g) :=
  (h.solid hc).regular

theorem complex_swell (h : b.Cool g) : complex (b.swell g) = b.gust g := (h.solid hc).to_real

variable [BonusTheory]

theorem swell_price (h : b.Cool g) : Price b.premium (b.swell g) := by
  rw [← price_complex, h.complex_swell hc]
  have k := h.blank hc
  exact fun a => (k.mint.gap (k.fine a) (k.warm a)).corr.eval.neg

theorem swell_lip (h : b.Cool g) (h' : b.Cool g') {q} (p : Price q (g - g')) :
    Price (q + b.premium) (b.swell g - b.swell g') := by
  rw [← price_complex, complex_sub, h.complex_swell hc, h'.complex_swell hc]
  rw [← price_complex, complex_sub] at p
  have k := h.blank hc
  have k' := h'.blank hc
  intro a
  rw [Pi.sub_apply, gust, gust, neg_sub_neg, ← Series.eval_sub]
  exact (k.mint.delta (k'.fine a) (k'.warm a) (k.fine a) (k.warm a)
    (step_single (p.apply a).sub_symm (fun _ => by rw [sub_self]; exact Price.zero))).corr.eval

end Cool

omit hc in
abbrev advanceMetric (b : Cabin) (R : Ward.Tensor → Ward.Tensor) (g : Mass) : Mass :=
  b.jacket (R (b.send (b.swell g)))

variable [Atlas.Geometry] [BonusTheory]

theorem Cool.allowed (h : b.Cool g) : Allowed b.space width (b.send (b.swell g)) :=
  hc.send_allowed (h.swell_regular hc) ((h.swell_price hc).mono (premium_raw hc))

variable [Soft.CupTheory]

section
variable {R : Ward.Tensor → Ward.Tensor} (hr : Ward.Works b.space width b.active R)
include hr

theorem Cool.slip (h : b.Cool g) :
    b.Slip (R (b.send (b.swell g))) (b.send (b.swell g)) (b.advanceMetric R g) (b.swell g) := by
  have k := h.allowed hc
  have p := hr.page k
  have s := h.swell_price hc
  have e := premium_net hc
  exact ⟨p, k, hr.recover k,
    ⟨hc.jacket_regular p (hr.sym k),
      (hc.jacket_close p (hr.near k (hc.send_cost s))).mono e, jacket_exterior _ _⟩,
    h.swell_regular hc, s.mono (by linarith only [e,hc.sizes]),
    hc.jacket_worn p, hc.seats (h.swell_regular hc)⟩

theorem Cool.advance (h : b.Cool g) (h' : b.Cool g') {q} (p : Price q (g - g')) :
    Price (q + b.fee) (b.advanceMetric R g - b.advanceMetric R g') := by
  have k := h.allowed hc
  have k' := h'.allowed hc
  have s := hc.send_cost (h.swell_lip hc h' p)
  rw [Globe.send_sub] at s
  exact (hc.jacket_lip (hr.page k) (hr.page k') (hr.lip k k' s)).mono
    (by linarith only [premium_net hc])

end

public theorem Fit.ticket : ∃ G F g f, b.Ticket G F g f := by
  obtain ⟨R,hr⟩ := hc.raw.restorable
  have pos : 0 < b.fee := by unfold fee; linarith only [b.rates]
  have fix : ∃ g, b.Cool g ∧ Price (70*b.p) (b.advanceMetric R g - g) := by
    apply climb (P := fun q => ∃ g, b.Cool g ∧ Price q (b.advanceMetric R g - g))
      pos (show 0 ≤ _ by linarith only [b.p_pos]) ⟨_, hc.ground, (hc.ground.slip hc hr).cool.close.mono pos.le⟩
    rintro _ ⟨g,h,p⟩
    have h' := (h.slip hc hr).cool
    exact ⟨_, h', (h'.advance hc hr h p).mono (min_le_right ..)⟩
  obtain ⟨g,h,p⟩ := fix
  have slip := h.slip hc hr
  refine ⟨_,_,_,_,slip,?_⟩
  rw [← slip.cool.complex_swell hc, ← complex_sub, price_complex]
  exact (slip.cool.swell_lip hc h p).mono (by unfold premium; linarith only [b.rates])

end Cabin

/-! ## The residual across frames

The ticket is not in itself a solution: restoration may have left
unaddressed the dependent rows and the phase rows. Return the price
problem to the raw residual, and gain in the divergence using the
studio. This will leave only the phase tests.
-/

open EE.Spot Filter

/-- Bare vacuum density (world coordinates). -/
@[expose] public def tensor (g : Mass) : Mass := fun a => density 0 (vol (g a)) (g a)

section
omit [Forecast]
open Cal

namespace Globe

variable {b : Globe} {G F F' : Ward.Tensor} {g f f' : Mass} {p : K4}

theorem Seats.sub (h : b.Seats F f) (h' : b.Seats F' f') :
    b.Seats (F - F') (f - f') := by
  intro p hp a
  rw [Pi.sub_apply, Pi.sub_apply, den_sub, ← h hp, ← h' hp]
  rfl

variable (hb : b.Ready)
include hb

public theorem Ready.domain (hp : b.space.ring p ∈ b.space.region) :
    ∀ᶠ y in hood p, b.space.ring y ∈ b.space.region :=
  ⟨width, fun _ hy => hb.region_wide hp (b.space.ring_mem hy)⟩

omit hb in
theorem cost_view {A : Type} [Prices A] {f : Ward.Sheet A} {q} :
    b.space.Cost q f ↔
    ∀ p, b.space.ring p ∈ b.space.region → ∀ a, Price q (b.space.view f (Lamp.hue a) p) := by
  refine ⟨fun h p hp _ => h hp _,fun h Z hz ψ => ?_⟩
  simpa only [Space.view_atlas, Matrix.mulVec_zero, add_zero, Lamp.hue_addSeat] using
    h (b.space.atlas Z 0) (by rwa [Space.ring_atlas]) (Lamp.addSeat 0 ψ)

variable [Atlas.Geometry]

public theorem Ready.jac_frame (hp : b.space.ring p ∈ b.space.region) :
    Ward.Frame (Ward.jac b.frame p) :=
  hb.fits.frame.jac_frame (hb.dom hp)

public theorem Seats.cost {q} (h : b.Seats F f) :
    b.space.Cost q F ↔ ∀ a, Raw.PriceOn b.sleeve q (complex f a) := by
  rw [cost_view]
  constructor
  · intro k a x hx
    obtain ⟨p,hp,rfl⟩ := hb.fits.wall_surj hx
    rw [price_complex_at, ← (hb.jac_frame hp).den_iff, ← h hp]
    exact k p hp a
  · intro k p hp a
    rw [h hp, (hb.jac_frame hp).den_iff, ← price_complex_at]
    exact k a _ (hb.fits.cart_wall hp)

namespace Ready

theorem nice (hp : b.space.ring p ∈ b.space.region) :
    niceV (cart b.frame) p :=
  niceV_zoom.mpr ⟨_, hb.fits.frame.cart_hol (hb.dom hp)⟩

variable [ZoomTheory]

public theorem jac_eq (hp : b.space.ring p ∈ b.space.region) :
    Jac (cart b.frame) p = Ward.jac b.frame p := by
  ext i j
  refine ((hb.nice hp).difZ_D j i).symm.trans ?_
  rw [(cart_hasDifZ _ (hb.dom hp) _).difZ]
  simp

public theorem chart (hp : b.space.ring p ∈ b.space.region) :
    IsChartAt (cart b.frame) p :=
  ⟨hb.nice hp, by rw [hb.jac_eq hp]; exact (hb.jac_frame hp).det.ne_zero⟩

end Ready

variable [ZoomTheory]

theorem Worn.pull (h : b.Worn G g) (hp : b.space.ring p ∈ b.space.region) (a) :
    EE.Spot.pull (cart b.frame) (g a) =ᶠ[hood p] b.space.view G (Lamp.hue a) := by
  refine (hb.domain hp).mono fun _ hy => ?_
  rw [h hy, EE.Spot.pull, jac_self, hb.jac_eq hy]; rfl

theorem Seats.pull (h : b.Seats F f) (hp : b.space.ring p ∈ b.space.region) (a) :
    -pullDen (cart b.frame) (f a) =ᶠ[hood p] b.space.view F (Lamp.hue a) := by
  refine (hb.domain hp).mono fun _ hy => ?_
  rw [h hy, Pi.neg_apply, pullDen, jac_self, hb.jac_eq hy, den, neg_smul]

variable [EE.Theory]

theorem Worn.seats [AxK.Theory] (h : b.Worn G g) (k : ∀ a x, IsMetricAt (g a) x) :
    b.Seats (b.space.density G) (tensor g) := by
  intro p hp a
  have j := hb.chart hp
  let v := EE.Spot.pull (cart b.frame) (g a)
  have n : niceM v p := ((k _ _).pull j).nice
  have e := h.pull hb hp a
  have t : b.space.view (b.space.density G) (Lamp.hue a) p = density 0 (vol v) v p := by
    rw [Space.view_density, density, density, ← dm_congr n e, ← ddm_congr n e, vol, vol, ← hood_self e]
  rw [t]
  refine eq_of_push (hb.jac_frame hp).unit ?_
  rw [← hb.jac_eq hp, ← jac_self]
  exact j.density_push (k _ _) 0 (vol (g a)) _ (by
    unfold v; rw [vol_pull, jac_self, hb.jac_eq hp, abs_of_neg (jac_sign (hb.dom hp) hb.pos)])

theorem Seats.div (h : b.Seats F f) (w : b.Worn G g) (k : ∀ a x, IsMetricAt (g a) x)
    (n : ∀ a x, niceM (f a) x) {q}
    (d : ∀ a, Raw.PriceOn b.sleeve q (divDen (g a) (f a))) :
    b.space.Cost q (b.space.divDen G F) := by
  refine cost_view.mpr fun p hp a => ?_
  have j := hb.chart hp
  have e := w.pull hb hp a
  have s := h.pull hb hp a
  have m := k a (cart b.frame p)
  have t := nice_pullDen j (n a _)
  have eq : b.space.view (b.space.divDen G F) (Lamp.hue a) p =
      -divDen (EE.Spot.pull (cart b.frame) (g a)) (pullDen (cart b.frame) (f a)) p := by
    rw [Space.view_divDen, ← (divDen_linear _).neg t]
    change _ = divDen _ (-pullDen (cart b.frame) (f a)) _
    rw [divDen, divDen, christ, christ, ← hood_self e, ← hood_self s,
      ← dm_congr (m.pull j).nice e, ← dm_congr t.neg s]; rfl
  rw [eq, j.divDen_pull m (n a _), jac_self, hb.jac_eq hp]
  have r := hb.jac_frame hp
  simpa only [zero_add] using (r.det.price.smul (r.inv.mv (d a _ (hb.fits.cart_wall hp)))).neg

end Globe
end

section
omit [Forecast]

variable {w : ℝ} {g : Mass} {a x}
variable (h : Raw.Patch w (complex g a) x)

theorem det_complex : (complex g a x).det = KC.ofK (g a x).det :=
  ((algebraMap K KC).map_det _).symm

include h

theorem det_neg : (g a x).det < 0 := by
  have p := h.pos
  rwa [det_complex, KC.neg_re, KC.ofK_re, neg_pos] at p

theorem vol_complex : Raw.vol (complex g a) x = KC.ofK (vol (g a) x) := by
  change KC.sqrt _ = KC.ofK (K.sqrt |(g a x).det|)
  rw [det_complex, ← KC.ofK_neg, KC.sqrt_ofK (neg_pos.mpr (det_neg h)), abs_of_neg (det_neg h)]

theorem Λ_shift {Λ q} (p : Price q Λ) :
    Price (q - 11*w) (Raw.E Λ (complex g a) x - Raw.E 0 (complex g a) x) := by
  have m := h.price x mem_disc_self
  have v : Price (-2*w) (Raw.vol (complex g a) x) := by
    rw [vol_complex h]
    exact (((price_complex_at.mp m).detZ.abs.sqrt).mono (by norm_num; linarith only)).ofK
  have n : Low w (complex g a x).det := by
    have k := h.low
    rw [det_complex, KC.neg_re, KC.ofK_re] at k
    rw [det_complex]
    simpa only [neg_neg] using k.neg.ofK
  have u := m.matrix_invZ n
  rw [Raw.E, Raw.E, density, density, EE.density, EE.density, ← smul_sub,
    EE.raise, EE.raise, ← sub_mul, ← mul_sub, EE.einstein, EE.einstein, add_sub_add_left_eq_sub,
    ← sub_smul, sub_sub_sub_cancel_right, sub_zero]
  exact (((Price.ofNat 2).mul v).smul ((u.matMul (p.smul m)).matMul u)).mono (by norm_num; linarith only)

theorem tensor_raw [Cal.ZoomTheory] (n : Cal.niceM (g a) x) :
    complex (tensor g) a x = Raw.E 0 (complex g a) x := by
  have k := (scalarMap_algebraMap K KC).density_map 0 (vol (g a)) n
  rw [map_zero] at k
  refine k.symm.trans ?_
  rw [Raw.E, density, density, vol_complex h]
  rfl

end

namespace Cabin

variable {b : Cabin} (hc : b.Fit)
variable {g f : Mass} {G F : Ward.Tensor}
variable [RawTheory]

public abbrev debt (b : Cabin) (G F : Ward.Tensor) : Ward.Tensor := b.space.density G - F
@[expose] public def Paid (b : Cabin) (g : Mass) (q : ℝ) : Prop :=
  ∀ a, Raw.PriceOn b.sleeve q (b.still g a).F

include hc

public theorem Cool.metric (h : b.Cool g) (a x) : IsMetricAt (g a) x :=
  ⟨Cal.niceM_zoom.mpr ⟨_,(h.sharp.wide.freeze a).hol x⟩,
    Eventually.of_forall (h.symm a), (det_neg ((h.blank hc).patch a x)).ne⟩

variable [Cal.ZoomTheory]

theorem Cool.raw (h : b.Cool g) (a) : complex (tensor g) a = Raw.E 0 (complex g a) :=
  funext fun _ => tensor_raw ((h.blank hc).patch ..) (h.metric hc ..).nice

variable (h : b.Ticket G F g f)
include h
namespace Ticket

public theorem debt_seats [EE.Theory] [Atlas.Geometry] [AxK.Theory] :
    b.Seats (b.debt G F) (tensor g - f) :=
  (h.worn.seats hc.toReady (h.cool.metric hc)).sub h.seats

variable [ArcTheory] [Logic.Theory]

public theorem compare (a) :
    Price (70*b.p) ((b.still g a).F - complex (tensor g - f) a) := by
  have k := h.cool.blank hc
  rw [k.mint.F_eq (k.fine a), Series.eval_add, complex_sub, Pi.sub_apply, h.cool.raw hc]
  have u := k.mint.bare (k.fine a) (k.warm a)
  rw [k.g0] at u
  have cap : 70*b.p + 11*b.blank.w ≤ b.year.cap := by
    rw [k.mint.w]
    eprice [b.year.pos, (3 : Year.Rank).isLt]
  have v : Price (70*b.p) (Raw.E b.blank.Λ (complex g a) - Raw.E 0 (complex g a)) :=
    fun _ => (Λ_shift (k.patch a _) hc.blank.high).mono (le_sub_iff_add_le.mpr cap)
  have s := (h.steady.apply a).neg
  rw [Pi.sub_apply, gust, neg_sub, sub_neg_eq_add, add_comm] at s
  rw [sub_sub_eq_add_sub, add_assoc, add_sub_right_comm]
  exact ((u.mono (by linarith only [cap,k.mint.w_pos])).sub_trans v).add s

theorem response {q} (hq : q ≤ 41*b.p) (k : b.Paid g q)
    (a) [AxK.Theory] [ElemTheory] :
    Raw.PriceOn b.sleeve (q + s 510) (Raw.div (complex g a) (complex f a)) := by
  have r := h.cool.blank hc
  have cmp := h.compare hc a
  rw [complex_sub, Pi.sub_apply, h.cool.raw hc, sub_sub_eq_add_sub] at cmp
  intro x hx
  have u := (r.F_wide a).hol x
  have v := (((h.force.solid.sharp.wide.mono (r.room.trans r.mint.room_le)).freeze a)).hol x
  have e := Raw.div_of_error (r.patch a x) (u.add v) (Λ:=0) (fun z _ => cmp.apply z)
  have d := r.div (hc.blank.window a hc.wide) (k a) x hx
  unfold Raw.div at e
  rw [(divDen_linear _).add (Cal.niceM_zoom.mpr ⟨_, u⟩) (Cal.niceM_zoom.mpr ⟨_, v⟩)] at e
  rw [← add_sub_cancel_left (Raw.div (complex g a) (b.still g a).F x)
    (Raw.div _ (complex f a) x)]
  refine (e.mono ?_).sub (d.mono ?_)
  · rw [r.mint.w]
    linarith only [hq,hc.sizes,b.rates]
  · unfold gain
    exact le_min (by linarith only [hq,hc.sizes,b.rates]) (by linarith only [hc.sizes,b.rates])

variable [EE.Theory] [Atlas.Geometry] [AxK.Theory]

theorem paid {q} (hq : q ≤ 41*b.p) :
    b.Paid g q ↔ b.space.Cost q (b.debt G F) := by
  rw [(h.debt_seats hc).cost hc.toReady]
  have bound : q ≤ 70*b.p := by linarith only [hq,b.p_pos]
  constructor
  · exact fun k a x hx => advance (k a x hx) (((h.compare hc a).mono bound).apply x)
  · exact fun k a x hx => advance (k a x hx) (((h.compare hc a).mono bound).sub_symm.apply x)

theorem div [ElemTheory] {q} (hq : q ≤ 41*b.p) (k : b.Paid g q) :
    b.space.Cost (q + s 510) (b.space.divDen G (b.debt G F)) := by
  have m := h.cool.metric hc
  have u (a x) : Cal.niceM (tensor g a) x :=
    (m _ _).nice_density _ (m _ _).nice_vol
  have v (a x) : Cal.niceM (f a) x := Cal.niceM_zoom.mpr ⟨_,(h.force.sharp.wide.freeze a).hol x⟩
  refine (h.debt_seats hc).div hc.toReady h.worn m (fun a x => (u a x).sub (v a x))
    (fun a x hx => ?_)
  have e : divDen (g a) (tensor g a) x = 0 := (m _ _).divDen_density 0 (m _ _).isVolumeAt
  change Price _ (divDen _ (fun y => tensor g a y - f a y) x)
  rw [(divDen_linear _).sub (u a x) (v a x), e, zero_sub]
  exact ((div_real (Cal.niceM_zoom.mp (m _ _).nice) (Cal.niceM_zoom.mp (v a x))).mp
    (h.response hc hq k a x hx)).neg

omit [Logic.Theory] [ArcTheory] in
theorem low : b.space.Cost 0 (b.debt G F) := by
  rw [(h.debt_seats hc).cost hc.toReady]
  have gnd := hc.ground
  have z : b.space.Cost 0 (b.space.density b.active) := by
    intro Z hz ψ
    rw [hc.raw.vacuum hz]; exact Price.zero
  have v := ((hc.worn.seats hc.toReady (gnd.metric hc)).cost hc.toReady).mp z
  intro a x hx
  have k := h.cool.blank hc
  have d := price_complex.mpr h.cool.close
  rw [complex_sub] at d
  have e := Raw.E_sub ((gnd.blank hc).patch a x) (k.patch a x) (Λ:=0) Price.zero
    (fun y _ => (d.sub_symm.apply a).apply y)
  rw [← gnd.raw hc, ← h.cool.raw hc] at e
  have n : 0 ≤ b.fee - 10000*b.blank.w := by
    rw [k.mint.w]; unfold fee; linarith only [b.rates]
  rw [complex_sub, Pi.sub_apply, Pi.sub_apply]
  refine (advance (v a x hx) (e.mono n)).sub ?_
  exact price_complex_at.mpr (((h.cost.apply a).apply x).mono (by unfold fee; linarith only [b.rates]))

/-- End the blank iteration if we can pass the remaining phase tests. -/
public theorem paid_of_phase [ElemTheory]
    (phase : ∀ q : ℝ, q ≤ 41*b.p → b.Paid g q →
      ∀ i, Price (q + s 510) (moment G (b.debt G F) i)) :
    b.Paid g (41*b.p) := by
  let value : b.space.region → KV 2 → KMat 4 4 := fun Z => b.debt G F Z
  have code (q : ℝ) : Price q value ↔ b.space.Cost q (b.debt G F) :=
    ⟨fun k Z hz => k ⟨Z,hz⟩, fun k Z => k Z.2⟩
  rw [h.paid hc le_rfl, ← code]
  by_contra ne
  have p := (code _).mpr (h.low hc)
  have l := Low.of_not ne
  obtain ⟨q,hq⟩ := between p l
  have e := (code q).mp hq.price
  have t := hq.price.le l
  have k := (h.paid hc t).mpr e
  obtain ⟨r,hr,er⟩ := h.recover q (p.le hq.low) e (h.div hc t k) (phase q t k)
  exact hr.not_ge (((code r).mpr er).le hq.low)

end Ticket
end Cabin

/-! ## The observable for the phase test

Identify the phase moment as an integral (at each fiber point)
over meridian box and weather angles of a Cartesian expression,
times chart Jacobian. The weather angles can be integrated without
any compensation because these fields are periodic in them.
-/

section
omit [Forecast]

public abbrev slice {A : Type} (f : Sky → K4 → A) (x : K4) (φ : KV 2) :=
  f (Lamp.addSeat 0 φ) x

namespace Globe.Ready

variable {b : Globe} (hb : b.Ready)
include hb

public theorem periodic {A R : Type} [AddCommGroup A] [Module K A] [Arcs A] [Reps A R]
    {f} (hf : b.Sharp (A:=A) f) {x} (hx : x ∈ b.sleeve) :
    PeriodicZ (slice f x) := by
  obtain ⟨Z,hz,t,z,rfl⟩ := hx
  let p := b.lamp.profile (fun x => Function.uncurry f (Lamp.raise 0 x)) Z 0 z
  have s := hf.shines 0
  have l (φ) : slice f (b.lamp.X Z t z) φ = p (φ + b.lamp.phase t z) := by
    unfold p
    rw [← s.still (hb.inside hz) t, Lamp.profile, Lamp.state, add_sub_cancel_right]
    rfl
  intro φ k hk
  rw [l,l, add_right_comm]
  exact ((s.reg z).trig (hb.inside hz)).periodic _ _ hk

end Globe.Ready

/-! ### Lifts of the density -/

local notation "X" => Sky × K4

def film : EE.Rel K (X → K) where
  r _ _ f := Lifts f
  mono h _ := h
  add := fun h k => LiftsOn.add h k
  mul := fun h k => LiftsOn.mul h k
  neg := fun h => LiftsOn.neg h
  zero := LiftsOn.const _
  one := LiftsOn.const _
  half := LiftsOn.const _

def dmField (g : Mass) (i : Fin 4) : Mass := fun a x => dm (g a) x i

theorem tensor_lifts {g : Mass} (l : Lifts (Function.uncurry g))
    (m : ∀ i, Lifts (Function.uncurry (dmField g i)))
    (t : ∀ i j, Lifts (Function.uncurry (dmField (dmField g j) i)))
    (k : ∀ a x, (g a x).det ≠ 0) :
    Lifts (Function.uncurry (tensor g)) := by
  have u : Lifts (fun y : X => (g y.1 y.2)⁻¹) :=
    ⟨fun p => (l.model p)⁻¹, fun _ hy _ hp => (l.models hy hp).inv_mat (k _ _)⟩
  have d : Lifts (fun y : X => (g y.1 y.2).det) :=
    ⟨fun p => (l.model p).det, fun _ hy _ hp => (l.models hy hp).det⟩
  exact LiftsOn.matrix (film.density_pi (Λ:=0) (μ:=0) (g:=0) (u:=0) (dg:=0) (ddg:=0)
    (μ':=fun y => vol (g y.1) y.2) (g':=Function.uncurry g) (u':=fun y => (g y.1 y.2)⁻¹)
    (dg':=fun y => dm (g y.1) y.2) (ddg':=fun y => ddm (g y.1) y.2)
    film.zero d.abs.sqrt l.entry u.entry (fun i => (m i).entry) (fun i j => (t i j).entry))

@[expose] public def sweep (i : Hand) (g : Mass) : Mass :=
  fun a x => difZ (Function.uncurry g) (a,x) (Lamp.addSeat 0 (Pi.single i 1),0)

@[expose] public def spinTest (g f : Mass) (i : Hand) (a : Sky) (x : K4) : K :=
  EE.pair (tensor g a x - f a x) (sweep i g a x)

namespace Globe.Ready

variable [HullTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [AxK.Theory]
variable {b : Globe} (hb : b.Ready) {g f : Mass} (hg : b.Sharp g)

include hb hg

theorem sharp_sweep (i) : b.Sharp (sweep i g) :=
  hg.dif hb.lamp _

variable [Cal.ZoomTheory] [RawTheory]

theorem dm_sharp (i) : b.Sharp (dmField g i) := by
  have e : Function.uncurry (dmField g i) =
      (fun y => difZ (g y.1) y.2 (Pi.single i 1)) := by
    funext y
    have n : Cal.niceM (g y.1) y.2 := Cal.niceM_zoom.mpr ⟨_, (hg.wide.freeze y.1).hol y.2⟩
    exact Matrix.ext fun _ _ => (n.difZ_D i _ _).symm
  unfold Site.Sharp
  rw [e]; exact hg.dif_spacetime hb.lamp _

theorem test_lifts (hf : b.Sharp f) (k : ∀ a x, IsMetricAt (g a) x) (i) :
    Lifts (Function.uncurry (spinTest g f i)) := by
  have d := tensor_lifts hg.wide.lifts (fun j => (hb.dm_sharp hg j).wide.lifts)
    (fun j l => (hb.dm_sharp (hb.dm_sharp hg l) j).wide.lifts) (fun _ _ => (k _ _).det_ne)
  exact film.pair_pi (p:=0) (g:=0) (h:=0) (g':=Function.uncurry (tensor g - f))
    (h':=Function.uncurry (sweep i g)) (d.sub hf.wide.lifts).entry
    (hb.sharp_sweep hg i).wide.lifts.entry

theorem test_period (hf : b.Sharp f) (i) {x} (hx : x ∈ b.sleeve) :
    PeriodicZ (slice (spinTest g f i) x) := by
  intro φ l hl
  let a := Lamp.addSeat 0 (φ+l)
  let a' := Lamp.addSeat 0 φ
  have e {h : Mass} (r : b.Sharp h) : h a x = h a' x :=
    hb.periodic r hx φ l hl
  have d : dm (g a) x = dm (g a') x := funext fun j => e (hb.dm_sharp hg j)
  have t : ddm (g a) x = ddm (g a') x :=
    funext fun j => funext fun k => e (hb.dm_sharp (hb.dm_sharp hg k) j)
  change spinTest g f i a x = spinTest g f i a' x
  unfold spinTest tensor density vol
  rw [e hf, e (hb.sharp_sweep hg i), d,t,e hg]

end Globe.Ready

theorem pair_den {J : KMat 4 4} (h : Ward.Frame J) (A B : KMat 4 4) :
    EE.pair (den J A) (Jᵀ * B * J) = -J.det * EE.pair A B := by
  rw [den, EE.smul_pair, EE.pair_eq_trace, EE.pair_eq_trace, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_mul, mul_assoc, Matrix.trace_mul_comm]
  simp only [mul_assoc]
  rw [Matrix.mul_nonsing_inv _ h.unit, mul_one, ← mul_assoc J⁻¹ᵀ, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ h.unit, Matrix.transpose_one, one_mul]

theorem Globe.Worn.swept [ArcTheory] {b : Globe} {g : Mass} {G : Ward.Tensor}
    (h : b.Worn G g) (r : b.Sharp g) {p} (hp : b.space.ring p ∈ b.space.region) (a i) :
    let J := Ward.jac b.frame p
    difZ (G (b.space.ring p)) (b.space.shift (Lamp.hue a) p) (Pi.single i 1) =
      Jᵀ * sweep i g a (cart b.frame p) * J := by
  intro J
  let x := cart b.frame p
  let v : KV 2 := Pi.single i (1:K)
  let L : KMat 4 4 →ₗ[K] KMat 4 4 := {
    toFun := fun M => Jᵀ * M * J
    map_add' := by intros; simp [mul_add,add_mul]
    map_smul' := by intros; simp }
  have u : HolAt (Function.uncurry g) (a,x) := ⟨_,r.wide.hol _⟩
  have e (a) : G (b.space.ring p) (b.space.shift (Lamp.hue a) p) = L (g a x) := h hp a
  refine HasDifZ.difZ (v:=v) (fun q => ?_)
  obtain ⟨t,k⟩ := (u.hasDifZ (Lamp.addSeat 0 v,0)).linear L q
  refine ⟨t,fun s ps hs => ?_⟩
  rw [show b.space.shift (Lamp.hue a) p + s • v =
      b.space.shift (Lamp.hue (a + s • Lamp.addSeat 0 v)) p by
    rw [Lamp.hue_add, Space.shift, Space.shift, add_right_comm]
    rw [show Lamp.hue (s • Lamp.addSeat 0 v) = s • v from ext2 rfl rfl],
    e,e]
  simpa only [Function.uncurry, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero] using! k s ps hs

end

/-! ### Reading the moment -/

section
omit [Forecast]

public abbrev box : MeasureZ (KV 2) := boxZ (fun _ => -2) (fun _ => 2)

public theorem box_iff {Z} : Z ∈ box.set ↔ ∀ i, |Z i| ≤ 2 := by
  rw [mem_boxZ_set_pi]
  apply forall_congr'
  intro i
  rw [boxZ_set_k, Set.uIcc_of_le (by norm_num), Set.mem_Icc, abs_le]

public theorem Globe.Ready.box_sub [Soft.CupTheory] {b : Globe} (hb : b.Ready) :
    box.set ⊆ b.space.region :=
  fun _ hz => hb.price_region fun i =>
    (Price.ofNat 2).of_abs_le ((box_iff.mp hz i).trans (le_abs_self _))

end

namespace Cabin

variable {b : Cabin} {G F : Ward.Tensor} {g f : Mass}
variable (hc : b.Fit) (h : b.Ticket G F g f)

namespace Ticket

variable [Atlas.Geometry] [EE.Theory] [AxK.Theory] [Cal.ZoomTheory] [RawTheory] [ArcTheory]

include hc h

theorem pair_eq {p} (hp : b.space.ring p ∈ b.space.region) (i φ) :
    let Z := b.space.ring p
    let ψ := b.space.shift φ p
    EE.pair (b.debt G F Z ψ) (difZ (G Z) ψ (Pi.single i 1)) =
    (-(Ward.jac b.frame p).det) * slice (spinTest g f i) (cart b.frame p) φ := by
  have k := h.debt_seats hc hp (Lamp.addSeat 0 φ)
  have d := h.worn.swept h.cool.sharp hp (Lamp.addSeat 0 φ) i
  rw [Space.view_eq, Lamp.hue_addSeat] at k
  rw [Lamp.hue_addSeat] at d
  dsimp only at d ⊢
  rw [k,d,pair_den (hc.jac_frame hp)]
  rfl

variable [IntegrationTheory] [FourierTheory] [HullTheory] [ElemTheory]

omit [Atlas.Geometry] [EE.Theory] in
public theorem lifts (i) : Lifts (Function.uncurry (spinTest g f i)) :=
  hc.test_lifts h.cool.sharp h.force.sharp (h.cool.metric hc) i

theorem unit {p} (hp : b.space.ring p ∈ b.space.region) (i) :
    let Z := b.space.ring p
    (∫ᶻ ψ, EE.pair (b.debt G F Z ψ) (difZ (G Z) ψ (Pi.single i 1)) ∂unitZ) =
    ∫ᶻ φ, (-(Ward.jac b.frame p).det) * slice (spinTest g f i) (cart b.frame p) φ ∂unitZ := by
  have per := hc.test_period h.cool.sharp h.force.sharp i (hc.fits.cart_wall hp)
  have l : Lifts (slice (spinTest g f i) (cart b.frame p)) :=
    (((h.lifts hc i).comp (Lamp.raise_lifts 0) (fun _ _ => trivial)).comp
      (LiftsOn.id.pair (.const (cart b.frame p))) (fun _ _ => trivial)).congr (fun _ _ => rfl)
  dsimp only
  conv_rhs => rw [integralZ_const_mul]
  conv_rhs => rw [← unitZ_translate (-(b.space.slope *ᵥ top2 p)) per l, ← integralZ_const_mul]
  refine integralZ_congr' fun ψ _ => ?_
  simpa only [Space.shift, neg_add_cancel_right] using
    h.pair_eq hc hp i (ψ + -(b.space.slope *ᵥ top2 p))

public theorem moment_eq [Soft.CupTheory] (i u) :
    moment G (b.debt G F) i =
    ∫ᶻ Z, ∫ᶻ φ,
      let p := b.space.atlas Z u
      (-(Ward.jac b.frame p).det) * slice (spinTest g f i) (cart b.frame p) φ
    ∂unitZ ∂box := by
  refine integralZ_congr' fun Z hz => ?_
  have k := hc.box_sub hz
  simpa only [Space.ring_atlas] using
    h.unit hc (p:=b.space.atlas Z u) (by rwa [Space.ring_atlas]) i

end Ticket
end Cabin

/-! ## Optical surrogate on playback -/

namespace Site

variable {s : Site} {b : Studio} {y : Year} {v : b.View}
variable [HullTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [AxK.Theory]

omit [HullTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [AxK.Theory] in
theorem rim0 {z} (hz : ExactPrice 0 z.2) : z ∈ rim y := by
  have h : 0 ≤ y.x * c 70 := mul_nonneg y.pos.le (Nat.cast_nonneg _)
  exact ⟨hz.price.mono (neg_nonpos.mpr h), hz.low.mono h⟩

variable [Lucid.LucidTheory] [RawTheory]

public theorem Plays.glint {drive} {g f} (h : s.Plays b y drive g f)
    (halo : v.Halo y 3 drive)
    (back : ∀ A ∈ v.back, s.Lucid A)
    (sync : ∀ a i, Lattice s.mz i → v.Sync y a a i) :
    s.Glint (fun a => v.H1 (take b g f a)) := by
  have col := halo.color_H1 (Q := s.tape _ (0 : MI (b.Tag Unit))) h.deck h.script
    (fun _ _ _ k => k)
  change v.Color _ _ _ (fun i => v.H1 (take b g f i.2)) at col
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro p hp
    have st := Lamp.stable_spectrum (β:=Unit) h.good.lamp
    refine st.approx (f := fun _ z => v.H1 (take b g f z.1) (z.2,p)) ?_ ()
    intro _ q _
    obtain ⟨B,hB,c⟩ := col.approx q
    refine ⟨fun i z => B i (z.1,z.2,p), hB.mapElim st
      (Hull.normal_pull id (u := fun _ (z : Sky × K4) => (z.1,z.2,p))
        (fun _ => .pair (.fst .id) (.pair (.snd .id) (.const _)))) ?_,
      fun i _ z _ => Price.sub_symm (c (i,z.1) (z.2,p) (rim0 hp))⟩
    rintro _ ⟨A,hA,_,k,rfl⟩ _ i
    exact ((back A hA).sharp p hp).cmul (k i)
  · intro a x p hp u hu hm
    refine col.arc () (u := fun t => (a,x,u t)) (.pair (.const a) (.pair (.const x) hu))
      (fun _ ht => rim0 (by simpa only [add_sub_cancel] using hp.add (mem_disc.mp (hm ht))))
      (fun A hA => (back A hA).hol a x p hp hu hm) (fun k _ => .const (k () (a,x)))
  · intro a i hi x p hp
    exact ((sync a i hi).single (h.weather.sync a i hi) (h.fine a) (h.fine a)
      (h.regular.solid.period a i hi)
      (fun m x => (h.repeats a m i hi x).symm)).H1 (rim0 hp)
  · exact (col.lifts ()).mono (fun _ hp => rim0 hp)

end Site

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Patch
