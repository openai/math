module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era.Oracle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerHours
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Waxing in two passes

We reduce effective vacuum work to horizontal tests on a sharp-width
resolver. This is an evolution down the level corridor, actually done in
two passes, with an angular curtain between levels of accuracy.
See `finish` below. We start by preparing a first rough extension and the
closure under editing.

This module deals with the effective vacuum equation; associated optics
won't be needed in the sweeps.
-/

/-!
## Draping a first extension of the metric

During an annual wake extension, set up a first new metric. Going
inward:

1. Taper from the metric already worked on this year.
2. Use the active stationary metric (GA, leased and polished to
   exact Ricci on a patch).
3. Taper to the quiet repair.

The last two steps are for a region deep enough that we want the
benefits both of exact stations and of sharp regularity moving
inward (and preservation of exact axial symmetry). It matters
that we can preserve sharp widths through the upper seam.

The construction and most of the verification are local and
formulated for the current year, irrespective of which global
case we are in, and what stacks of coupons are used.

* `Footing`: geometric background.
* `Primed.start`: first extension.
* `bay`, `Bay.good`, `Bay.sound`: corridor for a short evolution.
* `Span.kept`: editing closure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Doors XPay

section
open Ultra ZoomCalc Silo
open scoped Matrix

section
variable [Zoom]

/-- Conjugation for axial motions. -/
abbrev swing (z : K) (A : KMat 4 4) := AxK.rotM z * A * (AxK.rotM z)ᵀ

theorem swing_add (z A B) : swing z (A+B) = swing z A + swing z B := by
  rw [swing, mul_add, add_mul]

theorem swing_sub (z A B) : swing z (A-B) = swing z A - swing z B := by
  rw [swing, mul_sub, sub_mul]

theorem swing_scale (z) (k : K) (A) : swing z (k • A) = k • swing z A := by
  rw [swing, mul_smul_comm, smul_mul_assoc]

theorem flat_smul {Y : Type} [SMul K Y] [Prices Y] [PriceSMul K Y]
    {a : K} {b : Y} {p} (ha : Price 0 a) (hb : Price p b) :
    Price p (a • b) :=
  zero_add p ▸ ha.smul hb

end

variable [Request] [Design] [Forecast] [Zoom]

section
variable (e : Era)

/-- Also have a charge for the anchor patch and good metric
footing in the wake. -/
structure Footing : Prop extends Anchor e where
  repaired_gross :
    Warden.Gross e.wd e.hall e.y.time e.venue e.fake (fun _ => e.repair)
  base (v x) : e.level x ≤ 3 * e.u → Price e.bridge (e.repair x - e.nom v x)
  charged : Ext.J.Anchor.Charged e.y.year.junction e.ann e.lam e.ga
  pocket : T.Glide.ShiftRate (3 * e.basefee) e.ann.pocketBand e.ann.pocketChart
  far {x} : |e.level x| ≤ 3 * e.u → Hall.radius x < e.fake

/-- Initial commitments for the soft metric. -/
structure Primed : Prop extends Footing e where
  input_gross : Warden.Gross e.wd e.hall e.y.time e.venue e.fake e.g
  input_price (v x) : Price e.bridge (e.g v x - e.nom v x)
  input_top (v x) : x ∈ e.win e.u (3 * e.u) →
    Price (e.y.f * e.y.page.v 233.85) (e.g v x - e.ga x)
  input_warm : e.Warm (e.win e.u e.ceiling) e.g

theorem primed {plain reach} (k : Tender e plain reach) (g : Footing e)
    (wx : e.pb = false → e.Warm (e.win e.u (3 * e.u)) e.g) :
    e.Primed :=
  ⟨g, k.gross, k.price, k.top, by
    unfold ceiling
    split
    · exact k.warm ‹_›
    · exact wx (Bool.eq_false_iff.mpr ‹_›)⟩

end

/-! ## Charge and scale margins -/

/-- Anchor germ size and width. -/
abbrev ad (e : Era) := Ext.J.Anchor.outWidth e.y.year.junction
abbrev reach_patch (e : Era) := Ext.J.Anchor.reach e.ann e.ad

variable {e : Era}

namespace Calibrated

theorem bridge_pos (_h : e.Calibrated) : 0 < e.bridge := by
  unfold bridge
  split
  · xpay e.z.pos []
  · xpay e.y.pos []

theorem bridge_ok (h : e.Calibrated) :
    e.bridge ≤ e.y.f * e.y.page.v 227 := by
  unfold bridge
  split
  · xpay e.y.pos [h.step.page, h.zcut.page, h.step.x]
  · xpay e.y.pos []

variable (h : e.Calibrated)
include h

private theorem patch_widths :
    0 ≤ e.ad ∧ e.ad + 3 * e.basefee ≤ e.tz e.du ∧
      e.ad < e.du ∧ e.ad ≤ e.wd := by
  change let w := e.y.f * (e.y.page.v 241 : ℝ)⁻¹
         0 ≤ w ∧ w + 3 * e.basefee ≤ e.tz e.du ∧ w < e.du ∧ w ≤ e.wd
  dsimp only
  unfold wd tz du basefee
  split <;> xpay e.y.pos [h.ycut.page]

theorem patch {x} (hx : |e.level x| ≤ 10 * e.u) : x ∈ e.reach_patch :=
  (h.u_large hx).high h.patch_widths.2.2.1

theorem ceiling_lo : 3 * e.u ≤ e.ceiling := by
  unfold ceiling
  split <;> doors [h.lengths]

theorem ceiling_hi : e.ceiling ≤ 3 * e.DL := by
  unfold ceiling
  split <;> doors [h.lengths]

end Calibrated

namespace Anchor
variable (h : Anchor e)
include h

theorem transfer [Warden.LowTheory] {f : K → Cloth K}
    (k : Warden.Gross e.wd e.hall e.y.time e.venue e.fake f)
    (p : ∀ v x, Price e.bridge (f v x - e.nom v x)) (v x) :
    Healthy (f v x) :=
  (h.healthy v x).transfer (k.symm v x) ((p v x).high h.toCalibrated.bridge_pos)

theorem nom_cart {x} (hx : |e.level x| ≤ 3 * e.u) (v) : e.nom v x = e.ann.gCart x :=
  h.quiet _ _ (by doors [hx, h.toCalibrated.lengths])

end Anchor

namespace Footing

variable (h : e.Footing)
include h

theorem ga_close {x} (hx : |e.level x| ≤ 10 * e.u) :
    Price (e.y.f * e.y.page.v 228) (e.ga x - e.ann.gCart x) :=
  (h.charged.close _ (h.patch hx)).mono (by
    change _ ≤ e.y.f * (1.7 * e.y.page.v 230)
    xpay e.y.pos [])

theorem ga_hol {x} (hx : |e.level x| ≤ 10 * e.u) : Hol e.ga (disc e.wd x) :=
  (h.charged.rate.hol _ (h.patch hx)).mono (disc_anti h.patch_widths.2.2.2)

theorem ga_toric {x} (hx : |e.level x| ≤ 10 * e.u) : AxK.ToricAt e.ga x :=
  h.charged.toric x (h.patch hx)

/-- Sharp widths for the patch pieces. For these we can
even just pull back through the chart at a single width. -/
theorem ga_wx [ArcTheory] {p d} (k : e.Center p d)
    (ku : Fuzzy (p 2) (5 * e.u)) (v) :
    Hol (fun z => e.ga (e.ann.pocketChart z.2)) (e.ball v p d) := by
  have ad := h.patch_widths.1
  have go : 3 * e.basefee + e.ad ≤ e.tz d := by
    rw [add_comm]
    exact h.patch_widths.2.1.trans (e.tz_mono (k.du ku))
  have room := (le_add_of_nonneg_right ad).trans go
  have hz : Hol e.ann.pocketChart (disc (e.tz d) p) :=
    (h.pocket.hol _ k.band).mono (disc_anti room)
  have c := h.pocket.mapsTo_disc k.band ad
  have reach : e.ann.pocketChart p ∈ e.reach_patch :=
    h.patch (by rw [h.chart k.band, abs_of_pos k.pos]; doors [ku, h.lengths])
  have tot : Hol (fun z => e.ga (e.ann.pocketChart z)) (disc (e.tz d) p) :=
    (h.charged.rate.hol _ reach).comp hz (fun _ hx => c (disc_anti go hx))
  exact tot.comp Hol.id.snd (fun _ hx => k.into ku hx.2)

end Footing

/-! ## Draping -/

-- The rise of the upper contribution, and the strip on which
-- to incorporate GA. The latter rises early enough to be already
-- one when we want sharp widths.

private def on (e : Era) := e.ramp (1.3 * e.u) (1.5 * e.u)
private def patchMask (e : Era) :=
  e.strip (0.031e-6 * e.W) (0.038e-6 * e.W) (1.3 * e.u) (1.5 * e.u)

private def first (e : Era) (v : K) (x : KV 4) :=
  e.repair x + on e x • (e.g v x - e.repair x) +
    patchMask e x • (e.ga x - e.repair x)

namespace Calibrated

variable (h : e.Calibrated)
include h

private theorem band_ok :
    e.Strip 0 (3 * e.u) (0.031e-6 * e.W) (0.038e-6 * e.W) (1.3 * e.u) (1.5 * e.u) := by
  refine ⟨⟨h, ?_, ?_, ?_⟩, ⟨h, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals doors [h.lengths]

private theorem needed {x} (hx : patchMask e x ≠ 0) :
    |e.level x| ≤ 3 * e.u := by
  obtain ⟨lo, hi⟩ := h.band_ok.win hx
  exact (abs_of_nonneg lo).trans_le hi

private theorem small {x} (hx : |e.level x| ≤ 3 * e.u) :
    |e.level x| ≤ 10 * e.u := by
  doors [hx, h.lengths]

private theorem on_run : e.Run (1.3 * e.u) (1.5 * e.u) :=
  h.band_ok.high

private theorem off {x} (hx : e.level x ≤ 0.03e-6 * e.W) (v) :
    first e v x = e.repair x := by
  have a : on e x = 0 := h.on_run.zero (by doors [hx, h.lengths])
  have b : patchMask e x = 0 := h.band_ok.below (by doors [hx, h.lengths])
  rw [first, a, b, zero_smul, zero_smul, add_zero, add_zero]

private theorem thru {x} (hx : 1.5 * e.u ≤ e.level x) (v) :
    first e v x = e.g v x := by
  have a : on e x = 1 := h.on_run.one hx
  have b : patchMask e x = 0 := h.band_ok.above hx
  rw [first, a, b, one_smul, zero_smul, add_zero, add_sub_cancel]

private theorem middle {x} (hx : 0.038e-6 * e.W ≤ e.level x) (v) :
    first e v x = e.ga x + on e x • (e.g v x - e.ga x) := by
  have a : patchMask e x = 1 - on e x := by
    rw [patchMask, strip, h.band_ok.low.one hx]; rfl
  rw [first, a, sub_smul, one_smul]
  rw [←add_sub_assoc, add_right_comm, add_sub_cancel, add_sub_assoc, ←smul_sub,
    sub_sub_sub_cancel_right]

private theorem exact_middle {x} (hx : x ∈ e.win (0.038e-6 * e.W) (1.3 * e.u)) (v) :
    first e v x = e.ga x := by
  have a : on e x = 0 := h.on_run.zero hx.2
  rw [h.middle hx.1, a, zero_smul, add_zero]

end Calibrated

namespace Primed
variable (h : e.Primed)
include h

/-! ## Global width and symmetries -/

private theorem width [ArcTheory] [Warden.RepairTheory] :
    UniformZ e.wd (Function.uncurry (first e)) := by
  have f := h.repaired_gross.width
  have g := h.input_gross.width
  let U : Set (K × KV 4) := {z | z.2 ∈ e.win 0 (3 * e.u)}
  have reach (x) (hx : x ∈ e.win 0 (3 * e.u)) : |e.level x| ≤ 10 * e.u :=
    h.small ((abs_of_nonneg hx.1).trans_le hx.2)
  have patch : LiftsOn (fun z => e.ga z.2) U :=
    h.charged.rate.lifts.comp LiftsOn.id.snd (fun _ hz => h.patch (reach _ hz))
  constructor
  · exact (f.lifts.add ((LiftsOn.id.snd.post h.on_run.width.lifts).smul
      (g.lifts.sub f.lifts))).add
        (h.band_ok.lift LiftsOn.id.snd
          ((patch.mono (fun _ hz => hz.2)).sub (f.lifts.mono (fun _ hz => hz.1))))
  · intro x
    have small : Set.MapsTo Prod.snd (disc e.wd x) (disc e.wd x.2) :=
      fun _ hz => High.snd hz
    have move := small.mono_right (disc_anti e.rwth_wd)
    have s := (h.on_run.width.hol x.2).comp Hol.id.snd move
    exact ((f.hol x).add (s.smul ((g.hol x).sub (f.hol x)))).add <|
      h.band_ok.hol Hol.id.snd move fun hx =>
        ((h.ga_hol (reach _ hx)).comp Hol.id.snd small).sub (f.hol x)

private theorem symm (v x) : (first e v x).IsSymm := by
  have r := h.repaired_gross.symm v x
  refine (r.add (((h.input_gross.symm v x).sub r).smul (on e x))).add ?_
  by_cases z : patchMask e x = 0
  · rw [z, zero_smul]; exact Matrix.isSymm_zero
  · exact ((h.charged.symm x (h.patch (h.small (h.needed z)))).sub r).smul _

private theorem first_gross [ArcTheory] [Warden.RepairTheory] :
    Warden.Gross e.wd e.hall e.y.time e.venue e.fake (first e) where
  width := h.width
  symm := h.symm
  fake v x hx := by
    have rep : e.repair x = _ := h.repaired_gross.fake v x hx
    have z : patchMask e x = 0 :=
      by_contra fun k => (h.far (h.needed k)).not_ge hx
    rw [first, z, rep, h.input_gross.fake v x hx, sub_self, smul_zero, zero_smul,
      add_zero, add_zero]
  time {s t} hs v x := by
    have rep : e.repair (AxK.shiftT t x) = _ := h.repaired_gross.time hs v x
    unfold first on patchMask
    rw [h.on_run.time, h.band_ok.time, rep, h.input_gross.time hs]
    by_cases z : e.strip (0.031e-6 * e.W) (0.038e-6 * e.W) (1.3 * e.u) (1.5 * e.u) x = 0
    · rw [z, zero_smul, zero_smul]
    · rw [(h.ga_toric (h.small (h.needed z))).time]
  axial {z} hz v x := by
    have rep : e.repair (AxK.rot z x) = _ := h.repaired_gross.axial hz v x
    change _ = swing z (first e v x)
    unfold first on patchMask
    rw [h.on_run.rot, h.band_ok.rot, rep, h.input_gross.axial hz, swing_add, swing_add,
      swing_scale, swing_scale, swing_sub, swing_sub]
    by_cases k : e.strip (0.031e-6 * e.W) (0.038e-6 * e.W) (1.3 * e.u) (1.5 * e.u) x = 0
    · rw [k, zero_smul, zero_smul]
    · rw [(h.ga_toric (h.small (h.needed k))).axial]

/-! ## Prices -/

private theorem top (v x) (hx : x ∈ e.win (0.038e-6 * e.W) (3 * e.u)) :
    Price (e.y.f * e.y.page.v 233.85) (first e v x - e.ga x) := by
  rw [h.middle hx.1, add_sub_cancel_left]
  rcases le_total (e.level x) e.u with k | k
  · have z : on e x = 0 := h.on_run.zero (by doors [k, h.lengths])
    rw [z, zero_smul]
    exact Price.zero
  · exact flat_smul (e.ramp_price ..) (h.input_top _ _ ⟨k, hx.2⟩)

private theorem under [Warden.RepairTheory] (v x) (hx : e.level x ≤ 3 * e.u) :
    Price (e.y.f * e.y.page.v 228) (first e v x - e.repair x) := by
  rcases le_total (e.level x) (0.03e-6 * e.W) with k | k
  · rw [h.off k, sub_self]
    exact Price.zero
  have small : |e.level x| ≤ 10 * e.u := by
    rw [abs_of_pos (by doors [k, h.lengths])]
    doors [hx, h.lengths]
  have ga : Price (e.y.f * e.y.page.v 228) (e.ga x - e.repair x) := by
    rw [h.repaired (by doors [small, h.lengths])]
    exact h.ga_close small
  rcases le_total (e.level x) (0.038e-6 * e.W) with l|l
  · have z : on e x = 0 := h.on_run.zero (by doors [l, h.lengths])
    rw [first, z, zero_smul, add_zero, add_sub_cancel_left]
    exact flat_smul (e.strip_price ..) ga
  · exact ((h.top v x ⟨l, hx⟩).mono (by xpay e.y.pos [])).sub_trans ga

private theorem price [Warden.RepairTheory] (v x) :
    Price e.bridge (first e v x - e.nom v x) := by
  rcases le_total (e.level x) (3 * e.u) with k | k
  · exact ((h.under v x k).mono (h.bridge_ok.trans (by xpay e.y.pos []))).sub_trans
      (h.base v x k)
  · rw [h.thru (by doors [k, h.lengths])]
    exact h.input_price v x

/-! ## Sharp widths and full symmetry -/

private theorem first_axial (v x) (hx : x ∈ e.win (0.04e-6 * e.W) e.ceiling) (z) :
    first e v (AxK.rot z x) = swing z (first e v x) := by
  rcases le_total (1.5 * e.u) (e.level x) with k | k
  · rw [h.thru (by rw [h.rot]; exact k), h.thru k]
    exact h.input_warm.axial _ _ (by doors [hx, k, h.lengths]) _
  have t : |e.level x| ≤ 10 * e.u := by
    rw [abs_of_pos (by doors [hx, h.lengths])]
    doors [k, h.lengths]
  have ga : e.ga (AxK.rot z x) = swing z (e.ga x) :=
    (h.ga_toric t).axial z
  have l : 0.038e-6 * e.W ≤ e.level x := by doors [hx, h.lengths]
  rw [h.middle (by rw [h.rot]; exact l), h.middle l, ga, swing_add, swing_scale, swing_sub]
  unfold on
  rw [h.on_run.rot]
  rcases le_total (e.level x) e.u with k'|k'
  · rw [h.on_run.zero (by doors [k', h.lengths]), zero_smul, zero_smul]
  · rw [h.input_warm.axial _ _ ⟨k', hx.2⟩]

private theorem first_warm [ArcTheory] [ElemTheory] :
    e.Warm (e.win (0.04e-6 * e.W) e.ceiling) (first e) where
  axial := h.first_axial
  wx v p hp k d pd := by
    have r : 0.04e-6 * e.W ≤ p 2 ∧ p 2 ≤ e.ceiling :=
      h.chart hp ▸ k -- transports bounds
    have c : e.Center p d :=
      ⟨h.toCalibrated, by doors [r, h.lengths], by doors [r, h.ceiling_hi, h.lengths], pd⟩
    change Hol _ (e.ball v p d)
    have old (hu : e.u ≤ p 2) :
        Hol (fun z => e.g z.1 (e.ann.pocketChart z.2)) (e.ball v p d) :=
      h.input_warm.wx v p hp ⟨(h.chart hp).symm ▸ hu, k.2⟩ d pd
    rcases le_total (1.6 * e.u) (p 2) with a|a
    · exact (old (by doors [a, h.lengths])).congr <| fun z hz =>
        (h.thru (by doors [c.levels hz.2, a, h.lengths]) _).symm
    have ga := h.ga_wx c (by doors [a, h.lengths]) v
    rcases le_total (p 2) e.u with u|u
    · exact ga.congr fun z hz =>
        (h.exact_middle (by doors [c.levels hz.2, r, u, h.lengths]) _).symm
    · exact (ga.add ((h.on_run.wx c v).smul ((old u).sub ga))).congr fun z hz =>
        (h.middle (by doors [c.levels hz.2, r, h.lengths]) _).symm

variable [ArcTheory] [ElemTheory] [Warden.LowTheory] [Warden.RepairTheory]

private theorem first_skin : e.Skin (first e) where
  gross := h.first_gross
  price := h.price
  patch v _ hx := h.off hx v
  thru v _ hx := h.thru (by doors [hx, h.lengths]) v
  clean v x hx := h.under v x (by doors [hx, h.lengths])
  top v x hx := (h.top v x (by doors [hx, h.lengths])).mono (by xpay e.y.pos [])
  warm := h.first_warm
  healthy := h.transfer h.first_gross h.price
  high v x hx := by
    have k : |e.level x| ≤ 3 * e.u := by
      apply abs_le.mpr
      exact ⟨le_trans (by rw [neg_mul]; apply neg_le_neg; doors [h.lengths]) hx.1,
        by doors [hx, h.lengths]⟩
    rw [h.nom_cart k, ←h.repaired (by doors [k, h.lengths])]
    exact (h.under v x (by doors [hx, h.lengths])).mono (by xpay e.y.pos [])

end Primed

/-- First extension. Besides the bedding invariants, record a price before
working on better effective solve. -/
structure Start (e : Era) (g : K → Cloth K) : Prop extends Skin e g where
  close (v x) : x ∈ e.win (0.038e-6 * e.W) (3 * e.u) →
    Price (e.y.f * e.y.page.v 233.85) (g v x - e.ga x)
  seam (v x) : 1.5 * e.u ≤ e.level x → g v x = e.g v x

theorem Primed.start [ArcTheory] [ElemTheory] [Warden.LowTheory] [Warden.RepairTheory]
    (h : e.Primed) : ∃ g, e.Start g :=
  ⟨_, h.first_skin, h.top, fun v _ hx => h.thru hx v⟩

/-! ## The evolution corridor

We now fit these widths into the short radial evolution calculations.
The zone is fixed at the upper end, may vary a little at the lower
end. We want:

* global facts about depth, pitch, toric metric, etc.;
* `Skin` closed under enough of the edits as to permit evolution;
* the bare equation residual for `Start` under control as initial
  economy, irrespective of programs.
-/

open Campaign Campaign.Smear

section
variable (e : Era)

/-- Corridor for a short evolution. -/
def bay (l : K) : Window where
  b := e.ann
  l := l
  u := 2.45 * e.u
  dl := e.dW
  du := e.du
  fee := e.fee
  width := e.wd
  mv := e.mv
  mt := e.tz
  mx := e.rx
  my := e.ry

abbrev shifts := Round e.y.time.inherited e.y.time.slow

theorem mem_zone {l x} :
    x ∈ (e.bay l).zone ↔
      Fuzzy l (e.level x) ∧ Fuzzy (e.level x) (2.45 * e.u) := Iff.rfl

/-- Acceptable starting level. -/
structure Bay (l : K) : Prop extends Footing e where
  lower : 0.104e-6 * e.W ≤ l
  upper : l ≤ 0.109e-6 * e.W

variable {e}

theorem Calibrated.lam_fee (h : e.Calibrated) : Price (-e.fee) e.lam :=
  h.lam.mono (neg_nonpos.mpr e.fee_pos.le)

end

namespace Bay

variable {l : K} (h : e.Bay l)
include h

theorem pos : 0 < l := by doors [h.lengths, h.lower]

theorem good : (e.bay l).Good where
  pos := h.pos
  order := show l ≤ 2.45 * e.u by doors [h.lengths, h.upper]
  regular := by
    rw [show (e.bay l).fee / 10000 = e.basefee from mul_div_cancel_left₀ _ (by positivity)]
    exact h.regular
  fee_pos := e.fee_pos
  price_l := ⟨(Fuzzy.of_le h.upper).price h.pos.le
    (times h.W_exact (decimal (by decide))).price,
    h.W_small (t := l) (by doors [h.lower, h.lengths])⟩
  price_u := times h.u_exact (decimal (by decide))
  mv := e.mv_wd
  mono_t := e.tz_mono.monotoneOn _
  mono_x := e.rx_mono.monotoneOn _
  mono_y := e.ry_mono.monotoneOn _
  chain := h.chain

variable {x : KV 4}

theorem inside (hx : x ∈ (e.bay l).zone) :
    x ∈ e.win (0.1039e-6 * e.W) (2.46 * e.u) := by
  doors [(e.mem_zone).mp hx, h.lengths, h.lower]

theorem warm_inside (hx : x ∈ (e.bay l).zone) :
    x ∈ e.win (0.04e-6 * e.W) e.ceiling := by
  doors [h.inside hx, h.ceiling_lo, h.lengths]

theorem small (hx : x ∈ (e.bay l).zone) :
    |e.level x| ≤ 10 * e.u := by
  rw [abs_of_pos (by doors [h.inside hx, h.lengths])]
  doors [h.inside hx, h.lengths]

variable {g : Bed}

theorem deck (s : e.Skin g) :
    Deck e.shifts (e.bay l).zone g where
  period v x _ _ _ k := s.gross.time k v x
  axial v x hx := s.warm.axial v x (h.warm_inside hx)

theorem sound (s : e.Skin g) :
    (e.bay l).Sound g where
  wx v p hp hx := s.warm.wx v p hp (h.warm_inside hx)
  symm v x _ := s.gross.symm v x
  lifts := s.gross.width.lifts.mono (fun _ _ => Set.mem_univ _)
  close v x hx := by
    have k := h.inside hx
    have g1 := s.top v x (by doors [k, h.lengths])
    have g2 := h.ga_close (h.small hx)
    change Price (4 * e.wd) _
    refine (g1.mono ?_).sub_trans (g2.mono ?_) <;>
      unfold wd <;> split <;> xpay e.y.pos []

theorem ga_sound [ArcTheory] : (e.bay l).Sound (fun _ => e.ga) where
  wx v p hp hx d pd := by
    have k : 0.1039e-6 * e.W ≤ p 2 ∧ p 2 ≤ 2.46 * e.u :=
      h.chart hp ▸ h.inside hx
    exact h.ga_wx ⟨h.toCalibrated, by doors [k, h.lengths], by doors [k, h.lengths], pd⟩
      (by doors [k, h.lengths]) v
  symm _ x hx := h.charged.symm x (h.patch (h.small hx))
  lifts := h.charged.rate.lifts.comp LiftsOn.id.snd (fun _ hz => h.patch (h.small hz.2))
  close _ x hx :=
    (h.ga_close (h.small hx)).mono (by
      change 4 * e.wd ≤ _
      unfold wd
      split <;> xpay e.y.pos [])

variable [ArcTheory] [SmearTheory]

theorem ga_vac (v) (hx : x ∈ (e.bay l).zone) :
    bare e.lam (fun _ => e.ga) v x = 0 := by
  have hm : EE.IsMetric (e.ga x) :=
    ⟨h.ga_sound.symm v x hx, isUnit_iff_ne_zero.mpr
      (SmearTheory.det h.good h.ga_sound hx v).ne⟩
  have eq : EE.Spot.einstein e.lam e.ga x = 0 :=
    (hm.einstein_zero_iff (Fintype.card_fin _) ..).mpr
      (h.charged.vac _ (h.patch (h.small hx)))
  change _ • EE.raise _ (EE.Spot.einstein e.lam e.ga x) = 0
  rw [eq, EE.raise_zero, smul_zero]

private theorem bare_of (s : e.Skin g) {p} (v)
    (k : ∀ y, y ∈ (e.bay l).zone → Price p (g v y - e.ga y))
    (hx : x ∈ (e.bay l).zone) :
    Price (p - 10000 * e.wd) (bare e.lam g v x) := by
  have i := (SmearTheory.lip_bare h.good (h.sound s) h.ga_sound h.lam_fee hx
    (fun y hy => k y (SmearTheory.wide h.good hx hy))).1
  rwa [h.ga_vac v hx, sub_zero] at i

theorem bare_skin (s : e.Skin g) (v) (hx : x ∈ (e.bay l).zone) :
    Price (e.y.f * e.y.page.v 233.51) (bare e.lam g v x) :=
  (h.bare_of s v (fun y hy => s.top v y (by doors [h.inside hy, h.lengths])) hx).mono
    (by unfold wd; split <;> xpay e.y.pos [])

theorem bare_start (s : e.Start g) (v) (hx : x ∈ (e.bay l).zone) :
    Price (e.y.f * e.y.page.v 233.84) (bare e.lam g v x) :=
  (h.bare_of s.toSkin v (fun y hy => s.close v y (by doors [h.inside hy, h.lengths])) hx).mono
    (by unfold wd; split <;> xpay e.y.pos [])

end Bay

/-! ## Editing -/

/-- Conditions for accepting edits at a sweep's parameters.
For this it doesn't matter whether they'll be put to use. -/
structure Span (e : Era) {l} (s : Sweep (e.bay l)) : Prop extends e.Bay l where
  shifts : s.shifts = e.shifts
  min_price : e.y.f * e.y.page.v 233.52 ≤ s.p
  end_le : s.t' ≤ 1.9 * e.u

namespace Span

variable {l : K} {s : Sweep (e.bay l)} (h : e.Span s)
include h

variable {f g : Bed}

omit h in
theorem locality (k : s.Fix f) {v x} (hx : f v x ≠ 0) :
    ¬ Fuzzy (e.level x) l ∧ ¬ Fuzzy s.t' (e.level x) :=
  k.support v x hx

theorem lives (k : s.Fix f) {v x} (hx : f v x ≠ 0) :
    x ∈ (e.bay l).zone :=
  e.mem_zone.mpr (by doors [locality k hx, h.end_le, h.lengths])

omit h in
theorem grows (k : s.Fix f) (v) {x} (hx : Fuzzy s.t' (e.level x)) :
    (g + f) v x = g v x :=
  add_eq_left.mpr (by_contra fun kv => (locality k kv).2 hx)

/-- Sharp-width invariant. Edits are fully axial in the zone, and we
let their support do the work beyond it. -/
private theorem warm_extend (k : s.Fix f) :
    e.Warm (e.win (0.04e-6 * e.W) e.ceiling) f where
  axial v x _ := k.deck.axial v x (Set.mem_univ _)
  wx v p hp j d pd := by
    by_cases t : e.ann.pocketChart p ∈ (e.bay l).zone
    · exact k.wx v p hp t d pd
    have r : 0.04e-6 * e.W ≤ p 2 ∧ p 2 ≤ e.ceiling :=
      h.chart hp ▸ j
    have c : e.Center p d :=
      ⟨h.toCalibrated, by doors [r, h.lengths], by doors [r, h.ceiling_hi, h.lengths], pd⟩
    change Hol _ (e.ball v p d)
    refine (Hol.const 0).congr (fun z hz => Eq.symm (by_contra fun live => t (e.mem_zone.mpr ?_)))
    rw [h.chart hp]
    doors [e.mem_zone.mp (h.lives k live), c.levels hz.2]

theorem room : 4 * e.wd ≤ s.p :=
  le_trans (by unfold wd; split <;> xpay e.y.pos []) h.min_price

private theorem costs : e.y.f * e.y.page.v 228 ≤ s.p :=
  le_trans (by xpay e.y.pos []) h.min_price

section
variable (a : e.Skin g) (k : s.Fix f)
include a k

private theorem kept_gross [ArcTheory] :
    Warden.Gross e.wd e.hall e.y.time e.venue e.fake (g + f) where
  width := ⟨a.gross.width.lifts.add k.width.lifts, fun x =>
    (a.gross.width.hol x).add (k.width.hol x)⟩
  symm v x := (a.gross.symm ..).add (k.symm ..)
  fake v x hx := by
    change g v x + f v x = _
    rw [a.gross.fake v x hx]
    refine add_eq_left.mpr (by_contra fun j => (h.far ?_).not_ge hx)
    have p := h.inside (h.lives k j)
    rw [abs_of_pos (by doors [p, h.lengths])]
    doors [p, h.lengths]
  time hs v x :=
    congrArg₂ (· + ·) (a.gross.time hs v x) (k.deck.period v x
      (Set.mem_univ _) _ _ (by rw [h.shifts]; exact hs))
  axial {z} hz v x :=
    (congrArg₂ (· + ·) (a.gross.axial hz v x)
      (k.deck.axial v x (Set.mem_univ _) z)).trans (swing_add z _ _).symm

private theorem kept_price (v x) :
    Price e.bridge ((g + f) v x - e.nom v x) := by
  change Price _ (g v x + f v x - _)
  rw [add_sub_right_comm]
  exact (a.price v x).add ((k.price v x).mono
    (h.bridge_ok.trans (le_trans (by xpay e.y.pos []) h.costs)))

/-- Bedding options are closed under edits at these prices. -/
theorem kept [ArcTheory] [Warden.LowTheory] :
    e.Skin (g + f) where
  gross := h.kept_gross a k
  price := h.kept_price a k
  healthy := h.transfer (h.kept_gross a k) (h.kept_price a k)
  patch v x hx := by
    change g v x + f v x = _
    rw [a.patch v x hx]
    exact add_eq_left.mpr (by_contra fun j => (locality k j).1
      (by doors [h.lower, hx, h.lengths]))
  thru v x hx := (grows k v (by doors [hx, h.end_le])).trans (a.thru v x hx)
  clean v x hx := by
    change Price _ (g v x + f v x - _)
    rw [add_sub_right_comm]
    exact (a.clean v x hx).add ((k.price v x).mono h.costs)
  top v x hx := by
    change Price _ (g v x + f v x - _)
    rw [add_sub_right_comm]
    exact (a.top v x hx).add ((k.price v x).mono h.min_price)
  high v x hx := by
    change Price _ (g v x + f v x - _)
    rw [add_sub_right_comm]
    exact (a.high v x hx).add
      ((k.price v x).mono (le_trans (by xpay e.y.pos []) h.costs))
  warm := {
    axial v x hx z := (congrArg₂ (· + ·) (a.warm.axial v x hx z)
      ((h.warm_extend k).axial v x hx z)).trans (swing_add z _ _).symm
    wx v p hp j d pd := (a.warm.wx v p hp j d pd).add ((h.warm_extend k).wx v p hp j d pd)
  }

end

end Span

end

/-! ## Sweeping up -/

open Ultra ZoomCalc Silo
open scoped Matrix
open Campaign Campaign.Smear T.Glide

variable [Request] [Design] [Forecast] [Zoom]

section
variable (e : Era)

theorem rate0 : e.p0 = e.y.f * e.y.page.v 234.5 := by
  change _ * (10 ^ 32) ^ 0 = _
  rw [pow_zero, mul_one]

theorem rate31 : e.topRate = e.p0 * 10 ^ 992 * 10 ^ 15 := by
  change e.y.f * e.y.page.v 234.5 * (10 ^ 32) ^ 31 * 10 ^ 15 = _
  rw [e.rate0, ← pow_mul]

theorem stipend : e.basefee = e.y.x / (e.y.page.v 245 : ℝ)^90 := rfl

theorem wd_range : e.y.x * c 75 ≤ e.wd ∧ e.wd ≤ e.y.x * c 89 := by
  unfold wd; split <;> xpay e.y.pos []

/-- Common price arithmetic with hints about yearly ranks and widths. -/
scoped macro "gilt " e:term:max : tactic =>
  `(tactic| xpay ($e).y.pos [($e).rate0, ($e).rate31, ($e).stipend, ($e).wd_range])

end

/-! ## Two levels of accuracy -/

inductive Tier | bronze | gold

section
variable (e : Era)

abbrev ledgeTop := 2.45 * e.u

def lo : Tier → K
  | .bronze => 0.104e-6 * e.W
  | .gold => 0.107e-6 * e.W

def inset : Tier → K
  | .bronze => 0.105e-6 * e.W
  | .gold => 0.108e-6 * e.W

def taper : Tier → K
  | .bronze => 1.51 * e.u
  | .gold => 1.70 * e.u

def stop : Tier → K
  | .bronze => 1.69 * e.u
  | .gold => 1.85 * e.u

def bid : Tier → ℝ
  | .bronze => e.y.f * e.y.page.v 233.55
  | .gold => 55.05 * e.p0

def pay : Tier → ℝ
  | .bronze => 55.09 * e.p0
  | .gold => 8.29 * e.topRate

def net : Tier → ℝ
  | .bronze => 55.01 * e.p0
  | .gold => 8.21 * e.topRate

abbrev basic : ℝ := e.y.f * e.y.page.v 233.7

variable (i : Tier)

theorem bid_base : e.y.f * e.y.page.v 233.52 ≤ e.bid i := by
  cases i <;> rw [bid] <;> gilt e

theorem net_pay : e.net i ≤ e.pay i - e.fee - 100000 * e.fee := by
  cases i <;> rw [net, pay] <;> gilt e

/-- Two accuracy assignments on J and a collecting region on the
tier window (`zone`). Taking an additional gap between exposure
in analysis and actual claims allows for a taper. -/
def apron : Set K4 := {x | x ∈ e.J ∧ (i = .gold → ¬ e.Aperture 240 x)}

abbrev window := e.bay (e.lo i)

def course : Sweep (e.window i) :=
  ⟨e.shifts, e.inset i, e.taper i, e.stop i, e.bid i, e.pay i⟩

def sector : Set K4 :=
  {x | (Fuzzy (e.inset i) (e.level x) ∧ Fuzzy (e.level x) e.ledgeTop) ∧
    (i = .gold → ¬ e.Aperture 230 x)}

/-- Curtain between levels of accuracy. Angular taper on top
of the corridor. -/
structure Curtain (w : K4 → K) : Prop where
  price (x) : Price 0 (w x)
  on (x) : x ∈ e.sector i → w x = 1
  support (x) : x ∈ (e.window i).zone → w x ≠ 0 → x ∈ e.apron i
  time (t x) : w (AxK.shiftT t x) = w x
  rot (t x) : w (AxK.rot t x) = w x
  lifts : Lifts w
  wx (v p) : p ∈ e.ann.pocketBand → e.ann.pocketChart p ∈ (e.window i).zone →
    ∀ d, ExactPrice d (p 2) →
      Hol (fun z => w (e.ann.pocketChart z.2)) (e.ball v p d)
  sectorOK : (e.window i).Sector (e.inset i) e.ledgeTop (e.sector i)

end

section
variable {e : Era}

namespace Calibrated

variable (h : e.Calibrated) (i : Tier)
include h

theorem tiers :
    0.104e-6 * e.W ≤ e.lo i ∧ e.lo i ≤ 0.109e-6 * e.W ∧
    e.inset i ≤ 0.109e-6 * e.W ∧
    ¬ Fuzzy (e.inset i) (e.lo i) ∧
    ¬ Fuzzy (e.stop i) (e.taper i) ∧
    1.51 * e.u ≤ e.taper i ∧ e.stop i ≤ 1.9 * e.u := by
  cases i <;> rw [lo, inset, taper, stop] <;> doors [h.lengths]

theorem inset_order :
    e.lo i ≤ e.inset i ∧ e.inset i ≤ e.ledgeTop := by
  unfold ledgeTop
  doors [h.tiers i, h.lengths]

theorem zone_J : (e.window i).zone ⊆ e.J := by
  intro x hx
  rw [in_J]
  doors [h.tiers i, e.mem_zone.mp hx, h.lengths]

theorem sector_zone : e.sector i ⊆ (e.window i).zone :=
  fun _ hx => ⟨hx.1.1.trans_left (h.inset_order i).1, hx.1.2⟩

theorem sector_apron : e.sector i ⊆ e.apron i :=
  fun _ hx => ⟨h.zone_J i (h.sector_zone i hx), fun g k =>
    hx.2 g (k.mono e.y.scale.Δ_pos.le (by norm_num))⟩

theorem lower_to_upper : (e.window .gold).zone ⊆ e.sector .bronze := by
  have gt : e.inset .bronze ≤ e.lo .gold := by
    rw [inset, lo]; doors [h.lengths]
  exact fun _ hx => ⟨⟨hx.1.trans_left gt, hx.2⟩, by simp⟩

end Calibrated

theorem Footing.bay (h : e.Footing) (i) : e.Bay (e.lo i) :=
  ⟨h, (h.tiers i).1, (h.tiers i).2.1⟩

theorem Footing.span (h : e.Footing) (i) : e.Span (e.course i) :=
  ⟨h.bay i, rfl, e.bid_base i, (h.tiers i).2.2.2.2.2.2⟩

end

/-! ## Criteria for a sweepable equation

The equation `F = 0` is generally nonlocal, for example
incorporating sensitivity propagated by ruling transports.
-/

section
variable (e : Era)

abbrev bareOp := bare e.lam

def TailEq (g : Bed) (a : K) : Prop :=
  ∀ v x, Fuzzy a (e.level x) → g v x = e.g v x

/-- Criteria for the effective equation `F`. Key points:
non-bare terms respect a change of Skin at high accuracy;
portions left unedited above a level already solve it from there up;
divergence gain. -/
structure Engine (F : Bed → Bed) : Prop where
  primed : e.Primed
  curtain (i) : ∃ w, e.Curtain i w
  froth {g} : e.Skin g → e.Froth (F g)
  bare {g} : e.Skin g → ∀ v x, x ∈ e.J → Price e.basic (F g v x - e.bareOp g v x)
  lip (i) {g g' p} : e.Skin g → e.Skin g' → (∀ v x, Price p (g v x - g' v x)) →
    ∀ v x, x ∈ e.apron i →
    Price (min (e.pay i) p) ((F g v x - e.bareOp g v x) - (F g' v x - e.bareOp g' v x))
  top (i) {g a} : e.Skin g → 1.51 * e.u ≤ a → a ≤ 1.9 * e.u → e.TailEq g a →
    ∀ v x, x ∈ e.apron i → Fuzzy a (e.level x) → Price (e.pay i) (F g v x)
  flux (i) {g p} : e.Skin g → p ≤ e.pay i →
    (∀ v x, x ∈ e.sector i → Price p (F g v x)) →
    ∀ v x, x ∈ e.sector i → Price p (EE.Spot.divDen (g v) (F g v) x)

def Swept (F : Bed → Bed) (g : Bed) : Prop :=
  ∀ i v x, x ∈ e.sector i → Price (e.net i) (F g v x)

/-- Skin is ready for a pass. -/
private structure Prepared (F : Bed → Bed) (i : Tier) (g : Bed) : Prop where
  skin : e.Skin g
  top : e.TailEq g (e.taper i)
  seed (v x) : x ∈ (e.window i).zone → Price (e.bid i + e.fee) (F g v x)

/-- Result of one pass. -/
private structure Reached (F : Bed → Bed) (i : Tier) (g : Bed) : Prop where
  skin : e.Skin g
  top : e.TailEq g (e.stop i)
  field (v x) : x ∈ e.sector i →
    Price (e.pay i - e.fee - 100000 * e.fee) (F g v x)

end

variable {e : Era} {i : Tier} {F : Bed → Bed} {g : Bed}

theorem Froth.deck (r : e.Froth g) (h : e.Calibrated) (i) :
    Deck e.shifts (e.window i).zone g where
  period v x hx := r.time v x (h.zone_J i hx)
  axial v x hx := r.warm.axial v x (h.zone_J i hx)

theorem Froth.reg (r : e.Froth g) (h : e.Calibrated) (i) :
    (e.window i).Reg g where
  lifts := r.lifts.mono (fun _ hx => ⟨hx.1, h.zone_J i hx.2⟩)
  symm v x hx := r.symm v x (h.zone_J i hx)
  wx v p hp hx := r.warm.wx v p hp (h.zone_J i hx)

/-! ## Blending

The actual projected sweep uses the equation through the sector
and tapers it to a bare-change equation elsewhere. This way the
change to the non-bare part is just attenuated horizontally, and
the top condition stays simple due to pure locality of the bare
operator.
-/

section
variable {w : K4 → K} (r : e.Curtain i w)
include r

private def blend (w : K4 → K) (a b c : Bed) : Bed :=
  fun v x => w x • a v x + (1 - w x) • (b v x - c v x)

variable {a b c : Bed}

private theorem Curtain.on_blend (v) {x} (hx : x ∈ e.sector i) :
    blend w a b c v x = a v x := by
  rw [blend, r.on _ hx, sub_self, one_smul, zero_smul, add_zero]

private theorem Curtain.deck
    (ha : Deck e.shifts (e.window i).zone a) (hb : Deck e.shifts (e.window i).zone b)
    (hc : Deck e.shifts (e.window i).zone c) :
    Deck e.shifts (e.window i).zone (blend w a b c) where
  period v x hx s t k := by
    unfold blend
    rw [r.time, ha.period v x hx s t k, hb.period v x hx s t k, hc.period v x hx s t k]
  axial v x hx z := by
    unfold blend
    rw [r.rot, ha.axial v x hx z, hb.axial v x hx z, hc.axial v x hx z,
      ← swing_sub, ← swing_scale, ← swing_scale]
    exact (swing_add ..).symm

private theorem Curtain.reg [ArcTheory] (ha : (e.window i).Reg a)
    (hb : (e.window i).Reg b) (hc : (e.window i).Reg c) :
    (e.window i).Reg (blend w a b c) where
  lifts := by
    have k : LiftsOn (fun z => w z.2) (Set.univ ×ˢ (e.window i).zone : Set (K × K4)) :=
      r.lifts.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _)
    exact (k.smul ha.lifts).add (((LiftsOn.const 1).sub k).smul (hb.lifts.sub hc.lifts))
  symm v x hx :=
    ((ha.symm _ _ hx).smul _).add (((hb.symm _ _ hx).sub (hc.symm _ _ hx)).smul _)
  wx v p hp hx d k :=
    let j := r.wx v p hp hx d k
    (j.smul (ha.wx v p hp hx d k)).add (((Hol.const 1).sub j).smul
      ((hb.wx v p hp hx d k).sub (hc.wx v p hp hx d k)))

private theorem Curtain.attenuate {x p} {M : KMat 4 4} (hx : x ∈ (e.window i).zone)
    (k : x ∈ e.apron i → Price p M) :
    Price p (w x • M) := by
  by_cases hn : w x = 0
  · rw [hn, zero_smul]
    exact Price.zero
  exact flat_smul (r.price x) (k (r.support _ hx hn))

private theorem Curtain.quantity {v x p} (hx : x ∈ (e.window i).zone)
    (ha : x ∈ e.apron i → Price p (a v x)) (k : Price p (b v x - c v x)) :
    Price p (blend w a b c v x) :=
  (r.attenuate hx ha).add (flat_smul (Price.one.sub (r.price x)) k)

private theorem Curtain.relative {a' b' : Bed} {v x p} (hx : x ∈ (e.window i).zone)
    (k : x ∈ e.apron i → Price p ((a v x - b v x) - (a' v x - b' v x))) :
    Price p ((blend w a b c v x - b v x) - (blend w a' b' c v x - b' v x)) := by
  convert r.attenuate hx k using 1
  simp only [blend, sub_smul, one_smul, smul_sub]
  abel

end

/-! ## One pass -/

private abbrev solve (e : Era) (F : Bed → Bed) (w : K4 → K) (g f : Bed) :=
  blend w (F (g+f)) (e.bareOp (g+f)) (e.bareOp g)

namespace Engine
variable (r : e.Engine F)
include r

omit r in
private theorem cover (p : Prepared e F i g) {f : Bed} {a}
    (lo : e.taper i ≤ a)
    (untouched : ∀ v x, Fuzzy a (e.level x) → f v x = 0) :
    e.TailEq (g+f) a :=
  fun v x hx => (add_eq_left.mpr (untouched v x hx)).trans (p.top _ _ (hx.trans_left lo))

variable [ArcTheory] [SmearTheory]

omit [ArcTheory] in
private theorem top_bare {a} (lo : e.taper i ≤ a) (s : e.Skin g)
    {f} (s' : e.Skin (g+f))
    (untouched : ∀ v x, Fuzzy a (e.level x) → f v x = 0)
    (v x) (hx : x ∈ (e.window i).zone) (top : Fuzzy a (e.level x)) :
    Price (e.pay i) (e.bareOp (g+f) v x - e.bareOp g v x) := by
  let h := r.primed.bay i
  have dif y (hy : y ∈ disc e.wd x) :
      Price (e.pay i + 10000 * e.wd) ((g+f) v y - g v y) := by
    change Price _ (g v y + _ - _)
    rw [untouched v y, add_zero, sub_self]
    · exact Price.zero
    · exact h.move_lower (disc_anti e.rwth_wd hy) (by doors [lo, h.tiers i, h.lengths]) top
  have k := (SmearTheory.lip_bare h.good (h.sound s') (h.sound s) h.lam_fee hx dif).1
  exact k.mono (by change _ ≤ _ - 10000 * e.wd; rw [add_sub_cancel_right])

variable [Warden.LowTheory]

private theorem spec (p : Prepared e F i g) {w} (c : e.Curtain i w) :
    (e.course i).Spec e.lam g (solve e F w g) := by
  let h := r.primed.span i
  exact {
    lam := h.lam_fee
    order := by
      obtain ⟨_, _, _, j, k, _, _⟩ := h.tiers i
      refine ⟨j, ?_, k, ?_⟩
      · change ¬ Fuzzy (e.taper i) (e.inset i)
        doors [h.tiers i, h.lengths]
      · change ¬ Fuzzy (2.45 * e.u) (e.stop i)
        doors [h.tiers i, h.lengths]
    room := h.room
    sound := h.sound p.skin
    deck := h.deck p.skin
    regular f k :=
      let s := h.kept p.skin k
      c.reg ((r.froth s).reg h.toCalibrated _)
        (SmearTheory.reg_bare h.good (h.sound s) _)
        (SmearTheory.reg_bare h.good (h.sound p.skin) _)
    deck_out f k :=
      let s := h.kept p.skin k
      c.deck ((r.froth s).deck h.toCalibrated _)
        (SmearTheory.deck_bare h.good (h.sound s) (h.deck s) _)
        (SmearTheory.deck_bare h.good (h.sound p.skin) (h.deck p.skin) _)
    start v x hx := by
      rw [solve, add_zero]
      exact c.quantity hx (fun _ => p.seed _ _ hx) (by rw [sub_self]; exact Price.zero)
    lip f f' k k' q _ dif v x hx :=
      c.relative hx (r.lip i (h.kept p.skin k) (h.kept p.skin k') (p := q)
        (fun v y => by
          change Price q (g v y + f v y - (g v y + f' v y))
          rw [add_sub_add_left_eq_sub]
          exact dif v y
        ) v x)
    untouched f k a ja ka unchanged v x hx last := by
      change ¬ Fuzzy a (e.taper i) at ja
      change ¬ Fuzzy (e.stop i) a at ka
      change ¬ Fuzzy (e.level x) a at last
      have lo : e.taper i ≤ a := by doors [ja]
      have high : Fuzzy a (e.level x) := by doors [last]
      have s := h.kept p.skin k
      exact c.quantity hx
        (fun xa => r.top i s (by doors [lo, h.tiers i]) (by doors [ka, h.tiers i])
          (cover p lo unchanged) v x xa high)
        (r.top_bare lo p.skin s unchanged v x hx high)
  }

omit [Warden.LowTheory] in
private theorem start_cost (s : e.Skin g) (i) (v x) (hx : x ∈ (e.window i).zone) :
    Price 0 (F g v x) := by
  let h := r.primed.bay i
  rw [← sub_add_cancel (F g v x) (e.bareOp g v x)]
  exact ((r.bare s _ _ (h.zone_J i hx)).mono (by gilt e)).add
    ((h.bare_skin s _ hx).mono (by gilt e))

private theorem pass (p : Prepared e F i g) :
    ∃ f, (e.course i).Fix f ∧ Reached e F i (g + f) := by
  obtain ⟨w, c⟩ := r.curtain i
  let h := r.primed.span i
  obtain ⟨f, k, projected⟩ := SmearTheory.smear h.good (r.spec p c)
  have s := h.kept p.skin k
  have cv : e.TailEq (g+f) (e.stop i) :=
    cover p (by doors [h.tiers i]) (fun _ _ hx =>
      by_contra fun hn => (Span.locality k hn).2 hx)
  refine ⟨f, k, s, cv, ?_⟩
  have fee : e.pay i - e.fee ≤ e.pay i := sub_le_self _ e.fee_pos.le
  apply SmearTheory.collect h.good (h.sound s) ((r.froth s).reg h.toCalibrated _)
    c.sectorOK (q := e.pay i - e.fee)
    (fun v x hx => r.start_cost s i v x (h.sector_zone i hx))
  · intro v x hx
    have earn := projected v x (h.sector_zone i hx) hx.1.1
    rw [solve, c.on_blend v hx] at earn
    exact earn
  · intro v x hx u
    have xt : Fuzzy (e.stop i) (e.level x) := by
      rw [show e.level x = 2.45 * e.u from u]
      doors [h.lengths, h.tiers i]
    exact (r.top i s (by doors [h.tiers i]) (by doors [h.tiers i])
      cv v x (h.sector_apron i hx) xt).mono fee
  · intro p hp k v x hx
    exact (r.flux i s (hp.2.trans fee) k v x hx).mono (sub_le_self _ e.fee_pos.le)

/-! ## Running both passes -/

omit [Warden.LowTheory] in
private theorem first (s : e.Start g) : Prepared e F .bronze g where
  skin := s.toSkin
  top v x hx := by
    rw [taper] at hx
    exact s.seam _ _ (by doors [r.primed.lengths, hx])
  seed v x hx := by
    let h := r.primed.bay .bronze
    rw [bid, ← sub_add_cancel (F g v x) (e.bareOp g v x)]
    exact ((r.bare s.toSkin _ _ (h.zone_J _ hx)).mono (by gilt e)).add
      ((h.bare_start s _ hx).mono (by gilt e))

omit [ArcTheory] [SmearTheory] [Warden.LowTheory] in
private theorem second (s : Reached e F .bronze g) : Prepared e F .gold g where
  skin := s.skin
  top v x hx := s.top _ _ (hx.trans_left (by rw [stop, taper]; doors [r.primed.lengths]))
  seed v x hx :=
    (s.field _ _ (r.primed.lower_to_upper hx)).mono (by rw [pay, bid]; gilt e)

omit [ArcTheory] [Warden.LowTheory] in
private theorem final_pair (s : Reached e F .bronze g) {f}
    (k : (e.course .gold).Fix f) (s' : Reached e F .gold (g+f)) :
    e.Swept F (g+f) := by
  have close : ∀ v x, Price (e.bid .gold) ((g+f) v x - g v x) := by
    intro v x
    rw [show (g+f) v x = g v x + f v x from rfl, add_sub_cancel_left]
    exact k.price v x
  intro i v x hx
  cases i
  · let h := r.primed.bay .bronze
    have b := (SmearTheory.lip_bare h.good (h.sound s'.skin) (h.sound s.skin) h.lam_fee
      (h.sector_zone _ hx) (fun y _ => close v y)).1
    have k' := r.lip .bronze s'.skin s.skin close v x (h.sector_apron _ hx)
    rw [sub_sub_sub_comm] at k'
    rw [← sub_add_cancel (F (g+f) v x) (F g v x),
      ← sub_add_cancel (F (g+f) v x - F g v x) (e.bareOp (g+f) v x - e.bareOp g v x)]
    exact ((k'.mono (by rw [net, bid, pay]; gilt e)).add
      (b.mono (by change _ ≤ _ - 10000 * e.wd; rw [net, bid]; gilt e))).add
      ((s.field _ _ hx).mono (e.net_pay _))
  · exact (s'.field _ _ hx).mono (e.net_pay _)

/-- Get the expanded metric, with the two layers of accuracy, by
starting on a roughly extended Skin and running the two sweeps. -/
theorem finish [ElemTheory] [Warden.RepairTheory] :
    ∃ g, e.Skin g ∧ e.Swept F g := by
  obtain ⟨_, s0⟩ := r.primed.start
  obtain ⟨_, _, s1⟩ := r.pass (r.first s0)
  obtain ⟨_, k, s2⟩ := r.pass (r.second s1)
  exact ⟨_, s2.skin, r.final_pair s1 k s2⟩

end Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era
