module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Gangway
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Cruise

/-!
# Fast-phase bootstrap conditions

* Frame on active: `Zone` estimates, `Mount` cutoff.
* `View`: regularity background. `Limit`: sharp bootstrap hypothesis.
* Tube separation. Continuity (`closure`).
* Subsequent modules prove improvement.

## Fixed frame on the active tube

Use a fixed frame in labels, squeezing vertical by `Q⁻¹`, adapted to
the initial active packet. Its pushforward to physical space (`col`)
prices an impulse by pullback in circulation units `M`; same for
vorticity as a two-form (determinant `Q⁻¹`, so vector price `N`).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys.Fast
open VortexLayer LP

/-- Impulse circulation. -/
def M (d : Rigging) := d.p.a / d.Sc ^ 2

/-- Frame-vector vorticity. -/
def N (d : Rigging) := M d * d.Q

/-- Physical frame at the given label. -/
abbrev col (d : Rigging) := d.fastU.col

/-- Frame size. -/
def span (d : Rigging) (t : ℝ) := d.p.tierBudget 118000 * ((d.R t)⁻¹ + d.R t ^ 2 / d.Q)
/-- Inverse frame size. -/
def rate (d : Rigging) (t : ℝ) := d.p.tierBudget 118000 * (d.R t + d.Q / d.R t ^ 2)

attribute [trop_rule] M.eq_1 N.eq_1 span.eq_1 rate.eq_1

/-- Both geometric validity and time in range. -/
structure Zone (d : Rigging) (t : ℝ) : Prop extends d.OK where
  fast : t ∈ Icc release d.g

namespace Zone

variable {d : Rigging} {t : ℝ} (h : Zone d t)
include h

lemma row : t ∈ Icc release d.s := ⟨h.fast.1, h.fast.2.trans h.toOK.gs⟩
lemma full : t ∈ Icc release d.f := ⟨h.fast.1, h.fast.2.trans h.toOK.gf⟩

lemma rpos : 0 < d.R t := h.toOK.clock.pos h.full

/-- The geometric menu for arithmetic. -/
lemma prices :
    (d.p.h₀ / d.p.tierBudget 30500 ≤ d.h ∧ d.h ≤ d.p.tierBudget 30500 * d.p.h₀) ∧
    (d.p.q₀ / d.p.geo ≤ d.q ∧ d.q ≤ d.p.geo * d.p.q₀) ∧
    d.p.Rg / d.p.geo ≤ d.R t ∧ d.R t ≤ d.p.geo * d.Sc :=
  ⟨h.pitch, h.q, h.r_fast h.fast⟩

lemma qpos : 0 < d.Q := by payfund [h.prices]

lemma kpos : 0 < d.fastU.k t := inv_pos.mpr h.qpos

lemma span_cap : span d t ≤ d.p.tierBudget 118001 / d.q := by payfund [h.prices]

lemma rate_cap : rate d t ≤ d.p.V / d.p.E := by payfund [h.prices]

lemma down : ‖d.fastU.down t‖ ≤ (d.R t)⁻¹ + d.R t ^ 2 / d.Q := by
  rw [Frame.down, norm_smul]
  change ‖(d.R t)⁻¹‖ * ‖vertScale (d.R t ^ 3 * d.Q⁻¹)‖ ≤ _
  pay [h.rpos, h.qpos, norm_vertScale_le (d.R t ^ 3 * d.Q⁻¹)]

lemma up : ‖d.fastU.up t‖ ≤ d.R t + d.Q / d.R t ^ 2 := by
  rw [Frame.up, norm_smul]
  change ‖d.R t‖ * ‖vertScale (d.R t ^ 3 * d.Q⁻¹)⁻¹‖ ≤ _
  pay [h.rpos, h.qpos, norm_vertScale_le (d.R t ^ 3 * d.Q⁻¹)⁻¹]

lemma columns (x) : col d t x = d.U.L t x * d.fastU.down t :=
  d.fastU.col_eq h.rpos.ne' x

lemma across {x y} (hx : x ∈ d.U.dom) (hy : y ∈ d.U.dom) :
    ‖col d t x - col d t y‖ ≤ d.p.geo * dist (d.U.F t x) (d.U.F t y) := by
  rw [h.columns, h.columns, ← sub_mul]
  payfund [h.chartU.across _ h.row _ hx _ hy, h.down, h.prices]

lemma det {x} (hx : x ∈ d.U.dom) : (col d t x).det = d.Q⁻¹ :=
  d.fastU.det_col h.chartU.chart.toIsChart h.row hx

lemma norm_col {x} (hx : x ∈ d.U.dom) : ‖col d t x‖ ≤ span d t := by
  rw [h.columns]
  payfund [h.chartU.chart.norm_L h.row hx, h.down, h.prices]

lemma norm_inv {x} (hx : x ∈ d.U.dom) : ‖(col d t x).inverse‖ ≤ rate d t := by
  rw [col, d.fastU.inverse_col h.rpos.ne' h.kpos.ne']
  change ‖d.fastU.up t * (d.U.L t x).inverse‖ ≤ _
  payfund [h.chartU.chart.norm_inverse_L h.row hx, h.up, h.prices]

variable {x} (hx : x ∈ d.U.dom)
include hx

lemma det_ne : (col d t x).det ≠ 0 := by rw [h.det hx]; exact inv_ne_zero h.qpos.ne'

lemma cancel_v (w : R3) : col d t x ((col d t x).inverse w) = w := by
  rw [← mul_apply_eq_comp, mat_mul_inverse (h.det_ne hx)]; rfl

lemma cancel_m (m : R3) :
    transp (col d t x).inverse (transp (col d t x) m) = m := by
  rw [← mul_apply_eq_comp, ← transp_mul, mat_mul_inverse (h.det_ne hx), transp_one]
  rfl

lemma wedge (v w : R3) :
    transp (col d t x) (cross v w) =
      d.Q⁻¹ • cross ((col d t x).inverse v) ((col d t x).inverse w) := by
  nth_rw 1 [← h.cancel_v hx v]
  rw [transp_cross_left, adjug_eq_inverse (h.det_ne hx), h.det hx, smul_apply, cross_smul_right]

end Zone

/-- Location in the active chart. -/
abbrev Label (d : Rigging) (t) := d.U.LabelAt d.L t

/-- Exact columns extended on a sufficiently warm part of the tube. -/
structure Mount (d : Rigging) (s : Segment) (w : Reed) : Prop where
  reg : w.Good d.p (arena d) s
  rate : w.ρ = 0
  dual : ∀ t ∈ s.I, ∀ y, 0.02 ≤ d.ufire t y → w.C t y * w.B t y = 1
  columns : ∀ t ∈ s.I, ∀ {y x}, 0.02 ≤ d.ufire t y → Label d t y x →
    w.B t y = col d t x ∧ w.C t y = (col d t x).inverse
  label : ∀ t ∈ s.I, ∀ {y}, 0.02 ≤ d.ufire t y → ∃ x, Label d t y x
  grad : ∀ t ∈ s.I, ∀ y, 0.02 ≤ d.ufire t y →
    ∀ i, ‖w.C t y * partialDeriv i (w.B t) y‖ ≤ d.p.V / d.p.E

variable {d : Rigging}

lemma mount (ok : d.OK) {b} (hb : b ≤ d.g) :
    ∃ w, Mount d ⟨release, b⟩ w := by
  let s : Segment := ⟨release, b⟩
  have z {t} (ht : t ∈ s.I) : Zone d t := ⟨ok, ht.1, ht.2.trans hb⟩
  have h : Torch d d.n.U d.U s := ok.torchU le_rfl (hb.trans ok.gs)
  have hk : d.Q⁻¹ ≠ 0 := by payfund [ok.pitch, ok.q]
  obtain ⟨w, a, r, bw⟩ := h.raw (vertScale d.Q⁻¹)
    (mat_inverse_mul (by rwa [det_vertScale]))
    ((norm_vertScale_le _).trans (by payfund [ok.pitch, ok.q]))
    (by rw [inverse_vertScale hk]
        exact (norm_vertScale_le _).trans (by payfund [ok.pitch, ok.q]))
  refine ⟨w, a, r, fun _ ht _ hy => (bw _ ht _ hy).1, ?_, ?_, ?_⟩
  · intro t ht y x hy hx
    have e : w.B t y = col d t x := (bw _ ht _ hy).2.2.2.1 x hx
    refine ⟨e, ?_⟩
    rw [← one_mul (col d t x).inverse, ← (bw _ ht _ hy).1, e, mul_assoc,
      mat_mul_inverse ((z ht).det_ne hx.1), mul_one]
  · exact fun _ ht _ hy => h.label _ ht (lt_of_lt_of_le (by norm_num) hy)
  · intro t ht y hy i
    refine ((bw _ ht _ hy).2.2.2.2 i).trans ?_
    have e : (d.U.ax t).inverse * vertScale d.Q⁻¹ = d.fastU.down t := by
      rw [← show d.U.ax t * d.fastU.down t = vertScale d.Q⁻¹ from
        d.fastU.ax_down (z ht).rpos.ne', ← mul_assoc, mat_inverse_mul, one_mul]
      rw [ok.chartU.chart.det_ax (z ht).row]
      exact one_ne_zero
    dsimp only
    rw [e, d.fastU.inverse_down (z ht).rpos.ne' (z ht).kpos.ne']
    payfund [(z ht).down, (z ht).up, (z ht).prices]

end VorticityPreparation.LayerGeneration.Phys.Fast

/-!
## Fast bootstrap caps

Bootstrap on the fields themselves (three transported impulses
alongside their curls; likewise gauged variations and, on active,
curls). Two levels, strong and weak. If the weak level holds through
a prefix we call that a Limit; the goal will then be the strong level.
-/

namespace VorticityPreparation.LayerGeneration.Phys

open LP Fast

variable {d : Rigging} {k : ℕ}

/-- `false`: base impulse; `true`: gauged variation. -/
def Pair.potential (p : Pair) (B : LP.Field ℝ) : Bool → VF ℝ
  | false => p.m
  | true => p.g B

/-- Corresponding curls. -/
def Pair.vortex (p : Pair) : Bool → VF ℝ
  | false => p.w
  | true => p.w'

/-- Velocity error above background; velocity variation. -/
def Push.overlay (r : Push) (d : Rigging) : Bool → VF ℝ
  | false => r.v - d.H
  | true => r.v'

namespace Exposure
variable (x : Exposure d k)

/-- Scalar gauge starting from release. -/
def B (i) := (x.part i).gauge x.r d.L release 0

abbrev m (i) := (x.part i).potential (x.B i)
abbrev vor (i) := (x.part i).vortex
abbrev v := x.r.overlay d

lemma B_start (i) : x.B i release = 0 := Pair.gauge_init

lemma g_start (i) : x.m i true release = (x.part i).m' release := by
  change pot _ (x.B i release) = _
  simp [pot, x.B_start]
  exact grad_op.zero

end Exposure

namespace Fast

/-- Fast prefix. -/
abbrev leg (t : ℝ) : Segment := ⟨release, t⟩

variable (x : Exposure d k)

/-- Through t after release; costs high/nonsharp. -/
structure View (t : ℝ) : Prop extends day : x.Day t, zone : Zone d t where
  drift : x.r.Reg d.L (leg t).I (tier k 240) (d.p.tierBudget 265500)
  bill (i) : (x.part i).High d.L (leg t).I (tier k 240) (d.p.tierBudget 265500)
  scalar (i) : Band true d.L (leg t).I (tier k 240) (x.B i) (d.p.tierBudget 265800)
  gauged (i) : (x.part i).Gauged x.r (x.B i) (leg t).I
  sum (δ) : ∀ s ∈ (leg t).I, x.total.vortex δ s =
    x.vor .A δ s + x.vor .S δ s + x.vor .P δ s
  supply : Supply d x.r x.total (leg t).I

/-- Physical hot region mask. -/
def flame (d : Rigging) : Tag → LP.Field ℝ
  | .A => d.ufire
  | .S => d.sfire
  | .P => d.pfire

/-- Caps; no vorticity variation. -/
def Wave (i : Tag) (t : ℝ) (y : R3) (a b : ℝ) : Prop :=
  (∀ δ, ‖x.m i δ t y‖ ≤ a) ∧ ‖x.vor i false t y‖ ≤ b

/-- Tail. -/
def shadow (d : Rigging) := (d.p.bond 9000)⁻¹
/-- Loss allowed in active-frame estimates. -/
def factor (d : Rigging) := d.p.T ^ (1e-7 : ℝ)
-- Spectator and pilot target costs for `Wave`.
def specM (d : Rigging) (t) := d.p.Ts ^ 200 / d.p.V / d.W t ^ 2
def specW (d : Rigging) (t) := d.p.Ts ^ 200 / d.p.V ^ (0.33 : ℝ) / d.W t ^ 2
def pilotM (d : Rigging) := d.p.V ^ (-1.32 : ℝ)
def pilotW (d : Rigging) := d.p.V ^ (-0.65 : ℝ)

attribute [trop_rule] shadow.eq_1 factor.eq_1 specM.eq_1 specW.eq_1 pilotM.eq_1 pilotW.eq_1

/-- Active-frame components. -/
def Pairing (t : ℝ) (y : R3) (B C : Mat 3 3) (a : ℝ) : Prop :=
  ∀ δ, ‖transp B (x.m .A δ t y)‖ ≤ a * M d ∧
    ‖C (x.vor .A δ t y)‖ ≤ a * N d

/-- Pointwise bootstrap with slack in size (`α`) and regions. -/
structure Caps (t : ℝ) (α hi lo : ℝ) : Prop where
  spec (y) : Wave x .S t y (α * specM d t) (α * specW d t)
  pilot (y) : Wave x .P t y (α * pilotM d) (α * pilotW d)
  tail (i y) : flame d i t y ≤ hi → Wave x i t y (α * shadow d) (α * shadow d)
  active {y z} : lo ≤ d.ufire t y → Label d t y z →
    Pairing x t y (col d t z) (col d t z).inverse (α * factor d)

abbrev Weak (t : ℝ) := Caps x t 2 0.93 0.08

abbrev Strong (t : ℝ) := Caps x t 1 0.94 0.07

/-- Weak caps through the fast prefix. Hypothesis for improvement. -/
structure Limit (t : ℝ) : Prop extends view : View x t where
  bound : ∀ s ∈ (leg t).I, Weak x s

variable {x} {s t : ℝ}

lemma leg_mono (hs : s ∈ (leg t).I) : (leg s).I ⊆ (leg t).I :=
  Icc_subset_Icc_right hs.2

lemma Zone.left (h : Zone d t) : release ∈ (leg t).I := ⟨le_rfl, h.fast.1⟩
lemma Zone.now (h : Zone d t) : t ∈ (leg t).I := ⟨h.fast.1, le_rfl⟩
lemma Zone.shelf (h : Zone d t) : t ∈ Icc start d.f := ⟨before.trans h.fast.1, h.full.2⟩
lemma Zone.sub (h : Zone d t) (hs : s ∈ (Fast.leg t).I) : Zone d s :=
  ⟨h.toOK, hs.1, hs.2.trans h.fast.2⟩
lemma Zone.deck (h : Zone d t) : 1 ≤ d.W t := h.chartSpec.clock.one _ h.shelf
lemma Zone.docks (h : Zone d t) : Winds d t := winds h.toOK h.shelf.2

lemma View.atTime (h : View x t) (hs : s ∈ (leg t).I) : View x s :=
  ⟨h.day.mono hs, h.zone.sub hs, h.drift.mono (leg_mono hs), fun i => (h.bill i).mono (leg_mono hs),
    fun i => (h.scalar i).mono (leg_mono hs), fun i => (h.gauged i).mono (leg_mono hs),
    fun δ _ hu => h.sum δ _ (leg_mono hs hu),
    ⟨fun _ hu => h.supply.err _ (leg_mono hs hu), fun _ hu => h.supply.tangent _ (leg_mono hs hu)⟩⟩

lemma Limit.atTime (h : Limit x t) (hs : s ∈ (leg t).I) : Limit x s :=
  ⟨h.view.atTime hs, fun _ hu => h.bound _ (leg_mono hs hu)⟩

lemma Limit.current (h : Limit x t) : Weak x t := h.bound t h.now

namespace View
variable (h : View x t)
include h

lemma mHigh (i δ) : Band true d.L (leg t).I 6 (x.m i δ) (d.p.tierBudget 266000) := by
  cases δ
  · exact (h.bill i).m.trim (by payfund [])
  · exact ((h.bill i).g (h.scalar i) (by tierfee)).trim
      (by payfund [h.lengthShort, h.length_lower])

lemma wHigh (i δ) : Band true d.L (leg t).I 6 (x.vor i δ) (d.p.tierBudget 266000) := by
  cases δ
  · exact (h.bill i).w.trim (by payfund [])
  · exact (h.bill i).w'.trim (by payfund [])

lemma curl_m (i δ) : curl (x.m i δ t) = x.vor i δ t := by
  cases δ
  · exact (h.gauged i).lie.curl _ h.now
  · exact (h.gauged i).curl_g _ h.now

lemma runway : Runway d (leg t) := h.day.runway

end View

open Chamber in
/-- High control from cruise (`Day`). The sharp steps won't have to repeat
all its hypotheses: this records the needed facts through the prefix. -/
lemma openView [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
    [Stock d.p k ℝ] [Stock d.p k ℂ]
    [TinyLaw d.p]
    (h : x.Day t) (ht : t ≤ d.g) : View x t := by
  have lo : release ≤ t := h.runway.le
  have b (i) := h.startGauge (leg t) lo .rfl (h.each i)
    265700 (.const 0) (n := tier k 240)
    ((JetBoundOn.const 0).weaken (by rw [norm_zero]; pay []))
  refine ⟨h, ⟨x.w.ok, lo, ht⟩, h.reg, (fun i => (h.each i).1),
    fun i => (b i).1.weaken (by payfund []), fun i => (b i).2, ?_, h.supply⟩
  intro δ _ ht
  cases δ
  · rfl
  · exact (h.adds ht).2

end Fast
end VorticityPreparation.LayerGeneration.Phys

/-!
## Cutoffs and separation
-/

open Metric
namespace VorticityPreparation.LayerGeneration.Phys.Fast

open LP VortexLayer

variable {d : Rigging} {k : ℕ} {x : Exposure d k} {t : ℝ}

/-- Far field cutoff. -/
def radius (d : Rigging) := d.p.E ^ (-40 : ℝ)
attribute [trop_rule] radius.eq_1

namespace View
variable (h : View x t)
include h

lemma torch : Torch d d.n.U d.U (leg t) := x.w.ok.torchU le_rfl h.row.2
lemma pilot : Torch d d.pilotBase d.pilot (leg t) := x.w.ok.torchPilot le_rfl h.full.2
lemma spect : Torch d d.specBase d.spec (leg t) := x.w.ok.torchSpec before h.full.2

lemma mask (i) : Mask (arena d) (leg t) (flame d i) := by
  cases i
  · exact h.torch.mask
  · exact h.spect.mask
  · exact h.pilot.mask

lemma flareSp : bcNorm 1 (d.sfire t) ≤ d.p.V ^ (0.23 : ℝ) :=
  have hw : d.spec.R t = d.W t := rfl
  (h.spect.norm _ h.now).trans (by rw [hw, h.spec_base]; payfund [h.docks])

lemma flareP : bcNorm 1 (d.pfire t) ≤ d.p.V ^ (0.23 : ℝ) :=
  have hw : d.pilot.R t = 1 := rfl
  (h.pilot.norm _ h.now).trans (by rw [hw]; payfund [h.chartPilot.one])

lemma flare (i) : bcNorm 1 (flame d i t) ≤ d.p.V / d.p.E := by
  cases i
  · refine (h.torch.norm _ h.now).trans ?_
    rw [show d.U.R = d.R from rfl]
    payfund [h.chartU.one, h.prices]
  · exact h.flareSp.trans (by payfund [])
  · exact h.flareP.trans (by payfund [])

private lemma fireJet (i) : JetBoundOn 1 1 1 (flame d i t) univ (bcNorm 1 (flame d i t)) :=
  (((h.mask i).reg.slice t h.now).of_le (by simp)).bc h.length_pos |>.jetOn

lemma gradient (i y) :
    ‖fderiv ℝ (flame d i t) y‖ ≤ bcNorm 1 (flame d i t) := by
  simpa using (h.fireJet i y trivial).fderiv_le one_pos le_rfl

lemma thermal (i : Tag) {y z} (hy : flame d i t y ≤ 0.928)
    (hz : z ∈ closedBall y d.p.V⁻¹) : flame d i t z ≤ 0.93 := by
  have le := (h.fireJet i).norm_sub_le_unit le_rfl convex_univ (mem_univ z) (mem_univ y)
  rw [mem_closedBall, dist_eq_norm] at hz
  have cap : flame d i t z - flame d i t y ≤ 0.002 :=
    (le_abs_self _).trans (le.trans (by payfund [h.flare i, hz]))
  linarith only [cap, hy]

lemma active_at {y} (hy : y ∈ perBox d.L) (ha : 0 < d.ufire t y) :
    ∃ z ∈ d.U.dom, y = d.U.F t z := by
  obtain ⟨z, hz⟩ := h.torch.label t h.now ha
  exact ⟨z, (h.chartU.fits.labelAt_of_mem h.row hy).mp hz⟩

lemma gap {z y} (hz : z ∈ d.U.dom) (hy : y ∈ d.spec.dom) :
    radius d < dist (d.U.F t z) (d.spec.F t y) :=
  lt_of_lt_of_le (by payfund [h.q]) (h.safe.spectator _ h.fast _ hz _ hy)

lemma boxed {x y : R3} (hx : ‖x‖ ≤ d.p.seat) (hy : dist y x ≤ radius d) :
    y ∈ perBox d.L := by
  refine ball_subset_perBox _ ?_
  refine lt_of_le_of_lt (dist_triangle y x 0) ?_
  rw [dist_zero_right]
  payfund [hx, hy, h.length_lower]

lemma remote {z y} (hz : z ∈ d.U.dom) (hy : y ∈ closedBall (d.U.F t z) (radius d)) :
    d.sfire t y ≤ 0 ∧ d.pfire t y ≤ 0 := by
  have hx := h.boxed (h.chartU.near t h.row _ hz) (mem_closedBall.mp hy)
  rw [mem_closedBall, dist_comm] at hy
  constructor
  · by_contra! hs
    obtain ⟨w, hw⟩ := h.spect.label _ h.now hs
    obtain ⟨aw, rfl⟩ := (h.chartSpec.fits.labelAt_of_mem h.shelf hx).mp hw
    exact hy.not_gt (h.gap hz aw)
  · by_contra! hs
    obtain ⟨x, hx'⟩ := h.pilot.label _ h.now hs
    obtain ⟨a, rfl⟩ := (h.chartPilot.fits.labelAt_of_mem h.full hx).mp hx'
    payfund [(h.safe.pilot _ h.fast).1 _ hz _ a, hy]

lemma away {z y} (hz : z ∈ d.spec.dom) (hy : y ∈ closedBall (d.spec.F t z) (radius d)) :
    d.ufire t y ≤ 0 := by
  by_contra! ha
  obtain ⟨w, hw, rfl⟩ := h.active_at
    (h.boxed (h.chartSpec.near t h.shelf _ hz) (mem_closedBall.mp hy)) ha
  exact (h.gap hw hz).not_ge hy

end View

end VorticityPreparation.LayerGeneration.Phys.Fast

/-!
## Fast continuity step

For the caps a buffer in size and region suffices; closure then
follows once we have initial estimates and the improvement step.
-/

namespace VorticityPreparation.LayerGeneration.Phys

instance : Finite Tag :=
  Finite.of_surjective ![Tag.A, .S, .P] (by
    rintro (_ | _ | _)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩)

namespace Fast.View

open LP

variable {d : Rigging} {k : ℕ} {x : Exposure d k} {b : ℝ} (h : View x b)

/-- Pointwise reformulation using mounted columns: gates now in
physical space, so can use compactness modulo periods. -/
private def Here (x : Exposure d k) (w : Reed) (α hi lo : ℝ) (t : ℝ) (y : R3) : Prop :=
  Wave x .S t y (α * specM d t) (α * specW d t) ∧
  Wave x .P t y (α * pilotM d) (α * pilotW d) ∧
  (∀ i, flame d i t y ≤ hi → Wave x i t y (α * shadow d) (α * shadow d)) ∧
  (lo ≤ d.ufire t y → Pairing x t y (w.B t y) (w.C t y) (α * factor d))

variable {w : Reed} (hw : Mount d (leg b) w)
include hw

private lemma caps_iff {t} (ht : t ∈ (leg b).I) {α hi lo} (hl : 0.02 ≤ lo) :
    Caps x t α hi lo ↔ ∀ y, Here x w α hi lo t y := by
  constructor
  · exact fun h y => ⟨h.spec y, h.pilot y, fun i => h.tail i y, fun hy => by
      obtain ⟨z, hz⟩ := hw.label _ ht (hl.trans hy)
      obtain ⟨a, b⟩ := hw.columns _ ht (hl.trans hy) hz
      rw [a, b]
      exact h.active hy hz⟩
  · exact fun h => ⟨fun y => (h y).1, fun y => (h y).2.1, fun i y => (h y).2.2.1 i,
      fun {y} _ hy hz => by
        obtain ⟨a, b⟩ := hw.columns _ ht (hl.trans hy) hz
        rw [← b, ← a]
        exact (h y).2.2.2 hy⟩

include h

private lemma periodic {α hi lo t} (ht : t ∈ (leg b).I) :
    IsPer d.L (Here x w α hi lo t) := by
  intro j y
  unfold Here Wave Pairing
  have pB : IsPer d.L (w.B t) := hw.reg.regB.per _ ht
  have pC : IsPer d.L (w.C t) := hw.reg.regC.per _ ht
  have pu : IsPer d.L (d.ufire t) := h.torch.mask.reg.per _ ht
  have pf i : IsPer d.L (flame d i t) := (h.mask i).reg.per _ ht
  simp only [fun i δ => (h.mHigh i δ).cont.per _ ht j y,
    fun i δ => (h.wHigh i δ).cont.per _ ht j y,
    pB j y, pC j y, pu j y, fun i => pf i j y]

private abbrev slab (b) := Set.prod (Segment.I (leg b)) (univ : Set R3)

omit hw in
private lemma wave (i) {a c : ℝ × R3 → ℝ} (ha : ContinuousOn a (slab b))
    (hc : ContinuousOn c (slab b)) (pa : ∀ z ∈ slab b, 0 < a z) (pc : ∀ z ∈ slab b, 0 < c z) :
    Buffer (slab b) (fun z => Wave x i z.1 z.2 (1 * a z) (1 * c z))
      (fun z => Wave x i z.1 z.2 (2 * a z) (2 * c z)) :=
  Buffer.and
    (Buffer.finite fun δ => Buffer.le (h.mHigh i δ).cont.continuousOn.norm
      (continuousOn_const.mul ha) (continuousOn_const.mul ha)
      (fun z hz => mul_lt_mul_of_pos_right (by norm_num) (pa z hz)))
    (Buffer.le (h.wHigh i false).cont.continuousOn.norm
      (continuousOn_const.mul hc) (continuousOn_const.mul hc)
      (fun z hz => mul_lt_mul_of_pos_right (by norm_num) (pc z hz)))

private lemma here :
    Buffer (slab b) (Function.uncurry (Here x w 1 0.94 0.07))
      (Function.uncurry (Here x w 2 0.93 0.08)) := by
  unfold Function.uncurry Here
  refine Buffer.and ?_ (Buffer.and ?_ (Buffer.and (Buffer.finite fun i => ?_) ?_))
  · have c : ContinuousOn (fun z => d.W z.1 ^ 2) (slab b) :=
      (h.chartSpec.clock.smooth.continuous.comp continuous_fst).continuousOn.pow _
    have p : ∀ z ∈ slab b, d.W z.1 ^ 2 ≠ 0 := fun z hz => by pay [(h.sub hz.1).deck]
    refine h.wave .S (continuousOn_const.div c p) (continuousOn_const.div c p) ?_ ?_
    all_goals intro z hz; pay [(h.sub hz.1).deck]
  · exact h.wave .P continuousOn_const continuousOn_const
      (fun _ _ => by pay []) (fun _ _ => by pay [])
  · refine Buffer.conditional
      (h.wave i continuousOn_const continuousOn_const
        (fun _ _ => by pay []) (fun _ _ => by pay []))
      (Buffer.less (h.mask i).reg.continuousOn (by norm_num))
  · refine Buffer.conditional ?_ (Buffer.more (h.mask .A).reg.continuousOn (by norm_num))
    refine Buffer.finite fun δ => Buffer.and ?_ ?_
    · have ct := (transpCLM ℝ).continuous.comp_continuousOn hw.reg.regB.continuousOn
      exact Buffer.less (ct.clm_apply (h.mHigh .A δ).cont.continuousOn).norm (by pay [h.prices])
    · exact Buffer.less (hw.reg.regC.continuousOn.clm_apply
        (h.wHigh .A δ).cont.continuousOn).norm (by pay [h.prices])

omit hw

lemma buffer : Buffer (leg b).I (Strong x) (Weak x) := by
  obtain ⟨w, hw⟩ := mount x.w.ok h.fast.2
  exact (Buffer.torus h.length_pos (h.here hw) (fun _ ht => h.periodic hw ht)).mono
    (fun _ ht => (caps_iff hw ht (by norm_num)).mp)
    (fun _ ht => (caps_iff hw ht (by norm_num)).mpr)

lemma closure (start : Strong x release)
    (gain : ∀ t, Limit x t → Strong x t) : Limit x b := by
  have r := h.buffer.boot (h.buffer.self h.left start)
    (fun t ht hs => gain t ⟨h.atTime ht, hs⟩)
  exact ⟨h, fun t ht => h.buffer.self ht (r t ht)⟩

end Fast.View
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
