module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Basic
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Manifest
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Labels
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Paper III results: stage for the real chamber experiment

* `Index`: scaling convention. We allow a small tweak of the time mesh
  between experiments; theorems are simultaneous within an experiment.
* `Index.Windows`: pulse widths and clash budget.
* `Panel`: the precursor (Paper I preparation) and actuator panel.
* `Rig`: one actual chamber with a precursor. This includes all the data
  through the choice of nominal trajectory. It does *not* include the
  incident histories to challenge it with, nor any actuation.
* `Rig.Inputs` etc: norms for a unit first variation.

Parent time throughout.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LocalControl
open Analysis.AsymptoticField Filter Set _root_.MeasureTheory Experiment ChamberPackets
open scoped FastVector ContDiff

/-! ## Scaling -/

structure Index extends HarmonicTransfer.PhysicalTransfer.Regime where
  bonus : ℝ

/-- For use along a scale sequence. -/
def index [Scale] (i : ℕ) : Index :=
  ⟨HarmonicTransfer.PhysicalTransfer.tempos i, Scale.bonus i⟩

namespace Index
open HarmonicTransfer PhysicalTransfer IV.Age

section
variable [p : Params] (u : Index)

/-- Solver rates (same as `ChamberPackets.bills` evaluated at a member of a sequence). -/
@[implicit_reducible] def bank : CostBounds :=
  .priced (fun s => u.T ^ s)

/-- Pole. Same formula as for `Regime.center`. -/
def pole (t : ℝ) : R3 :=
  (1 - t) • ((u.T ^ (Ex.N + Ex.Rc + Ex.Bd)) • unitVec 2)

def aperture := (u.e 1170)⁻¹ / 2

/-- Beginning of the challenge. -/
def start := 0.30 - 8 * (u.e 208)⁻¹

abbrev E := Clock.last u.n

abbrev span := Icc u.start u.E

def mesh := u.T ^ (-p.B 610) * (1 + min 1 (max 0 u.bonus))

def phase := (⌊u.n / 2⌋₊ : ℝ) / u.n

def centerTag (i : ℕ) := u.E - u.mesh * (i + u.phase)

def tags := {t ∈ u.span | ∃ i, |t - u.centerTag i| ≤ u.P 690 ^ (-0.9905 : ℝ)}

/-- Tag cost rate. The small tweak leaves slack in duration and height. -/
def F := u.P 690 ^ (1.0001 : ℝ)

/-- Old budget (pre-tolerance). -/
def old := u.P 556

/-- Response tolerance. -/
def tol := (u.P 580)⁻¹

/-- Lag unit for low-pass operation. -/
def gap := u.T ^ (-p.B 604)

def weight (t s : ℝ) :=
  deriv Real.smoothTransition ((t - s) / u.gap - 1) / u.gap

end

/-! ### Basic geometry of a real index

Sign conditions inherited from `HarmonicTransfer.PhysicalTransfer.Regime`: `u.T_pos`, `u.n_pos`,
`u.Rc_pos`, `u.P_pos`, `u.e_pos`, `u.one_lt_n`, etc.
-/

variable (u : Index)

lemma two_n : 2 ≤ u.n := u.clock_good.two_le
lemma one_lt_E : 1 < u.E := u.clock_good.one_lt_last
lemma E_lt_two : u.E < 2 := u.clock_good.last_lt_two

variable [p : Params]

lemma start_lt : u.start < 1 := by
  unfold start
  linarith [inv_pos.mpr (u.e_pos 208)]

lemma aperture_pos : 0 < u.aperture :=
  div_pos (inv_pos.mpr (u.e_pos _)) two_pos

lemma F_pos : 0 < u.F := Real.rpow_pos_of_pos (u.P_pos _) _

lemma tol_pos : 0 < u.tol := inv_pos.mpr (u.P_pos _)

lemma gap_pos : 0 < u.gap := Real.rpow_pos_of_pos u.T_pos _

lemma pole_eq_center : u.pole = u.center := by
  funext t
  rw [pole, Regime.center, Regime.boost]
  congr 2
  rw [Regime.vStar, Regime.rStar, Regime.hStar, div_inv_eq_mul]
  rw [Real.rpow_add u.T_pos, Real.rpow_add u.T_pos, Ex.U, Real.rpow_sub u.T_pos, Real.rpow_one]
  change u.n * u.Rc * _ = _
  have := u.T_pos
  have := u.n_pos
  field_simp

end Index

/-!
## Scheduling of the tags in persistence

One pulse width budget and one clash budget, even allowing enlargement.
Compare Paper III N1.4, item 3 of the pressure feedback theorem; our slots
use the integer scale ratio. Relevant to distinguishing peaks in successive
slots, not needed to perform the experiment in just one slot.

See also `PressureFeedback.PressureLaw.PressureIntervalAndTags` for grid phase and `StableCascade.Ball.Height`:
while the slot construction there uses Col versions of timing estimates for
its height masks, here we give the assertions with real boundaries (including
all iterates through the end).
-/

namespace Index

open IV.Age
variable [Params] (u : Index)

/-- Tagged times enlarged by 1/F in the slot's own units. -/
def padded :=
  {s | ∃ t ∈ u.tags, |s - t| ≤ u.F⁻¹}

/-- All copies in other slots' schedules, viewed in this slot's time
coordinate. No clipping. `dnN` views descendants here;
`upN` views ancestors here.
-/
def others :=
  (⋃ a : ℕ, Clock.dnN u.n (a + 1) '' u.padded) ∪
  ⋃ a : ℕ, Clock.upN u.n (a + 1) '' u.padded

/-- Enlarged totals and clash budget; in particular, no tag in this slot
can overlap one in any other slot. -/
structure Windows : Prop where
  apart : Disjoint u.padded u.others
  duration : Brief u.padded (u.F ^ (-0.99 : ℝ))
  collective : volume (Icc 0 u.E ∩ u.others) ≤ ENNReal.ofReal (u.F ^ (-0.9 : ℝ))

lemma tags_subset_padded : u.tags ⊆ u.padded :=
  fun t ht => ⟨t, ht, by simpa using inv_nonneg.mpr u.F_pos.le⟩

lemma measurableSet_tags : MeasurableSet u.tags := by
  change MeasurableSet (u.span ∩ {t | ∃ i, |t - u.centerTag i| ≤ _})
  rw [ofPred_exists]
  exact measurableSet_Icc.inter <| .iUnion fun _ =>
    (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet

end Index

lemma Brief.volume {X : Set ℝ} {A : ℝ} (h : Brief X A) :
    volume X ≤ ENNReal.ofReal A := by
  obtain ⟨q, a, b, hab, hx, he⟩ := h
  refine (measure_mono hx).trans ((measure_iUnion_le _).trans ?_)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal he)
  simp_rw [Real.volume_Icc]
  rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hab i))]

lemma Index.Windows.volume_tags [Params] {u : Index} (h : u.Windows) :
    volume u.tags ≤ ENNReal.ofReal (u.F ^ (-0.99 : ℝ)) :=
  (h.duration.mono u.tags_subset_padded le_rfl).volume

/-! ## Data -/

section
open LayerGeneration VortexLayer

structure Panel where
  b : LayerGeneration.TierBudgets
  P : Plan
  Λ : Carriers
  q : StableCascade.ResponseSwitch.Dim
  target : (q.Z → ℝ) →ₗ[ℝ] Target
  base : q.Z → ℝ

abbrev Panel.Knob (e : Panel) := e.q.Z → ℝ

def Panel.profile (e : Panel) (z : e.Knob) :=
  VortexLayer.profile e.Λ (e.target z)

end

variable [p : Params]

abbrev degree := p.K 1070

abbrev Port := VJet degree
abbrev Ports₂ := Input degree

abbrev Duct := ℝ → Ports₂ →ₗ[ℝ] VF

/-- In the main theorem, the first four fields are the immutable furniture
for persistence. The rest sets the challenge geometry, incident extension,
and data for the experiments. `omega` is entry vorticity, at the *end* of
preparation, not at its beginning. `H` is the incident used in the
experiments (vs `s.H` in the nominal). -/
structure Rig (u : Index) where
  s : VX.Schedule
  c : Camera u.bank
  f : Staff
  panel : Panel
  anchor : ℝ → R3
  duct : Duct
  H : VX.Field
  omega : VF

structure Target (u : Index) (β : ℝ → Port) : Prop where
  size : ∀ t ∈ u.span, ‖β t‖ ≤ u.P 547
  lip : ∀ s ∈ u.span, ∀ t ∈ u.span, dist (β s) (β t) ≤ u.P 547 * dist s t

structure GaugeCost (u : Index) (g : ℝ → R3) : Prop where
  small : ∀ t ∈ u.span, ‖g t‖ ≤ min (u.e 1170) (u.Rc / 4)
  anchor_lip : ∀ s ∈ u.span, ∀ t ∈ u.span, dist (g s) (g t) ≤ u.P 546 * dist s t

namespace Rig
variable {u : Index} (R : Rig u)

def B : Bench degree where
  n := u.n
  t₀ := R.s.a
  L := R.s.L
  ν := u.bank.ν
  R := u.Rc
  o := u.pole
  p := R.anchor
  r := u.aperture
  H := R.H
  extend := R.duct
  omega := R.omega
  Z := u.tags

/-- Through all unit peaks. Pair of ports (regular `h`, singular `j`), both
in parent velocity units. A history is defined everywhere (extension by
zero on the right after `E` is fine). -/
structure Inputs (g : ℝ → Ports₂) : Prop where
  measurable : AEStronglyMeasurable g volume
  start : ∀ t < u.start, g t = 0
  singular : ∀ t < 1, (g t).2 = 0
  gauge : ∀ t ∈ u.span, R.B.regular (g t).1 (R.anchor t) = 0
  bound : ∀ t, ‖g t‖ ≤ u.F ^ (0.65 : ℝ)
  tag : ∀ t ∈ u.tags, ‖g t‖ ≤ 1
  quiet : volume {t | 1 < ‖g t‖} ≤ ENNReal.ofReal (2 * u.F ^ (-0.9 : ℝ))

def wind (g : ℝ → Ports₂) : VX.Field :=
  fun t => R.duct t (g t)

def direct (g : ℝ → Ports₂) (t : ℝ) : Port :=
  R.B.transfer t (g t).1

def lp (g : ℝ → Ports₂) (t : ℝ) : Port :=
  ∫ s in u.start..u.E, u.weight t s • R.direct g s

structure QuietLP (g : ℝ → Ports₂) : Prop where
  continuous : ContinuousOn (R.lp g) R.B.obs
  sup : ∀ t ∈ R.B.obs, ‖R.lp g t‖ ≤ u.n ^ (-0.9 : ℝ)
  primitive : ∀ a ∈ R.B.obs, ∀ b ∈ R.B.obs,
    ‖∫ t in a..b, R.lp g t - R.direct g t‖ ≤ u.tol

def inward (v : VX.Field) (center : Bool) (t : ℝ) :=
  R.B.innerRead center t (v t)

def outward (v : VX.Field) (t : ℝ) :=
  R.B.outerRead (v t)

/-- The pressure reading estimate for the **model** self-induced velocity
`v`. In addition, for actual responses we give independent sharp
comparisons to *these readings themselves*. -/
structure Score (β : ℝ → Port) (g : ℝ → Ports₂) (v : VX.Field) : Prop where
  toward : ∀ t ∈ R.B.obs \ u.tags, ∀ center,
    ‖R.inward v center t - β t + R.lp g t‖ ≤ u.tol
  through : ∀ t ∈ R.B.obs, ∀ center, ‖R.inward v center t‖ ≤ u.F ^ (0.6 : ℝ)
  away : ∀ t ∈ u.span \ u.tags, ‖R.outward v t‖ ≤ u.old
  return_fee : β = 0 → (∀ t, (g t).1 = 0) →
    ∀ t ∈ u.span \ u.tags,
      ‖R.outward v t‖ ≤ u.old * (∫ s in u.start..t, ‖(g s).2‖) + u.tol
  peak : ∀ t ∈ u.span, ‖R.outward v t‖ ≤ u.F ^ (0.6 : ℝ)

structure Close (v v' : VX.Field) : Prop where
  toward : ∀ t ∈ R.B.obs, ∀ center,
    dist (R.inward v center t) (R.inward v' center t) ≤ (u.bank.small 990)⁻¹
  away : ∀ t ∈ u.span, dist (R.outward v t) (R.outward v' t) ≤ (u.bank.small 990)⁻¹

/-! ## Geometry claims -/

abbrev region := VX.workspace R.c R.f

abbrev buffer := VX.perimeter R.c R.f 2

/-- Nominal moving region stays within layer with these buffers. -/
structure Room : Prop extends GaugeCost u R.anchor where
  span : R.s.a ≤ u.start ∧ u.start < 1 ∧ R.s.b = u.E ∧ 1 < u.E
  anchor : ContDiff ℝ ∞ R.anchor
  interior : ∀ t ∈ R.s.I, ∀ x ∈ R.buffer t, ‖x‖ < R.B.R * R.B.r
  exterior : ∀ t ∈ R.B.obs, ∀ x ∈ R.buffer t, 16 * R.B.aperture < dist x (u.pole t)

/-- Extension agreement including the times before singular incidence. -/
def Wide : Prop :=
  ∀ t ∈ R.s.I, ∀ h x, ‖x‖ ≤ u.Rc / 2 → R.duct t (h, 0) x = R.B.regular h x

end Rig

variable {u : Index} {R : Rig u}

lemma Rig.obs_span : R.B.obs ⊆ u.span := Set.Icc_subset_Icc_left u.start_lt.le

lemma Rig.Room.hours (g : R.Room) : u.span ⊆ R.s.I :=
  Set.Icc_subset_Icc g.span.1 g.span.2.2.1.ge

end PressureFeedback.LocalControl

end

end OAI.MathematicalPhysics.NavierStokes
