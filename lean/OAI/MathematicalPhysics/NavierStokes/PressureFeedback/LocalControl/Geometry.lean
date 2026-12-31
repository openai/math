module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Theater
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.PressureEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.SealMasksAndLocalEstimates
public import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.GeoProof

/-!
# The geometry shared throughout the pressure experiment

* `Anchor.Valid`: the real gauge path, aligned with the pressure design.
* `Rig.Layout`: additional real estimates.
* `Geometry`: these estimates across the sequence of chambers, alignment of
  the stage with the pressure, scene and camera clocks, and
  interior clearances for tests on active Col labels.

-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LocalControl

open Analysis.AsymptoticField Set
open scoped FastCol FastVector

section
open ChamberPackets IV LayerGeneration
open ChamberPackets.VX (Theater)
open VX.Theater (scene)
open LocalProgram (Clock cavity)

variable [Params]

lemma GaugeCost.anchor_size {u : Index} {g} (h : GaugeCost u g) :
    ∀ t ∈ u.span, ‖g t‖ ≤ u.Rc / 4 :=
  fun t ht => (le_min_iff.mp (h.small t ht)).2

open scoped ContDiff in
open LocalProgram.Clock in
class Anchor.Valid [Scale] [Clock] [Anchor] : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (Anchor.path i)
  rep {T t} : Represents T t → t ∈ PressureLaw.span →
    VRep (fun i => Anchor.path i (T i)) (parcel t)
  reg : RegularOn parcel PressureLaw.span
  jet : ∃ r : ℝ, 0 < r ∧ ∀ t ∈ PressureLaw.span, JetBound (Metric.closedBall 0 r) parcel t 1
  bound : Ev i, GaugeCost (index i) (Anchor.path i)

namespace Rig
variable {u : Index} (R : Rig u)

lemma region_sub {t} : R.region t ⊆ R.buffer t := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, hx, ?_⟩
  rw [sub_self, norm_zero]
  exact (div_pos two_pos (u.P_pos _)).le

lemma ratio_pos : 0 < R.B.r := u.aperture_pos

lemma aperture_pos : 0 < R.B.aperture :=
  div_pos (mul_pos R.ratio_pos u.Rc_pos) u.n_pos

structure Layout : Prop extends R.Room where
  size : R.B.Size u.old
  length : R.s.L = u.e 218
  period : R.s.I = R.f.period
  early : 0.13 ≤ R.s.a
  pole_size : ∀ t ∈ Icc (1 - (u.P 601)⁻¹) u.E, ‖u.pole t‖ ≤ u.Rc / 4
  pole_lip : ∀ s t, dist (u.pole s) (u.pole t) ≤ u.P 546 * dist s t
  scaled_lip : ∀ s t,
    dist (u.Rc⁻¹ • u.pole s) (u.Rc⁻¹ • u.pole t) ≤ u.P 546 * dist s t
  narrow : ∀ t ∈ R.s.I, t ≤ 0.30 + 0.2 * (u.e 210)⁻¹ →
    ∀ y ∈ R.region t, ‖y‖ ≤ u.e 1200 * u.T ^ (Ex.Rc / 2) / 2

end Rig

wvariable Scenery Cage.Cloud Cache Premiere Width FourierSynthesis.Machine
wvariable ReturnCalibration.Coupon ReturnCalibration.Coins AmbientField.TrajectoryColumnBounds Anchor Vent Opening
wvariable Theater Relay.Helm

class Geometry : Prop where
  layout : Ev i, (rig i).Layout
  -- Col clearances
  active {t} : t ∈ scene.showtime.span → ∀ x ∈ scene.active, ∀ θ,
    let y := scene.actual.Y (t, x, θ)
    ‖y‖ ≤ 1 ∧ AmbientField.TrajectoryColumnBounds.clearance t y
  -- clock
  air : scene.showtime.span ⊆ Guard.dSpan
  within {T t} : Cargo.Within Scenery.f T t → t ∈ scene.showtime.span

end

/-! ## Representatives of the clock and port geometry -/

section

open PressureFeedback Slot

variable [Scale]

lemma represents_n : Represents (fun i => (index i).n) Nscl := PhysicalTransfer.represents_n

lemma represents_E : Represents (fun i => (index i).E) PressureLaw.finish :=
    PhysicalTransfer.represents_last

variable [p : Params]

lemma represents_Rc : Represents (fun i => (index i).Rc) Rc := PhysicalTransfer.represents_Rc

lemma represents_rStar : Represents (fun i => (index i).rStar) rStar :=
    PhysicalTransfer.represents_rStar

lemma represents_P (q) : Represents (fun i => (index i).P q)
    (cpowN (p.B q)) := PhysicalTransfer.represents_P q

lemma represents_e (q) : Represents (fun i => (index i).e q)
    (cpowN (p.S q)) := PhysicalTransfer.represents_e q

lemma represents_gap : Represents (fun i => (index i).gap) (PressureLaw.gap 604) := represents_cpowN _

lemma represents_start : Represents (fun i => (index i).start) PressureLaw.start := by
  rw [PressureLaw.start, PressureLaw.hand, PressureLaw.margin, cpowN_neg, neg_mul, ← sub_eq_add_neg]
  exact (Represents.ofScientific ..).sub
    ((Represents.natCast 8).mul ((represents_e _).inv (cpowN_pos _).ne'))

lemma represents_pole {T t} (ht : Represents T t) :
    VRep (fun i => (index i).pole (T i)) (center t) := by
  simp only [Index.pole_eq_center]
  exact PhysicalTransfer.sm_center.repOn trivial ht

lemma represents_radius :
    Represents (fun i => 2 * (index i).aperture * (index i).Rc) Repinning.radius := by
  unfold Repinning.radius Index.aperture
  simp_rw [mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), div_eq_inv_mul]
  exact ((represents_e _).inv (cpowN_pos _).ne').mul represents_Rc

variable {T : RepresentativeSequence ℝ} {t : 𝓡}

lemma capture_span (h : Ev i, T i ∈ (index i).span) :
    ∃ t ∈ PressureLaw.span, Represents T t :=
  represents_start.capture_Icc represents_E h

lemma mem_span (ht : Represents T t) (h : Ev i, T i ∈ (index i).span) : t ∈ PressureLaw.span := by
  obtain ⟨_, hm, r⟩ := capture_span h
  exact r.eq ht ▸ hm

omit [Params] in
lemma capture_obs (h : Ev i, T i ∈ Set.Icc 1 (index i).E) :
    ∃ t ∈ LocalProgram.cavity, Represents T t :=
  Represents.one.capture_Icc represents_E h

end

/-!
## Pointwise budgets on a pressure rig

Use `open scoped ExactCash` to extend `bank` by the power notation of
`index` and the geometry data. As usual: supply explicit inequalities
for quantities not in formulas (e.g. the length, clock endpoints).

-/

open PressureFeedback

namespace ExactCash

section Index
variable [Scale] (i : ℕ)

@[scoped trop_rule] lemma n : (index i).n = scalePower Ex.N i := rfl

variable [p : Params]

@[scoped trop_rule] lemma Rc : (index i).Rc = scalePower Ex.Rc i := rfl
@[scoped trop_rule] lemma P (q) : (index i).P q = scalePower (p.B q) i := rfl
@[scoped trop_rule] lemma e (q) : (index i).e q = scalePower (p.S q) i := rfl
@[scoped trop_rule] lemma gap : (index i).gap = scalePower (-p.B 604) i := rfl

end Index

attribute [scoped trop_rule] Index.old.eq_1 Index.tol.eq_1 Index.aperture.eq_1 Index.F.eq_1
attribute [scoped trop_rule] PhysicalTransfer.Regime.rStar.eq_1

section Bench
variable [Params] {u : Index} (R : Rig u)

@[scoped trop_rule] lemma size : R.B.n = u.n := rfl
@[scoped trop_rule] lemma radius : R.B.R = u.Rc := rfl
@[scoped trop_rule] lemma ratio : R.B.r = u.aperture := rfl
@[scoped trop_rule] lemma aperture : R.B.aperture = u.aperture * u.Rc / u.n := rfl

end Bench

section
variable [Scale] [p : Params] (i : ℕ)
@[scoped trop_rule] lemma index_a (q) :
    (index i).bank.a q = scalePower (p.B q) i := rfl
@[scoped trop_rule] lemma index_V :
    (index i).bank.V = scalePower (p.B 1000) i := rfl
@[scoped trop_rule] lemma index_big (q) :
    (index i).bank.big q = scalePower (p.B 1000 * p.B q) i := rfl
@[scoped trop_rule] lemma index_small (q) :
    (index i).bank.small q = scalePower (p.B 1000 * p.S q) i := rfl
@[scoped trop_rule] lemma index_low (q) :
    (index i).bank.low q = scalePower (p.S q) i := rfl
end

@[scoped trop_rule] lemma bills [Scale] [Params] (i : ℕ) (q : ChamberPackets.Note) :
    (ChamberPackets.bills i).cost q = (index i).bank.cost q := rfl

@[scoped trop_rule] lemma x [Scale] [p : Params] (i : ℕ) (q) :
    (index i).bank.x q = Real.exp (scalePower (p.B 700 * q) i) := by
  change Real.exp (((Scale.n i) ^ p.B 700) ^ (q : ℝ)) = _
  rw [← Real.rpow_mul (Scale.pos i).le]
  rfl

end ExactCash
end PressureFeedback.LocalControl

end

end OAI.MathematicalPhysics.NavierStokes
