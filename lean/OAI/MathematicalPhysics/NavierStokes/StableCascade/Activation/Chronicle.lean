module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstructionPayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Downbeat
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.AndVelocityEstimates
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.Time
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.FamilyDefs
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Castle
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonClock

/-!
# Basic activation chronicle

This is a receipt on a whole **sequence** of problems at once.
Given representatives of an authorized run, also dotted, we
may read on actual solutions of the chamber PDE (and linearized
equation). These solutions and their proxy tapes satisfy some prices;
some hold through a memory era, others even through the remaining lifetime,
including a charge for the extremely tiny tails. And one can
charge a late restart, in the form: if the variation returns
to zero, and has no further input, it stays gone — up to rapid
errors.

The proxy tapes represent the output of the model activation block,
including its variation.
This applies even with a tiny but literal activation error in the
initial data. That is a useful way of erasing the restart interface
in applications where it's important to have **one** continuous
physical trajectory: choose the error from an actual discrepancy
at the end of writing. Here and in "physical" prices below, this
refers to the real chamber field.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Activation
open Analysis.AsymptoticField RegularStages PhysicalCascade Main Chamber Set Cage
open scoped FastCol FastVector ContDiff

variable [Scale] [p : Params]

/-- Time through which to request low leaf fees.
The memory switch plus margins. -/
abbrev limit [Tests.Cuts] := Tests.tb + 2 * Tests.margin

section
open Tests
variable [Cuts] [Cuts.OK]

lemma limit_lt_right : limit < right := by
  unfold limit right
  linarith only [Cuts.OK.b, margin_pos]

lemma limit_seq_lt : Ev i, limit.seq i < 0.30 - (cash 208 i)⁻¹ := by
  have h := limit_lt_right
  rw [← limit.mk_seq, right, ← Hyper.std_ofScientific, margin, scalePower_neg] at h
  transfer i [h]
  exact h

lemma limit_seq_le : Ev i, limit.seq i ≤ 0.30 := by
  filter_upwards [limit_seq_lt] with i h
  exact h.le.trans (sub_le_self _ (inv_nonneg.mpr (scalePower_pos ..).le))

lemma limit_seq_half : Ev i, limit.seq i ≤ 0.30 - 0.5 * (cash 208 i)⁻¹ := by
  filter_upwards [limit_seq_lt] with i h
  have p : 0 < (cash 208 i)⁻¹ := inv_pos.mpr (scalePower_pos ..)
  linarith only [h, p]

end

namespace R

/-!
## Real-index data

Through life after activation (closed); proxy tape on
window (half-open). Two subintervals for early charges:
leaf is a cheap epoch in the comparison, page is the
preparation interval to hand-off. See also Charter (more
literal deployment tests) and Exposure (sharper conclusions).
-/

abbrev life (i : ℕ) := Icc (0.18 : ℝ) (lastTime i)
abbrev window (i : ℕ) := Ico (0.18 : ℝ) (lastTime i)
abbrev leaf [Tests.Cuts] (i : ℕ) := Icc (0.18 : ℝ) (limit.seq i)
abbrev page [Downbeat] (i : ℕ) := Icc (0.18 : ℝ) (Downbeat.stop i)
abbrev rest [Downbeat] (i : ℕ) := Icc (Downbeat.stop i) (lastTime i)

omit p in
lemma life_lt (i : ℕ) : 0.18 < lastTime i :=
  lt_trans (by norm_num : (0.18 : ℝ) < 1) (Age.R.good i).one_lt_last

abbrev r (i : ℕ) := (big 350 i)⁻¹
abbrev region (i : ℕ) := {x : R3 | ∀ j, |x j| ≤ AmbientField.P i / 2}
/-- Output proxy: velocity proxy (box at scale `r`), as a
history of smooth fields, to serve the feedback computation. -/
abbrev Fax (i) := SmTime 1000200 (AmbientField.P i)
abbrev Movie := ℝ → R3 → R3

abbrev Inp [Screens] (i : ℕ) := Mesh i × AmbientField.Raw.WEnv i

def rate {i} (z : AmbientField.Raw.WEnv i) (t) :=
  if 1 ≤ t ∧ t < lastTime i then z.2.2 t else 0

def speed {i} (z : AmbientField.Raw.WEnv i) (t) := 1 + rate z t

variable [Downbeat]

def read {i} (z : AmbientField.Raw.WEnv i) (t : ℝ) : R3 → R3 :=
  if t < Downbeat.stop i then z.1.1 t else z.1.2 t

/-- Two velocity phases, then the endpoint filled in from the nominal sky.
The speed factor uses only the cavity rate and modifies the actual
viscosity. -/
def load [Cloud] {i} (z : AmbientField.Raw.WEnv i) : Load :=
  .mk (fun t => vpow (-2) i * (speed z t * z.2.1)) (speed z)
    (fun t => if t < lastTime i then read z t else Cloud.sky i t)

/-- Formal derivative, with endpoint wind variation set to zero. -/
def dload {i} (z d : AmbientField.Raw.WEnv i) : Load :=
  .mk (fun t => vpow (-2) i * (speed z t * d.2.1 + rate d t * z.2.1)) (rate d)
    (fun t => if t < lastTime i then read d t else 0)

variable [Almanac]

/-- Error field in vorticity at activation. Requires both a chute
precision price and an actual tail price. -/
structure Slip (i : ℕ) (e : R3 → R3) : Prop where
  weak : ∃ g, SpatiallyPeriodic ∞ (AmbientField.P i) g ∧
    JetBoundOn memoryOrder 1 1 g univ (Real.exp (-(cash 291.4 i))) ∧ curl g = e
  strong (x) : x ∈ region i → D i 0.18 x ≤ 0.41 → ‖e x‖ ≤ chilly 0.015 i

omit [Downbeat] in
lemma Slip.zero (i) : Slip i 0 := by
  constructor
  · refine ⟨fun _ => 0, ⟨contDiff_const, .zero⟩, ?_, funext (curl_op.const 0)⟩
    exact fun _ _ => JetBoundAt.zero.weaken (Real.exp_pos _).le
  · intro x _ _
    rw [Pi.zero_apply, norm_zero]
    exact (Real.exp_pos _).le

/-- Cheap on the early leaf. -/
structure LeafFee [Tests.Cuts] (i) (w : Movie) (l : Load) : Prop where
  ambient (t) : t ∈ leaf i → bcNorm 1 (l.H t) ≤ cash 209 i
  swirl (t) : t ∈ leaf i → ∀ x, ‖w t x‖ ≤ cash 209 i
  velocity (t) : t ∈ leaf i → bcNorm 1 (Chamber.vel (AmbientField.P i) l w t) ≤ cash 209 i

/-- Fees for a physical field — with room on exterior color. -/
structure Marks (i) (w : Movie) (f : Fax i) : Prop where
  div (t) : t ∈ life i → coordDivergence (w t) = 0
  paid (t) (ht : t ∈ life i) (x) : x ∈ region i → D i t x ≤ 0.32 →
    ‖w t x‖ ≤ chilly 0.011 i
  box (t) : t ∈ window i → ⇑(f t) = CavityDisplay.box (AmbientField.P i) (r i) (w t)
  off (t) : t ∉ window i → f t = 0

variable [Tests.Cuts]

/-- Global estimates and low-tax phases. -/
structure Fee (i) (w : Movie) (l : Load) : Prop where
  leaf : LeafFee i w l
  page (t) : t ∈ page i → ∀ x, ‖w t x‖ ≤ (big 599 i)⁻¹
  speed (t) : t ∈ life i → l.σ t ∈ Icc (1/2) 2
  visc (t) : t ∈ life i → l.ν t ∈ Icc (vpow (-3) i) 1
  ambient_div (t) : t ∈ life i → coordDivergence (l.H t) = 0
  ambient (t) : t ∈ life i → bcNorm 20 (l.H t) ≤ big 511 i
  cost (t) : t ∈ life i → bcNorm 20 (w t) ≤ high 929 i
  sup (t) : t ∈ life i → ∀ x, ‖w t x‖ ≤ big 701 i
  wind (t) (ht : t ∈ life i) (x) :
    ‖x‖ ≤ cash 219 i → ‖biotSavart (AmbientField.P i) (w t) x‖ ≤ big 301 i

variable [Cloud] [Screens]

/-- Read on one index, for a value and its variation. -/
structure Plays {i : ℕ} (x d : Inp i) (e j : R3 → R3)
    (w u : Movie) (f g : Fax i) : Prop where
  sol : Linearized (AmbientField.P i) (load x.2) w (dload x.2 d.2) u (life i)
  start : w 0.18 = curl x.1 + e
  begin : u 0.18 = curl d.1 + j
  marks : Marks i w f
  dmarks : Marks i u g
  fee : Fee i w (load x.2)

end R

open R
variable [Downbeat] [Almanac] [Tests.Cuts] [Cloud] [Screens]

/-- Read over a whole sequence of physical representatives.
`returning`: after the source has stopped, a variation
returning to zero is gone. Rapid through all spatial values. -/
structure Ledger (x d : ∀ i, Inp i) (e j : RepresentativeSequence (R3 → R3))
    (y : Dot CapsuleExposure.Fax.X) (w u : RepresentativeSequence Movie)
      (f g : ∀ i, R.Fax i) : Prop where
  val : Represents f y.val
  vel : Represents g y.vel
  plays : Ev i, Plays (x i) (d i) (e i) (j i) (w i) (u i) (f i) (g i)
  ceiling : ∃ A : RepresentativeSequence ℝ, PolyGrowth A ∧ Ev i, ∀ t ∈ life i, bcNorm 20 (u i t) ≤ A i
  returning (s : RepresentativeSequence ℝ) (hs : Ev i, s i ∈ rest i)
      (hoff : Ev i, ∀ t ∈ Icc (s i) (lastTime i),
        let l := dload (x i).2 (d i).2
        l.H t = 0 ∧ l.ν t = 0 ∧ l.σ t = 0)
      (hz : ∀ a : RepresentativeSequence R3, Rapid fun i => u i (s i) (a i))
      (t : RepresentativeSequence ℝ) (ht : Ev i, t i ∈ Icc (s i) (lastTime i))
      (a : RepresentativeSequence R3) : Rapid fun i => u i (t i) (a i)

lemma Ledger.cost {x d e j y w u f g} (h : Ledger x d e j y w u f g)
    {t : RepresentativeSequence ℝ} (ht : Ev i, t i ∈ life i) :
    PolyGrowth fun i => bcNorm 20 (u i (t i)) := by
  obtain ⟨A, hA, b⟩ := h.ceiling
  refine hA.mono ?_
  filter_upwards [ht, b] with i hi bi
  rw [Real.norm_of_nonneg (jetSupNorm_nonneg ..)]
  exact (bi _ hi).trans (le_abs_self _)

class Chronicle [Engine] : Prop where
  record {z y} {x d : ∀ i, Inp i} {e j} :
    Engine.run.At z y → Represents x z.val → Represents d z.vel →
    (Ev i, Slip i (e i)) → (Ev i, Slip i (j i)) →
    ∃ w u f g, Ledger x d e j y w u f g

end StableCascade.Activation

end

end OAI.MathematicalPhysics.NavierStokes
