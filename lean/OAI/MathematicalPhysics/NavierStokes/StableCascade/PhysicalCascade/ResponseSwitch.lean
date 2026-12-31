module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Root
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calendar
public import OAI.Analysis.VectorCalculus.DifferentialOperators
public import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# Controls

At marker times the raw slot solver can make edits on disjoint balls;
during positive time steps it can sustain a control field. Fixed control
alphabet with hardware-enforced protections: ask for what you like;
the hardware will honor your request when admissible.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField Set
variable [Scale] [p : Params]

open Calendar
open scoped FastVector ContDiff

/-!
## Marker geometry

Addresses of instantaneous control ports. Clearance after the start of the
main chamber comes from `Stamped.rounds`. Earlier one needs more: in the
minus chamber all port supports avoid a subreserve needed to pay the
issue offer at high accuracy.
-/

/-- An assignment address. We read `r`; control support within `R`. -/
structure Mark where
  c : R3
  r : ℝ
  R : ℝ

namespace Mark

def core (b : Mark) := Metric.closedBall b.c b.r
def cover (b : Mark) := Metric.closedBall b.c b.R
def band (b : Mark) := Metric.closedBall b.c (1.01 * b.R)

structure Width (b : Mark) (i : ℕ) : Prop where
  inner : (vpow 3 i)⁻¹ ≤ b.r
  gap : 1.01 * b.r ≤ b.R
  outer : b.R ≤ vpow 3 i

end Mark

/-- Main chamber marker. -/
def assist (i : ℕ) : Mark :=
  ⟨0, 1.37 * dRad i, 1.41 * dRad i⟩

/-- Minus chamber marker set. -/
class Markers where
  donors : ℕ → Finset Mark

export Markers (donors)

/-- Eclipse (open cores). -/
def eclipse [Markers] (i : ℕ) : Set R3 :=
  {x | ∃ b ∈ donors i, dist x b.c < b.r}

abbrev gift (i : ℕ) := (MemoryGeometry.Root.system i).gift
abbrev reserve (i : ℕ) := (MemoryGeometry.Root.system i).spanW 0.81
abbrev recipient (i : ℕ) := (MemoryGeometry.Root.system i).recipient
abbrev subreserve (i : ℕ) := (MemoryGeometry.Root.system i).subreserve

def clean (i : ℕ) (r : ℝ) := Metric.closedBall (recipient i) (r * gift i)
def protectedBall (i : ℕ) (r : ℝ) := Metric.closedBall (subreserve i) (r * gift i)
def launchBall (i : ℕ) := Metric.closedBall (recipient i) (reserve i)

class Laid [Markers] (i : ℕ) : Prop where
  width {b} : b ∈ donors i → b.Width i
  separate {a b} : a ∈ donors i → b ∈ donors i → a ≠ b → Disjoint a.cover b.cover
  placed {b} : b ∈ donors i → b.band ⊆ clean i 0.19
  safe {b} : b ∈ donors i → Disjoint b.cover (protectedBall i 0.009)

class Outfitted [Markers] : Prop where
  good : Ev i, Laid i

/-- Convenient levels for the minus seal and Q at receipt. -/
class Reserves [Almanac] (i : ℕ) : Prop where
  includes : protectedBall i 0.010 ⊆ clean i 0.48
  minus {x} (t) : x ∈ clean i 0.48 → 0.99 ≤ S i t x
  room {x} : x ∈ launchBall i → ‖x‖ ≤ acr 1062 i ∧ 0.99 ≤ Q i 0 x
  assist_width : (assist i).Width i
  reaches {x} : 0.64 ≤ D i 0.18 x → x ∈ (assist i).core
  main {x} : x ∈ (assist i).band → 0.5 ≤ D i 0.18 x

class Moored [Almanac] : Prop where
  good : Ev i, Reserves i

/-!
## Ballots

Raw control alphabet and filter. The asks for the immersed player do not
change this alphabet; the filter makes every input safe, while
measurements with adequate clearance clear the filter.

* On steps of positive duration at active ages, consume `vent`, the
  filtered live velocity increment. It does not change over the step,
  even if its interpretation by the chamber involves moving frames and
  rate modulation.
* At donation and assignment consume `edit`, a vorticity (not velocity)
  increment. Thus no solve/seam needs to synchronize hitches at marker
  steps.
* No intersection of privileges needed at marker steps. Even if a measurement is
  admissible on some marker ports only, we may activate it there while
  zeroing it elsewhere.
-/

abbrev Flow := R3 → R3
abbrev Ctrl := Flow × (Mark → Flow)

/-- Eligibility at a single marker. -/
structure AdmitsEdit (i : ℕ) (b : Mark) (f : Flow) : Prop where
  smooth : ContDiff ℝ ∞ f
  sol : coordDivergence f = 0
  support : Function.support f ⊆ b.cover
  size : JetBoundOn m 1 1 f univ (Real.exp (-(xFund i ^ (0.99 : ℝ))))

open Classical in
def edit (i : ℕ) (c : Ctrl) (b : Mark) : Flow :=
  if AdmitsEdit i b (c.2 b) then c.2 b else 0

variable (i : ℕ)

lemma admits_edit_zero (b : Mark) : AdmitsEdit i b 0 where
  smooth := contDiff_const
  sol := coordDivergence_op.zero
  support := by simp
  size _ _ := JetBoundAt.zero.weaken (Real.exp_pos _).le

lemma admits_edit (c : Ctrl) (b : Mark) : AdmitsEdit i b (edit i c b) := by
  unfold edit
  split_ifs with h
  · exact h
  · exact admits_edit_zero i b

@[simp] lemma edit_zero (b : Mark) : edit i 0 b = 0 := by simp [edit]

variable [Almanac] [Calendar]

abbrev Mature (i a j : ℕ) := 0 < a ∨ assign i < j

/-- Positive-slice hardware test. No knowledge of the chamber rollout is
required to apply it, not even of through-slice pose samples. -/
structure AdmitsVent (i a j : ℕ) (f : Flow) : Prop where
  smooth : ContDiff ℝ ∞ f
  sol : coordDivergence f = 0
  support : Function.support f ⊆ {x | ‖x‖ ≤ acr 1068 i}
  size : JetBoundOn m 1 1 f univ (high 956 i)⁻¹
  core {x} : Mature i a j → 0.75 ≤ D i (time i a j) x →
    ‖curl f x‖ ≤ chilly 0.0025 i

open Classical in
def vent (i a j : ℕ) (c : Ctrl) : Flow :=
  if a ≤ active ∧ AdmitsVent i a j c.1 then c.1 else 0

lemma admits_vent_zero (a j : ℕ) : AdmitsVent i a j 0 where
  smooth := contDiff_const
  sol := coordDivergence_op.zero
  support := by simp
  size _ _ := JetBoundAt.zero.weaken (inv_pos.mpr (scalePower_pos _ _)).le
  core _ _ := by rw [curl_op.zero, Pi.zero_apply, norm_zero]; exact (Real.exp_pos _).le

lemma admits_vent (a j : ℕ) (c : Ctrl) : AdmitsVent i a j (vent i a j c) := by
  unfold vent
  split_ifs with h
  · exact h.2
  · exact admits_vent_zero i a j

@[simp] lemma vent_zero (a j : ℕ) : vent i a j 0 = 0 := by simp [vent]

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes
