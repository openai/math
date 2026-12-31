module

public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.RadialHomotopy
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.ResponseSwitch
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.SlotSessions
public import OAI.Analysis.PotentialTheory.BiotSavart.NewtonianKernel
public import OAI.Analysis.Harmonic.SolidHarmonic.HarmonicJets
public import OAI.Analysis.Calculus.JetBounds.Holder


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField Set
variable [Scale] [p : Params]

open Calendar
open scoped FastVector ContDiff

/-!
## At a node of the mesh

Reportable data for the slot experiment. Available even at marker commits
and before consumption of any control at that node.
-/

abbrev Aperture := VJet (p.K 1070)

/-- Inward and outward readings. -/
def inward (i : ℕ) : (R3 → R3) → Aperture :=
  VJet.readInAt _ (acr 1170 i) (rc i)

def outward (i : ℕ) : (R3 → R3) → Aperture :=
  VJet.readOutAt _ (acr 1170 i) (rc i)

/-- Regular velocity. -/
def regular (i : ℕ) (k : Aperture) (x : R3) : R3 :=
  k.eval ((rc i)⁻¹ • x)

/-- Singular velocity with the through-aperture filling understood. -/
def singular (i : ℕ) (j : Aperture) (x : R3) : R3 :=
  j.fill (cash 1170 i)⁻¹ ((rc i)⁻¹ • x)

/-- Incoming velocity. Need an explicit age guard, as arm is not always used. -/
def arriving (i a : ℕ) (F : Frame) (j : Aperture) : R3 → R3 :=
  if a = 0 then 0 else F.symm.pull (singular i j)

/-- Data snapshot. Includes poses with secant boosts.

Predictions read this in the spatial poses reported. We need no prediction
at the last knot or on zero slices (K and J irrelevant then).
-/
structure Spot extends Knot where
  q : R3 → R3
  K : Aperture
  J : Aperture
  /-- Arm boost at which we read for regular transfer. -/
  flash : R3

namespace Spot

variable (s : Spot)

def body : R3 → R3 := biotSavart 0 s.q

def reg (i : ℕ) := regular i s.K

def sing (i a : ℕ) := arriving i a s.arm s.J

end Spot

/-! ## Recordings -/

/-- Film of a whole single-slot experiment. -/
structure Film where
  atNode : ℕ → ℕ → Spot
  raw : ℕ → ℕ → Ctrl

instance : CoeFun Film (fun _ => ℕ → ℕ → Spot) := ⟨Film.atNode⟩

/-- Predicate on whole films: the ones we must pay through. -/
class Cinema where
  paid : ℕ → Film → Prop

export Cinema (paid)

variable [Calendar]

section
variable [Cinema]

/-- A whole year in scope. -/
structure Roll (i a : ℕ) (f : Film) : Prop where
  paid : paid i f
  age : a ≤ maxAge

/-- Snapshot occurrence, through readiness (not consumption). -/
structure Seen (i a j : ℕ) (s : Spot) : Prop where
  age : a ≤ maxAge
  knot : j ≤ K i
  ticket : ∃ f, paid i f ∧ f a j = s

theorem Roll.seen {i a j : ℕ} {f : Film} (hf : Roll i a f) (hj : j ≤ K i) :
    Seen i a j (f a j) := ⟨hf.age, hj, f, hf.paid, rfl⟩

end

/-!
## Probe

Hardware measurements at a snapshot, Paper IV, GP/GV. All clearance
apertures for this are fixed in the nominal charts; the probes themselves
do not have to follow any chamber's moving local coordinates.

The venting input trims a velocity residual. For the minus-chamber
donation or main-chamber assignment, we issue trims of the vorticity
residual. Neither needs a velocity or vorticity *source* supported on
the aperture's interior boundary; the annulus-local Bogovskiĭ cutoff
gives solenoidal extensions. We need no speed here in the temporal
direction: these are knot-synchronous readings.
-/

abbrev Lens.radius (i : ℕ) := acr 1177 i / ratio i

/-- Nominal aperture pole. -/
abbrev Lens.star (i a j : ℕ) := pole i (time i a j)

/-- Clearance to identify chamber velocities after consuming the residual. -/
def fit (i a j : ℕ) : Set R3 :=
  {x | ‖x‖ ≤ acr 1068 i / 3 ∧
    (0 < a → 8 * Lens.radius i ≤ dist x (Lens.star i a j))}

def Mark.read (b : Mark) (q : Flow) : Flow :=
  trim b.c b.r b.R q

def Prober.gate (i : ℕ) : Mark := ⟨0, 0.4 * acr 1068 i, 0.8 * acr 1068 i⟩
def Prober.hole (i a j : ℕ) : Mark := ⟨Lens.star i a j, 3 * Lens.radius i, 4 * Lens.radius i⟩

/-- Excise near incoming cavity. -/
def punch (i a j : ℕ) (e : Flow) : Flow :=
  if a = 0 then e else e - (Prober.hole i a j).read e

def probe (i a j : ℕ) (e : Flow) : Flow :=
  (Prober.gate i).read (punch i a j e)

namespace Spot

variable (s : Spot)

/-- Inner velocity (before live correction). -/
def inner (i a : ℕ) : Flow := s.reg i + s.body + s.sing i a

/-- Raw assay as presented at a node. Consumption uses `vent` and `edit`. -/
def assay (i a j : ℕ) (u : Flow) : Ctrl :=
  (probe i a j (u - s.inner i a), fun b => b.read (curl u - s.q))

/-- Effective velocity for the slice in knot calibration. -/
def fused [Almanac] (i a j : ℕ) (c : Ctrl) : Flow :=
  s.inner i a + vent i a j c

end Spot

/-! ## Raw-field charges for the body contribution -/

structure BodyBounds (q : Flow) (R C M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ q
  sol : coordDivergence q = 0
  support : Function.support q ⊆ {x | ‖x‖ ≤ R}
  jet : JetBoundOn m 1 1 q univ C
  cheap (x) : ‖q x‖ ≤ M

namespace BodyBounds

omit [Calendar] [Scale] p
variable {q r : Flow} {R S C D M L : ℝ}

theorem support_ball (h : BodyBounds q R C M) :
    Function.support q ⊆ Metric.closedBall 0 R := by
  simpa [Metric.closedBall] using h.support

theorem compact (h : BodyBounds q R C M) : HasCompactSupport q :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) h.support_ball

theorem mono (h : BodyBounds q R C M) (hR : R ≤ S) (hC : C ≤ D) (hM : M ≤ L) :
    BodyBounds q S D L where
  smooth := h.smooth
  sol := h.sol
  support _ hx := (h.support hx).trans hR
  jet := h.jet.weaken hC
  cheap x := (h.cheap x).trans hM

theorem add (h : BodyBounds q R C M) (k : BodyBounds r R D L) :
    BodyBounds (q + r) R (C + D) (M + L) where
  smooth := h.smooth.add k.smooth
  sol := by
    funext x
    have := coordDivergence_op.add (h.smooth.differentiable (by simp) x)
      (k.smooth.differentiable (by simp) x)
    rw [h.sol, k.sol, Pi.zero_apply, add_zero] at this
    exact this
  support := (Function.support_add q r).trans (union_subset h.support k.support)
  jet := h.jet.add k.jet
  cheap x := norm_add_le_of_le (h.cheap x) (k.cheap x)

end BodyBounds

abbrev Stored (i : ℕ) (q : Flow) :=
  BodyBounds q (acr 1067 i) (high 948 i) (vpow 0.00001 i)

/-! ## Strict past preview, on session indices -/

section
open Mesh

variable [SlotSession]

/-- Reported vorticity at a knot. -/
class Camera where
  source : ∀ {i}, Session i → ℕ → ℕ → Flow

export Camera (source)

variable [Swept] [Camera]

class Photographed (i : ℕ) : Prop where
  same {s s' : Session i} {a j} :
    Trial s → Trial s' → Past s s' a j → source s a j = source s' a j

class Visible : Prop where
  good : Ev i, Photographed i

end

/-! ## Snapshot charges & joining -/

/-- Snapshot charges, through positive steps and boundary corners. -/
structure Armed (i a j : ℕ) (s : Spot) : Prop where
  prices : s.toKnot.Good (ratio i) (big 261 i)
  duration_pos : 0 < s.duration ↔ Positive i j
  duration_price : |s.duration - delta i a j| ≤ delta i a j / vpow 0.1 i
  place : (0 < a ∨ j = K i) → Position i (time i a j) s.arm
  bearing : 0 < a → Positive i j → Bearing i (time i a j) s.arm
  regular : Positive i j → ‖s.K‖ ≤ vpow 0.00001 i
  singular : Positive i j → 0 < a → ‖s.J‖ ≤ vpow 0.00001 i
  flash : ‖s.flash - s.arm.u‖ ≤ chilly 0.05 i

lemma duration_cost {i a j} {d} (h : |d - delta i a j| ≤ delta i a j / vpow 0.1 i)
    (hv : 2 ≤ vpow 0.1 i) : d ∈ Icc (delta i a j / 2) (2 * delta i a j) := by
  have h0 := delta_nonneg i a j
  obtain ⟨l, r⟩ := abs_le.mp (h.trans (div_le_div_of_nonneg_left h0 (by norm_num) hv))
  constructor <;> linarith only [l, r, h0]

/-- Edge between a parent (age a + 1) and child (age a). -/
structure Joined (i a j : ℕ) (s t : Spot) : Prop where
  sync : s.toKnot.Sync t.toKnot
  inward : Positive i j →
    t.K = inward i ({ s.arm with u := s.flash }.vel (s.reg i + s.body))
  outward : Positive i j → s.J = outward i (t.body + t.sing i a)

variable [Almanac] [Markers] [Cinema]

/-- Passing packet from terminal age 0 to new age 0:
the two reports after issue add up to the one before. -/
def relayed (i : ℕ) (f g : Film) : Prop :=
  (g 0 0).q = (f 0 (K i)).arm.vort ((f 0 (K i)).q - (f 1 0).q)

def receiptErr (i : ℕ) := Real.exp (-10 * yFund i)

/-- Body, pose, price and instantaneous layer charges. Calendar lanes:
knots before actions. -/
class Snapshots (i : ℕ) : Prop where
  -- Global fee; also negligible tails at pocket taps on all surviving ages
  store {a j s} : Seen i a j s → Stored i s.q
  tail {a j s x} : Seen i a j s → 0 < a →
    0.002 ≤ E i (time i a j) x → ‖s.q x‖ ≤ chilly 0.009 i
  -- Poses
  armed {a j s} : Seen i a j s → Armed i a j s
  march {a j f} : Roll i a f → 0 < a → j < K i →
    (f a j).toKnot.March (f a (j + 1)).toKnot
  seam {a f} : paid i f → a < maxAge →
    (f a (K i)).arm.still = (f (a + 1) 0).arm.still
  -- Marker-ready
  minus {f b} : paid i f → b ∈ donors i →
    HolderJetOn m 0.5 1 (f 0 (dona i)).q b.band (high 948 i)
  main {f} : paid i f →
    HolderJetOn m 0.5 1 (f 0 (assign i)).q (assist i).band (high 948 i)
  -- Assignment jumps
  donation {f} : paid i f → ∀ x,
    ‖(f 0 (dona i + 1)).q x - (f 0 (dona i)).q x -
      ∑ b ∈ donors i, edit i (f.raw 0 (dona i)) b x‖ ≤ receiptErr i
  assign_jump {f} : paid i f →
    (f 0 (assign i + 1)).q - (f 0 (assign i)).q = edit i (f.raw 0 (assign i)) (assist i)
  -- Other instantaneous steps
  abandon {f} : paid i f → ∀ x,
    ‖(f 0 (leave i + 1)).q x - (f 0 (leave i)).q x‖ ≤ receiptErr i
  unchanged {a j f} : Roll i a f → 0 < a → j < K i → ¬ Positive i j →
    (f a (j + 1)).q = (f a j).q
  -- Seams
  survive {a f x} : paid i f → a < maxAge → E i (time i a (K i)) x ≤ 0.95 →
    (f (a + 1) 0).q x = (f a (K i)).q x

class Recorded : Prop where
  good : Ev i, Snapshots i

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes
