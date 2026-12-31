module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHTape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Gate reading construction (definitions)

Implementation of the variant of Foundry.2. We record metric rather than curvature, using
a gauge projection to make a triangular Taylor-coefficient algorithm.

Internal layer. Formulas first, on ordinary arrays. `Gate` packages
`chartNorm` and `row` for external use. The `k` of an `H k` or `U k`
is the degree: the number of **derivatives**, not the full tensor rank.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core

set_option autoImplicit false

abbrev I := Fin 4
abbrev H (k : ℕ) := HTape I (Mat 4) k
abbrev U (k : ℕ) := HTape I (X 4) k

variable {k : ℕ}

/-- Metric coming from a chart `P`. -/
def flat (P : X 4 → X 4) (x : X 4) : Mat 4 :=
  (mink 3).pull (jac P x)

/-- Gauge operator at positive order `k`: effect on `flat` at that order
of adding Taylor coefficient `u` at order `k+1` to a chart with linear part identity. -/
def gaugeOp (u : U (k+1)) : H k :=
  fun a i j => (mink 3).mv (u.slice i a) j + (mink 3).mv (u.slice j a) i

/-- Naive Euclidean pairing on arrays (including all ordered indices). -/
def pair (h p : H k) : ℝ :=
  ∑ a, ∑ i, ∑ j, h a i j * p a i j

def GaugePerp (h : H k) : Prop :=
  ∀ u : U (k+1), u.Symm → pair h (gaugeOp u) = 0

/-- Admissible residual metric coefficient after chart correction. -/
structure Residual (h : H k) : Prop where
  symm : h.Symm
  mat : ∀ a, (h a).Symm
  gauge : GaugePerp h

/-- Choose a chart correction giving residual perpendicular to gauge. Used with `k > 0`. -/
def gaugeProj (k : ℕ) : H k →L[ℝ] U (k+1) :=
  Classical.epsilon fun P => ∀ h, (P h).Symm ∧ GaugePerp (h - gaugeOp (P h))

/-- Twice linear Ricci at Minkowski on such coefficients. -/
def linRic (h : H (k+2)) : H k :=
  fun a i j =>
    ∑ r, ∑ s, mink 3 r s * (
      (h.slice r).slice i a j s +
      (h.slice r).slice j a i s -
      (h.slice r).slice s a i j -
      (h.slice i).slice j a r s)

/-- Residuals killed by linear Ricci (already a submodule). -/
def target (k : ℕ) : Submodule ℝ (H (k+2)) :=
  Submodule.span ℝ {h | Residual h ∧ linRic h = 0}

def rowRank (k : ℕ) : ℕ := Module.finrank ℝ (target k)

def basis (k : ℕ) : Module.Basis (Fin (rowRank k)) ℝ (target k) :=
  Module.finBasis ℝ _

/-- Probe just the projection onto target space at each order. -/
def sense (h : H (k+2)) : X (rowRank k) :=
  fun i => pair (basis k i) h

local notation "Data" => (Tape I (Mat 4))

/-- The correction at top order for converting cylinder to physical derivatives;
uses only lower orders because the rescaling factor is one at the point. -/
def scaleCorrection (t : Data k) : H (k+1) :=
  htape (k+1) (fun z : X 4 => (Real.exp (-2 * z 0) - 1) • t.eval z) 0

/-- Transform all slots by F. -/
def pull (F : Mat 4) (h : H k) : H k :=
  fun a => (h.pre F a).pull F

/-- Normalized coefficient in orthonormal frame of physical metric. -/
def normalized (t : Data (k+1)) : H (k+1) :=
  pull t.value.coframe.inv
    (t.part le_rfl + scaleCorrection (t.trunc (Nat.le_succ k)))

def error (t : Data (k+1)) (P : X 4 → X 4) : H (k+1) :=
  normalized t - htape (k+1) (flat P) 0

/-- Chart with input measured in orthonormal frame.
At step of order `k+1` add the term of degree `k+2`. -/
def chartNorm : (d : ℕ) → Data d → X 4 → X 4
  | 0, _ => id
  | k+1, t =>
    let P := chartNorm k (t.trunc (Nat.le_succ k))
    let u := gaugeProj (k+1) (error t P)
    fun z => P z + u.eval z

/-- Reading from order `k+2`. The last chart correction has no effect on it. -/
def row (t : Data (k+2)) : X (rowRank k) :=
  sense (error t (chartNorm (k+1) (t.trunc (Nat.le_succ _))))

abbrev Coord (d : ℕ) :=
  Σ k : Fin (d-1), Fin (rowRank k.val)

def atCoord {d : ℕ} (t : Data d) (j : Coord d) : ℝ :=
  row (t.trunc (m := j.1.val+2) (by have := j.1.isLt; omega)) j.2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core
