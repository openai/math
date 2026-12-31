module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftDefs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Reading the smooth field

We often need a clean coefficient computed from a smooth perturbation of
the background metric. We need:

* bounds and leading-order comparison;
* finite-accuracy agreement across various parts of the construction;
* FEAS;
* causality and path estimates;
* linearization (to get the low problem right).

See Cg, Ch, Cs and V-part calibration. Here we arrange *exact*
polynomiality in this field at the level of clean formulas to program.
This helps with proofs by interpolation, and lets us retain all powers
until the crucial final extraction of pulse tables. We also arrange
strict localization with cutoffs (on wires, and on entire writing jobs).

Our field argument is normalized. To read the actual smooth perturbation,
we first divide by wavelength and apply cutoffs. The result is a field
of unit cost (in fact much better). The polynomiality is checked on
arbitrary fields of unit cost, meaning here unit cost through many
derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param Filter
open scoped Topology

/-- Derivative budget on reader inputs. -/
@[upar_def] def kReader : Hy ℕ := giant 1450

def ReadCost [Scale] (a : Hy ℝ) (m : Hy Fld) : Prop :=
  ∀ x : Hy (V 4), Jet kReader 0 a m x

/-- Unit-cost smooth path in the reader input. -/
def ReadPath [Scale] (m : Hy (ℝ → Fld)) : Prop :=
  ∀ t : Hy ℝ, Lim t → ∀ n : Hy ℕ, Std YY n →
  ∀ d : Hy ℝ, Std YY d → Ev (0 < d) →
  ∀ s : Hy ℝ, s ≲[sub] hh ^ d → ReadCost (n * d) (fd n m t s)

def Arc (t : Hy ℝ) : Prop := Ev (|t| ≤ 1)

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Polynomial coefficients of a curve as a germ at zero, when defined. -/
def apCoeff (f : ℝ → E) : ℕ → E :=
  Classical.epsilon fun c => ∃ d : ℕ, (∀ j > d, c j = 0) ∧
    f =ᶠ[𝓝 0] (fun t => ∑ j ∈ Finset.range (d+1), t^j • c j)

def ReadBounded (k : ℕ) (m : Fld) : Prop :=
  ContDiff ℝ k m ∧
    ∃ C : ℝ, ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j m x‖ ≤ C

/-- Linear response of a reader. Define on all fields by linear extension
when possible. -/
def readAD : Hy ((Fld → E) → Fld →ₗ[ℝ] E) :=
  fun f => Classical.epsilon fun D =>
    ∀ m, ReadBounded kReader m → D m = apCoeff (fun t => f (t • m)) 1

attribute [irreducible] apCoeff readAD

end

section

variable {E : Hy Type} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]

/-- Polynomial curve (on a compact parameter interval). -/
def APoly (f : Family (ℝ → E)) : Prop :=
  ∃ d : Hy ℕ, Std YY d ∧ Ev (∃ c : ℕ → E,
    ∀ t, |t| ≤ 1 → f t = ∑ j ∈ Finset.range (d+1), t^j • c j)

def ReadArc [Scale] (m : Hy (ℝ → Fld)) : Prop :=
  APoly m ∧ ∀ t : Hy ℝ, Arc t → ReadCost 0 (m t)

def ReadPoly [Scale] (f : Family (Fld → E)) : Prop :=
  ∀ m : Hy (ℝ → Fld), ReadArc m → APoly (fun t => f (m t))

end

/-! ## Reader cutoffs -/

def readPad (h : ℝ) : ℝ := √(Real.log h⁻¹) / 4 + 1

def padLen (wire : Bool) (h : ℝ) : ℝ :=
  if wire then readPad h else 2 * readPad h

def padInner (wire : Bool) : ℝ :=
  if wire then 0.1311 else 0.1312

def padOuter (wire : Bool) : ℝ :=
  if wire then 0.1312 else 0.1314

def readWin (wire : Bool) (h t₀ t₁ : ℝ) : Set (V 4) :=
  {x | rad (sp x) ≤ padOuter wire ∧
    x 0 ∈ Set.Icc (t₀ - padLen wire h - 1) (t₁ + padLen wire h + 1)}

def readFactor (wire : Bool) (h t₀ t₁ : ℝ) (x : V 4) : ℝ :=
  Real.smoothTransition ((padOuter wire ^ 2 - rad (sp x) ^ 2) /
    (padOuter wire ^ 2 - padInner wire ^ 2)) *
  Real.smoothTransition (x 0 - (t₀ - padLen wire h - 1)) *
  Real.smoothTransition ((t₁ + padLen wire h + 1) - x 0)

/-- Normalize and restrict reading to a window,
narrower for a wire than for a writing job. -/
def cutRead (wire : Bool) (h t₀ t₁ : ℝ) : Fld →ₗ[ℝ] Fld where
  toFun n x := (readFactor wire h t₀ t₁ x / h) • n x
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' r n := funext fun x => smul_comm _ r (n x)

abbrev wireRead := cutRead true
abbrev writeRead := cutRead false

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
