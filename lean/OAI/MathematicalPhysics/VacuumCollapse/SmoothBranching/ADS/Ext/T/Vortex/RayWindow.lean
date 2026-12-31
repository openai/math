module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Book
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Limiting well data to use in the optical construction

For the optical reduction (end of ADS ttorus) we want to know the Hartree
potential plus centrifugal term on a somewhat larger region than just
where the wave itself is staying. The scaled potential at log radius
`τ²(x+c)`, minus the energy and divided by τ², is to have good widths,
agree with a limiting well, and have bounded slope with signs on the tails.
Here are requirements, also recording irrationality tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Radii.Spec] [Book]

def windowRadius (c x : K) := K.exp (τZ ^ 2 * (x+c))

def windowSet : Set K := {x | Price (-τVal) x}

structure Window (i : Hand) (c : K) (W : K → K) (w : ℝ → ℝ) : Prop where
  shift : Price 0 c
  potential : ∀ x ∈ windowSet, ∀ Z : KV 2, Z ⬝ᵥ Z = windowRadius c x ^ 2 →
    V Book.f i Z - Book.E i + K.real (Radii.Spec.a i) / (2 * (Z ⬝ᵥ Z)) =
      τZ ^ 2 * W x
  lifts : LiftsOn W windowSet
  hol : ∀ x ∈ windowSet, Hol W (disc 0 x)
  tails : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ windowSet,
    |difZ W x 1| ≤ K.real B ∧
    (K.real B ≤ x → (K.real B)⁻¹ ≤ difZ W x 1) ∧
    (x ≤ -K.real B → difZ W x 1 ≤ -(K.real B)⁻¹)
  smooth : ContDiff ℝ 2 w
  convex (x) : 0 < deriv (deriv w) x
  limit : ∀ {x u}, Shadows x u →
    Shadows (W x) (w u) ∧
    Shadows (difZ W x 1) (deriv w u) ∧
    Shadows (difZ (fun y => difZ W y 1) x 1) (deriv (deriv w) u)
  gap : Irrational (Radii.Spec.q i / Real.pi * ∫ x, Real.sqrt (-2 * w x))

class WindowLaw [Ridge] : Prop where
  window (i : Hand) : ∃ c W w, Window i c W w
  doppler (i : Hand) (j : Center) :
    Irrational ((Radii.Spec.q i.rev / √(Ridge.power 0 j i.rev)) /
      (Radii.Spec.q i / √(Ridge.power 0 j i)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex
