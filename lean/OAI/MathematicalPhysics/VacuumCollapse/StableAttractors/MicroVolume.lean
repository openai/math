module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Euclidean conventions for local microlocal analysis

On spaces with `Axes` we normalize volume by coordinate transport and identify
covectors with the same space using the coordinate dot product (need not induce
the given norm).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory

/-- Volume is ordinary coordinate volume. -/
class IsAxesVolume (E : Type) {ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Fintype ι] [MeasureSpace E] : Prop where
  mp : MeasurePreserving (fun (x : E) i => Axes.coord i x)

instance : IsAxesVolume ℝ :=
  ⟨(volume_preserving_funUnique Unit ℝ).symm⟩

instance {ι : Type} [Fintype ι] [DecidableEq ι] : IsAxesVolume (ι → ℝ) :=
  ⟨MeasurePreserving.id volume⟩

namespace Axes

variable {E F ι κ : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ] [Fintype κ]

/-- Coordinate dot product. -/
def dot (x y : E) : ℝ := ∑ i, coord i x * coord i y

/-- Plane wave, positive sign and no 2π in the phase. -/
def wave (ξ x : E) : ℂ := Complex.exp (Complex.I * dot ξ x)

/-- Transpose action on covectors (coordinates as for `dot`). -/
def tr (A : E →L[ℝ] F) (ξ : F) : E := ∑ i, dot ξ (A (vec i)) • vec i

variable [MeasureSpace E] [MeasureSpace F] [IsAxesVolume E] [IsAxesVolume F]

variable (E) in
theorem volume_mp : MeasurePreserving (fun (x : E) i => Axes.coord i x) := IsAxesVolume.mp

instance : IsAxesVolume (E × F) := by
  have := (volume_mp E).sigmaFinite
  have := (volume_mp F).sigmaFinite
  constructor
  convert! (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ κ => ℝ)).comp
    ((volume_mp E).prod (volume_mp F)) using 1
  funext p i
  cases i <;> rfl

end Axes

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
