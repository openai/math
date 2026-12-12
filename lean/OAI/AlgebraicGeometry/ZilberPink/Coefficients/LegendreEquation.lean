module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreResidues
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHMatrix

/-!
# Inversion for the Legendre equation on our line
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Filter
open scoped _root_.Topology Matrix.Norms.Operator

/-- On a high tail, P solves the equation in T. -/
def Equation (T : ℂ → ℂ) (P : ℂ → GL Ix ℂ) : Prop :=
  ∀ᶠ z in high, den (T z) ≠ 0 ∧
    ∀ v, HasDerivAt T v z →
      HasDerivAt (fun w => (P w).val) ((P z).val * (v • ode (T z))) z

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {X : Panel 2 (line E).H Ix} {a : ℂ → (line E).H.Mark}

lemma IsLegendre.equation (h : IsLegendre X) (ca : ∀ᶠ z in high, ContinuousAt a z) :
    Equation (coord ∘ a) (X.P ∘ a) :=
  ca.mono fun _ cz => ⟨den_coord _, fun _ d => h.der cz d⟩

lemma gauge_val (b : ℂˣ) :
    (gauge b).val = !![b.val⁻¹, 0; 0, b.val] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gauge, gradeUnit_val]

def icoord (s : (line E).H.Mark) : ℂˣ := .mk0 _ (inv_ne_zero (good s).1)

def flip (X : Panel 2 (line E).H Ix) (s : (line E).H.Mark) : GL Ix ℂ :=
  X.P s * gauge (icoord s)

private lemma flip_identity (u v : ℂ) (g : den u ≠ 0) :
    ((-v / u^2) • ode u⁻¹) * !![u⁻¹, 0; 0, u] + !![-v/u^2, 0; 0, v] =
      !![u⁻¹, 0; 0, u] * (v • ode u) := by
  obtain ⟨h, h'⟩ := mul_ne_zero_iff.mp g
  unfold ode
  rw [show u⁻¹^2 - 1 = -(u^2 - 1)/u^2 by field_simp; ring]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [num, Matrix.mul_apply, Fin.sum_univ_two, -neg_sub] <;>
    field_simp <;> ring

lemma den_inv {u} (h : den u ≠ 0) : den u⁻¹ ≠ 0 := by
  simpa [den, inv_pow, sub_eq_zero] using h

lemma IsLegendre.flip_equation (h : IsLegendre X) (ca : ∀ᶠ z in high, ContinuousAt a z) :
    Equation (fun z => (coord (a z))⁻¹) (flip X ∘ a) := by
  let u z := (coord (a z))⁻¹
  filter_upwards [ca] with z cz
  have g : den (u z) ≠ 0 := den_inv (den_coord _)
  refine ⟨g, fun v dv => ?_⟩
  change HasDerivAt u v z at dv
  have di : HasDerivAt (fun w => (u w)⁻¹) (-v / u z ^ 2) z :=
    dv.inv (inv_ne_zero (good _).1)
  have dt : HasDerivAt (coord ∘ a) (-v / u z ^ 2) z := by
    simpa only [Function.comp_def, u, inv_inv] using di
  have dD : HasDerivAt (fun w => (gauge (icoord (a w))).val)
      !![-v / u z ^ 2, 0; 0, v] z := by
    simp_rw [gauge_val]
    refine OAI.NumberTheory.Transcendence.MumfordTate.M.RH.matrix_hasDerivAt.mpr fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact di
    · exact hasDerivAt_const _ 0
    · exact hasDerivAt_const _ 0
    · exact dv
  convert! (h.der cz dt).mul dD using 1
  rw [Function.comp_apply, flip, Units.val_mul, mul_assoc, mul_assoc, ← mul_add,
    gauge_val]
  refine congrArg _ ?_
  simpa only [u, icoord, Units.val_mk0, inv_inv] using (flip_identity (u z) v g).symm

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
