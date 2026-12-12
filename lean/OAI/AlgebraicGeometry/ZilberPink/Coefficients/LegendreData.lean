module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreSystem

/-!
# The comparison and connection of the Legendre family
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

abbrev Ix := Fin 2
abbrev Square (R : Type) := Matrix Ix Ix R
abbrev Sq := Square ℂ

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

/-- Numerator, using the Legendre pf formula with square parameter,
normalization chosen for `ode`. -/
def num (t : ℂ) : Sq :=
  let u := (1-2*t^2)/3
  !![u, (t^4-t^2+1)/9; -1,-u]

def ode (t : ℂ) : Sq := (t*(t^2-1))⁻¹ • num t

open scoped ComplexConjugate

def test (M : Sq) : ℝ := (conj (M 0 0) * M 1 0).im

open scoped Matrix.Norms.Operator in
structure IsLegendre (X : Panel 2 (line E).H Ix) : Prop where
  sound : X.Sound
  integral : X.Integral
  betti : X.BettiIntegral
  det (s t) : (X.P s).val.det = (X.P t).val.det
  orient (s) : test (X.P s).val ≠ 0
  der {a : ℂ → (line E).H.Mark} {z v : ℂ} : ContinuousAt a z →
    HasDerivAt (coord ∘ a) v z →
    HasDerivAt (fun w => (X.P (a w)).val)
      ((X.P (a z)).val * (v • ode (coord (a z)))) z

lemma good (s : (line E).H.Mark) : coord s ≠ 0 ∧ coord s ^ 2 ≠ 1 :=
  (good_iff E _).mp ((line E).good_coord ((line E).H.loc s))

lemma loc_of_eq {s t : (line E).H.Mark} (h : coord s = coord t) : (line E).H.loc s = (line E).H.loc t :=
  (line E).injective_coord (funext fun _ => h)

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
