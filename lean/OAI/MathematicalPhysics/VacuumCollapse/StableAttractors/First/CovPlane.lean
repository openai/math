module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.PairMom
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Short plane and moment tests

See [V] D6.2, D8. The short plane test
(`PlaneList.Test`) describes freezing the noise coefficient rows as plane
waves, after a unitary frame change, on a mesoscopic neighborhood
(fixed center, all reads in the same frame).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate

open Stat

namespace Spectrum

/-- Frozen moment with independent jet offsets. -/
def moment (s : Spectrum) (x : X 4) {k : ℕ} (p : Fin k → JetProbe)
    (b : Fin k → X 4) : ℝ :=
  PairMom (fun i j => s.cov x (p i) (b i) (p j) (b j)) (List.finRange k)

/-- Difference between actual line average and frozen moment. Units `len x / n`. -/
def discrepancy (n : ℝ) (s : Spectrum) (a : X 4 → Mat 4) (x y : X 4)
    {k : ℕ} (p : Fin k → JetProbe) (b : Fin k → X 4) : ℝ :=
  (∫ t in (0 : ℝ)..1, ∏ i, (p i).read n a x (b i + t • y)) - s.moment x p b

/-- Line average moment comparison. Length in wavelength units up to
`N^.2`, independent offsets up to `N^.45`, both with subpower factors. -/
def HasLine (N : Scale) (s : ℋ Spectrum) (a : ℋ (X 4 → Mat 4)) : Prop :=
  ∀ {k : ℕ} (p : Fin k → JetProbe) (x y : ℋ (X 4)) (b : ℋ (Fin k → X 4)),
    Ev (x ≠ 0) → N.Bd 0.2 y → N.Bd 0.45 b →
      N.g.Dom (discrepancy N.val s a x y p b)
        ((1 + ‖y‖) ^ (-0.1 : ℝ))

/-- Slightly larger thresholds for making a noise selection. -/
def GoodLine (N : Scale) (s : ℋ Spectrum) (a : ℋ (X 4 → Mat 4)) : Prop :=
  ∀ {k : ℕ} (p : Fin k → JetProbe) (x y : ℋ (X 4)) (b : ℋ (Fin k → X 4)),
    Ev (x ≠ 0) → Ev (‖y‖ ≤ N.val ^ (0.21 : ℝ)) → Ev (‖b‖ ≤ N.val ^ (0.46 : ℝ)) →
      N.g.Dom (discrepancy N.val s a x y p b)
        ((1 + ‖y‖) ^ (-0.1 : ℝ))

end Spectrum

open Classical in
/-- Complex unitary matrix with conjugate paired columns (to put real
noise coefficients into signed spectral slots). Indices are real slots first. -/
def Circular {I : Type} [Fintype I] (U : I × Bool → I × Bool → ℂ) : Prop :=
  (∀ i j b, U i (j, !b) = conj (U i (j, b))) ∧
  (∀ i j, (∑ k, U i k * conj (U j k)) = if i = j then 1 else 0)

/-- A discrete spectral rule attached to one event. -/
structure PlaneList (I : Type) where
  xi : I → X 3
  pol : I → Polar
  amp : I → ℝ

namespace PlaneList

def row {I : Type} (s : Spectrum) (x : X 4) (q : PlaneList I) (p : JetProbe) (b : X 4)
    (j : I × Bool) : ℂ :=
  let z := s.mode x (q.xi j.1) (q.pol j.1) p b
  q.amp j.1 * if j.2 then conj z else z

/-- Quadrature and approximate wave samples by frozen plane rows after rotation.
`a` is the normalized field (multiplied by `N`), given by its real noise coefficients.
We rotate the **coefficients** of the random read: row times matrix `U` on its right. -/
structure Test (N : Scale) (s : ℋ Spectrum) (x : ℋ (X 4)) {I : ℋ Type}
    [∀ [Cur], Fintype I] (a : ℋ (I × Bool → X 4 → Mat 4))
    (U : ℋ (I × Bool → I × Bool → ℂ)) (q : ℋ (PlaneList I)) : Prop where
  hard (i : ℋ I) : N.Mag 0 (q.xi i)
  active : Ev (∀ i, q.amp i ≠ 0 → s.d x (q.xi i) ≠ 0)
  quadrature (f : ℋ (Polar → X 3 → ℂ)) (c e : ℝ) (hc : c < 1)
    (hf : ∀ j (ξ : ℋ (X 3)), N.Mag 0 ξ →
      N.g.Sym ⊤ (f j) ξ (fun _ => N.val ^ c) (N.val ^ e)) :
    N.Negl ((∑ i, ((q.amp i : ℂ)^2 * f (q.pol i) (q.xi i))) -
      ∑ j, ∫ ξ, (s.d x ξ : ℂ) * f j ξ)
  circular : Ev (Circular U)
  read (p : JetProbe) (b : ℋ (X 4)) (hb : N.Bd 0.46 b) :
    N.g.Dom
      (rss ((fun j => ∑ i, U i j * (p.read N.val (a i) x b : ℂ)) - row s x q p b))
      (N.val⁻¹ * (1+‖b‖)^2)

end PlaneList

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
