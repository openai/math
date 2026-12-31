module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseModes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.CommonEmptyTTDec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyTTATF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase

/-!
# Cylinder graviton modes

Spatial harmonics for the `graviton` field (chiral Weyl in
right-invariant frame), Lie rotation matrix, polarization and
wall trace. Conventions in `WBase.Modes`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

open Matrix
open scoped Real ComplexConjugate

namespace TT

/-- Electric part from chiral Weyl in the mirror class.
`f = electric f - i magnetic f`. -/
def electric (f : ESU → CM 3) : ESU → CM 3 :=
  (2 : ℂ)⁻¹ • (f + flip f)

/-- Magnetic part. -/
def magnetic (f : ESU → CM 3) : ESU → CM 3 :=
  (Complex.I / 2) • (f - flip f)

/-- Wall signal: reads the angular tracefree part of the
third-order metric coefficient for a free solution. -/
def trace (f : ESU → CM 3) (w : cyl) : CM 3 :=
  (2/3 : ℂ) • atf w.2.val (f (w.1, S3.equator w.2))

/-- Wall quarter-turn quaternion used for `graviton`. -/
def wallTurn : S3 :=
  ⟨Grav.wallQuarterQ, by
    rw [Grav.wallQuarterQ, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [dotProduct, Fin.sum_univ_four]
    norm_num [arr4_0, arr4_1, arr4_2, arr4_3]⟩

def modeScale (n : ℕ) : ℝ :=
  16 * π * Real.sqrt ((n+1 : ℝ) * (n+2) * (n+3) * (n+4))

/-- Spatial TT harmonic synthesized from level n coefficients,
with graviton normalization. -/
def harmonic (n : ℕ) (B : Spin.Pair 4 n) (q : S3) : CM 3 :=
  (modeScale n : ℂ) • Spin.toSTF (Spin.paired 4 n (Spin.rebase 4 n wallTurn wallTurn⁻¹ B) q)

/-- Pullback by a spatial rotation on the coefficient matrix. -/
def rot (n : ℕ) (r : S3) (B : Spin.Pair 4 n) : Spin.Pair 4 n :=
  Spin.rebase 4 n (wallTurn⁻¹ * r⁻¹ * wallTurn) (wallTurn * r⁻¹ * wallTurn⁻¹) B

def axisGen (n : ℕ) (w : V 3) : CM (n+1) :=
  ∑ i, ((w i : ℂ)/2) • Spin.gen n i

/-- Infinitesimal version of `rot`; the Lie generator of
spatial pullback by rotation with angular velocity w. -/
def rotLie (n : ℕ) (w : V 3) (B : Spin.Pair 4 n) : Spin.Pair 4 n :=
  B * axisGen n (S3.rotate wallTurn *ᵥ w) - axisGen (n+4) (S3.rotate wallTurn⁻¹ *ᵥ w) * B

end TT

namespace Grav

/-- Complexified polarization at oscillator inputs a,b:
positive-frequency C from a, negative from b (mirror conjugate).
Real physical field corresponds to b=a. -/
def polar (a b : GravOsc) (x : ESU) : CM 3 :=
  graviton a x + (TT.flip (graviton b) x).map (starRingEnd ℂ)

def wall (a : GravOsc) : cyl → CM 3 :=
  TT.trace (graviton a)

def wallReal (a : GravOsc) (x : cyl) : Mat 3 3 :=
  (2 : ℝ) • (wall a x).map Complex.re

end Grav

namespace GMode

def spatial (k : GMode) : S3 → CM 3 :=
  TT.harmonic k.1 (single k.2.1 k.2.2 1)

/-- Lie rotation matrix (row k, column j). Thus in column j,
coefficients for the derivative of `j.spatial` pulled back by
rotation with angular velocity w. -/
def rotCoeff (w : V 3) (k j : GMode) : ℂ :=
  TT.rotLie k.1 w (of fun i l => if j = ⟨k.1, i, l⟩ then 1 else 0) k.2.1 k.2.2

theorem rotCoeff_level (w : V 3) (n : ℕ) (k j : Fin (n+5) × Fin (n+1)) :
    rotCoeff w ⟨n, k⟩ ⟨n, j⟩ = TT.rotLie n w (single j.1 j.2 1) k.1 k.2 := by
  unfold rotCoeff
  congr 3
  ext i l
  rcases j with ⟨j, h⟩
  simp

theorem rotCoeff_of_ne (w : V 3) (k j : GMode) (h : k.1 ≠ j.1) :
    rotCoeff w k j = 0 := by
  have h0 (i : Fin (k.1+5)) (l : Fin (k.1+1)) : j ≠ ⟨k.1, i, l⟩ :=
    by rintro rfl; exact h rfl
  simp only [rotCoeff, ite_eq_right (h0 _ _)]
  change TT.rotLie k.1 w 0 _ _ = _
  rw [TT.rotLie, Matrix.zero_mul, Matrix.mul_zero, sub_zero, Matrix.zero_apply]

end GMode

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
