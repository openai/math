module

public import OAI.Analysis.VectorCalculus.Linear
public import OAI.Analysis.Calculus.JetBounds.Special
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Radial and compact homotopies, annular solenoidal cutoff

The `star*` operators are the Poincaré homotopy to `a`, local to segments.
The `bog*` operators are the compactly supported Bogovskiĭ variant on a ball.
Our compact formula deposits mass onto a bump via straight-line interpolation;
in the input of degree 3 it leaves the integral times the bump as error.
Using both, `trim` cuts a solenoidal field to a ball. It is the identity inside
and uses only the annulus to bound the correction there.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.DifferentialForms

@[expose] public noncomputable section

open _root_.MeasureTheory Metric

namespace SolenoidalCutoff
open scoped FastNormed FastVector

variable {𝕜 : Type} [RCLike 𝕜]

def Bog.mass (a : R3) (R : ℝ) : ℝ := ∫ y, cutBall a (R / 4) (R / 2) y

def bogBump (a : R3) (R : ℝ) (x : R3) : ℝ :=
  (Bog.mass a R)⁻¹ • cutBall a (R / 4) (R / 2) x

namespace Bog
variable {E : Type} [SMul ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def ray (a : R3) (t : ℝ) (x : R3) := a + t • (x - a)

def rayK (a : R3) (A : R3 → E → F) (n : ℕ) (f : R3 → E) (t : ℝ) (x : R3) :=
  t ^ n • A (x - a) (f (ray a t x))

abbrev unitInterval := Set.Icc (0 : ℝ) 1

/-- Radial operator (n = degree - 1, A = contraction). -/
@[no_expose]
def star (a : R3) (A : R3 → E → F) (n : ℕ) (f : R3 → E) (x : R3) :=
  ∫ t in unitInterval, rayK a A n f t x

def slide (a : R3) (R : ℝ) (f : R3 → E) (t : ℝ) (x u : R3) :=
  bogBump a R (x - t • u) • f (x + (1 - t) • u)

def kernel (a : R3) (R : ℝ) (A : R3 → E → F) (n : ℕ) (f : R3 → E) (t : ℝ) (x u : R3) :=
  (-(t ^ n)) • A u (slide a R f t x u)

abbrev domain (R : ℝ) := closedBall (0 : R3) (2 * R)

/-- Compact operator (n = 3 - degree, A = contraction). The extra variable
u in the integration is a velocity. -/
@[no_expose]
def bog (a : R3) (R : ℝ) (A : R3 → E → F) (n : ℕ) (f : R3 → E) (x : R3) :=
  ∫ t in unitInterval, ∫ u in domain R, kernel a R A n f t x u

omit [SMul ℝ E] in
theorem star_def (a : R3) (A : R3 → E → F) (n : ℕ) :
    star a A n = fun f x => ∫ t in unitInterval, rayK a A n f t x := by rfl

theorem bog_def (a : R3) (R : ℝ) (A : R3 → E → F) (n : ℕ) :
    bog a R A n = fun f x => ∫ t in unitInterval, ∫ u in domain R, kernel a R A n f t x u := by rfl

def i₁ (u : R3) (y : V 3 𝕜) := dot (ofRealVec 𝕜 u) y
def i₂ (u : R3) (y : V 3 𝕜) := -cross (ofRealVec 𝕜 u) y
def i₃ (u : R3) (y : 𝕜) := y • ofRealVec 𝕜 u

end Bog

/-- Radial homotopy from degree one to zero. -/
def starGrad (a : R3) : (R3 → V 3 𝕜) → R3 → 𝕜 := Bog.star a Bog.i₁ 0
/-- Radial homotopy from degree two to one. -/
def starCurl (a : R3) : (R3 → V 3 𝕜) → R3 → V 3 𝕜 := Bog.star a Bog.i₂ 1
/-- Radial homotopy from degree three to two. -/
def starDiv (a : R3) : (R3 → 𝕜) → R3 → V 3 𝕜 := Bog.star a Bog.i₃ 2

/-- Compact homotopy from degree two to one. -/
def bogCurl (a : R3) (R : ℝ) : (R3 → V 3 𝕜) → R3 → V 3 𝕜 := Bog.bog a R Bog.i₂ 1
/-- Compact homotopy from degree three to two. -/
def bogDiv (a : R3) (R : ℝ) : (R3 → 𝕜) → R3 → V 3 𝕜 := Bog.bog a R Bog.i₃ 0

def Bog.innerCut (a : R3) (r R : ℝ) : R3 → ℝ :=
  cutBall a (r + (R - r) / 8) (r + (R - r) / 4)

def Bog.outerCut (a : R3) (r R : ℝ) : R3 → ℝ :=
  cutBall a (r + (R - r) / 2) (r + 3 * (R - r) / 4)

/-- Trim a divergence-free field to compact support, preserving its restriction to an
inner ball. The only information used for the correction is from the transition annulus.

Indeed take `g` by the compact homotopy on the divergence defect. Then `g` itself has
zero divergence in the inner ball with a buffer, so we can recover it there as a curl,
with the help of `starCurl`, and thus remove its effect there. Written without derivatives
of `g` to preserve continuity in `C^k`. -/
@[no_expose]
def trim (a : R3) (r R : ℝ) (f : R3 → V 3 𝕜) (x : R3) : V 3 𝕜 :=
  let χ := Bog.outerCut a r R
  let ψ := Bog.innerCut a r R
  let g := bogDiv a R (fun y => dot (ofRealVec 𝕜 (grad χ y)) (f y))
  χ x • f x + (ψ x - 1) • g x +
    cross (ofRealVec 𝕜 (grad ψ x)) (starCurl a g x)

namespace Bog
variable {a : R3} {r R : ℝ}
local notation "V₃" => V 3 𝕜

def body (χ : R3 → ℝ) (f : R3 → V₃) (x : R3) := χ x • f x

def source (χ : R3 → ℝ) (f : R3 → V₃) (x : R3) :=
  dot (ofRealVec 𝕜 (grad χ x)) (f x)

def returnField (a : R3) (r R : ℝ) (f : R3 → V₃) :=
  bogDiv a R (source (outerCut a r R) f)

def wedge (χ : R3 → ℝ) (g : R3 → V₃) (x : R3) :=
  cross (ofRealVec 𝕜 (grad χ x)) (g x)

theorem trim_eq (f : R3 → V₃) :
    trim a r R f = fun x =>
      body (outerCut a r R) f x +
      body (fun y => innerCut a r R y - 1) (returnField a r R f) x +
      wedge (innerCut a r R) (starCurl a (returnField a r R f)) x := by rfl

end Bog
end SolenoidalCutoff

end

end OAI.Analysis.DifferentialForms
