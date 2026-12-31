module

public import OAI.NumberTheory.Langlands.Ainf
public import OAI.ArithmeticGeometry.Langlands.Depth
public import OAI.NumberTheory.Langlands.Witt.Bounded

/-!
# Gauss norms on Ainf

Definitions. See `GaussBasic` for lemmas. Restricted from bounded rational
Witt vectors, with Teich digit norm exponent s and p norm p⁻¹.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ainf

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]

open _root_.OAI.NumberTheory.Langlands.Witt

def bounded : Ainf p A →+* Bounded p (Tilt p A) := Bounded.of.comp Laurent.of

/-- Gauss norm, intended for `s > 0`. -/
def gauss (s : ℝ) (x : Ainf p A) : ℝ := Bounded.gauss s (bounded x)

/-- Gauss depth lower bound. -/
def High (s : ℝ) (x : Ainf p A) (d : ℝ) : Prop := gauss s x ≤ pRad p d

/-- Gauss depth upper bound. -/
def Low (s : ℝ) (x : Ainf p A) (d : ℝ) : Prop := pRad p d ≤ gauss s x

end OAI.NumberTheory.Langlands.Ainf
