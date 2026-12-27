module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Common.EC

variable {K : Type} [Field K] [NumberField K] (E : EC K)

/-- Generated system for the line bundle of `2m·[0]`. We test by a section's vanishing orders
at geometric points. -/
structure HeightTest where
  m : ℕ
  pos : 0 < m
  L : LineBundle E.space
  origin : let i := algebraMap K (AlgebraicClosure K)
    ∃ u : (L.bc i).Section, u.order (0 : E.pt i) = 2*m ∧
      ∀ P : E.pt i, P ≠ 0 → u.order P = 0
  n : ℕ
  s : Fin n → L.Section
  gen : LineBundle.Generated s

namespace HeightTest
variable {E} (t : E.HeightTest)

def height (P : E.pts K) (a : (t.L.fiber P).Frame) : ℝ :=
  Height.logHeight fun i ↦ a.coord ((t.s i).app P)

end HeightTest

/-- Symmetric bilinear pairing normalized on the diagonal by `2·[0]`. -/
structure Canonical (b : E.pts K →ₗ[ℤ] E.pts K →ₗ[ℤ] ℝ) : Prop where
  symm (P Q) : b P Q = b Q P
  bounded (t : E.HeightTest) : ∃ C, ∀ P a, |t.m * b P P - t.height P a| ≤ C

def pairing : E.pts K →ₗ[ℤ] E.pts K →ₗ[ℤ] ℝ :=
  Classical.epsilon E.Canonical

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
