module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Curve.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid
open C11EC Sheet AG AG.Space OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Linear KB] [C.Length]
  {V : C.Ob} {I Λ : Type} [Fintype I]
  (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)

/-- Finite score at offset zero. -/
def score (H : Line M) (h : ℤ) (S : Finset Γ) (Y : C.Cut) : ℝ :=
  len ((g.curve A x 0 H).via S Y) - h * len Y

/-- Scalar hypograph lower-bound condition. -/
def Lower (Y : C.Cut) (c : ℝ) : Prop :=
  ∀ ⦃H h⦄, IsTwist H h → ∀ S, c ≤ g.score A x H h S Y

/-- Scalar section degree at one integral probe. -/
def delta : Deg C.Cut ℝ where
  Reg Y := Y ≤ V.full ∧ ∃ c, g.Lower A x Y c
  deg Y := sSup {c | g.Lower A x Y c}

end OAI.NumberTheory.BSD.RADCOM.C11.Grid
