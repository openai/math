module

public import OAI.NumberTheory.BSD.C02.Tape.Table
public import OAI.NumberTheory.BSD.C04.Box

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

/-- Target data: subfield, color, coordinates and box. -/
structure Target (K : NF) (s : Scale) where
  F : NF
  le : F ≤ K
  σ : F.Gal
  X : Coord s
  B : BSD.Box

namespace Target

variable {K : NF} {s : Scale} (T : Target K s)

/-- Mass (rank). -/
def mass : ℝ := T.X.mult * T.B.m

/-- The price bound, with absolute constant C, at width w. -/
def price (C w : ℝ) : ℝ :=
  T.X.mult * T.B.M *
    (w + T.B.h * (C * (T.F.R + Real.log (2 / T.B.band.ell))))

/-- The tape register at a given modulus (not necessarily standard). -/
abbrev lab (N : Modulus) : HeckeWeil.Ent.Reg s.ent :=
  (T.X.base T.F).lab N

end Target
end OAI.NumberTheory.BSD.C02
