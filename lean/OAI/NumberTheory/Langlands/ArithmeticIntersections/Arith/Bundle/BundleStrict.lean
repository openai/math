module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs

/-! # Strict maps at all points -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open FundamentalCurve

variable {R : Arith} (A B : R.Bundle)

/-- Strict rational generic map, in case of horizontal resolutions as
in Definition fc:stack:strict (including wandering points). -/
structure Strict (f : Mor A.gen B.gen) : Prop where
  rat : A.Rat B f
  strictAt (x : Point R) : A.StrictAt B x f

/-- Strict in both directions. -/
structure StrictIso (e : IsoA A.gen B.gen) : Prop where
  hom : A.Strict B e.hom
  inv : B.Strict A e.inv
