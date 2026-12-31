module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.CutFam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunsAt.Affine
public import Mathlib.Order.SupIndep

/-!
# Emitter tape structure theorems

Theorem interfaces. Part of P1 `toric:tape`.

`ETape.StructureAPI` contains subdivision properties, period independence,
and exact slopes in the case of rank-uniform cuts.
`ETape.DepthAPI` refers to additional properties related to the sharp upper depth.
`ETape.RankAPI` contains the generic maximal rank theorem.
The first is elementary and holds without ambient hypotheses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

namespace CutFam

variable {t : ETape P L} {B : Box L} (c : t.CutFam B)

/-- Degree of the cut at each width (for rational cuts). -/
def deg (w : ℝ) : ℝ := ((t.S B w).d (c w)).toReal

/-- Slope, with cost sign. -/
def rate : ℝ := c.deg 0 - c.deg 1

end CutFam

variable (t : ETape P L)

structure Structured : Prop where
  /-- Affine slot degree. -/
  runsAt_deg (B) : RunsAt (fun w ↦ (t.S B w).deg) (-(t.mult * B.moment))
  /-- Period independence on reduction. Together with `Laws.period` and
  monicity of evaluation there this says the period evaluates by isomorphism. -/
  period_indep {p s x y h} (hh : 0 < h) {w a b} (hab : a ≤ b)
      (hs : FBand.Partition s x y) (hp : y - x = logPrime p) (hw : w = h * logPrime p) :
    s.SupIndep (fun I ↦ ((P.reduce p a b).map (t.ev ⟨I,h,hh⟩ w)).range)
  /-- Splitting on subdivisions, generically (inclusions are monic). -/
  resG_subdivide {B : Box L} (w) {s} (hs : FBand.Partition s B.band.lo B.band.hi) :
    s.sup (fun I ↦ (t.resG B (B.withBand I) w).range) = ⊤ ∧
    s.SupIndep (fun I ↦ (t.resG B (B.withBand I) w).range)
  /-- Splitting on subdivisions, on every prime reduction (inclusions are monic). -/
  resR_subdivide {B : Box L} (w) {s} (hs : FBand.Partition s B.band.lo B.band.hi)
      (p) {a b} (hab : a ≤ b) :
    s.sup (fun I ↦ ((P.reduce p a b).map (t.res B (B.withBand I) w)).range) = ⊤ ∧
    s.SupIndep (fun I ↦ ((P.reduce p a b).map (t.res B (B.withBand I) w)).range)
  /-- Affine degree of any invariant rational family. -/
  runs {B} {c : t.CutFam B} (hc : c.Invariant) (hr : c.Rational) :
    RunsAt c.deg (-c.rate)
  /-- Additivity of the cost slope under a split band subdivision. Thus together
  with the per-band lower and upper bounds we get the manuscript integral against
  the rank distribution, characterized by Riemann sum bounds over all subdivisions. -/
  rate_split {B : Box L} {s} (hs : FBand.Partition s B.band.lo B.band.hi)
      (c : t.CutFam B) (hc : c.Invariant) (hr : c.Rational)
      (d : ∀ I, t.CutFam (B.withBand I))
      (hd : ∀ I ∈ s, (d I).Invariant)
      (hr' : ∀ I ∈ s, (d I).Rational)
      (split : c 0 = s.sup (fun I ↦ (t.resG B (B.withBand I) 0).push (d I 0))) :
    c.rate = ∑ I ∈ s, (d I).rate
  /-- Uniform rank case of the integral law. -/
  runs_uniform (B : Box L) (c : ∀ I, t.CutFam (B.withBand I)) (r : ℝ)
      (hc : ∀ I ≤ B.band, (c I).Invariant)
      (hr : ∀ I ≤ B.band, (c I).Rational)
      (rk : ∀ I ≤ B.band, R.rank (c I 0).obj = r * (B.withBand I).mass)
      (res : ∀ I ≤ B.band, (t.resG B (B.withBand I) 0).push (c I 0) ≤ c B.band 0) :
    RunsAt (c B.band).deg (-(r * B.moment))

class StructureAPI : Prop where
  structured {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L} : t.Valid → t.Structured

namespace Valid

export StructureAPI (structured)

end Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
