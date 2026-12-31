module

public import OAI.NumberTheory.Langlands.FundamentalCurve.BesselEstimate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Stability

/-! # Bessel in ambient and reduced arithmetics -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bower

open ArithmeticIntersections Arith ED Extension

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor] [Division]
variable (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)

/-- Bessel at one phase. Horizontal categories are as in alignment stability:
models on the horizontal wire system. `Valid` with `c = false` means generated
by intervals in neutrals (code intervals), `true` means generated up to form
completion and complete for forms. `HeightLaw` means an actual unitary action
on an actual height space (dense by unary families), given by translation on
families with the prescribed normalization.

`estimate` is Bessel in either case. We include existence/well-posedness
clauses, and compatibility with the canonical choices on horizontal codes and,
when the input arithmetic is form complete, on their form completion as well.
-/
structure BowerLevel : Prop where
  prices : l.Prices m
  scales : m.D.ScalesDegree
  translate {c} {M : Model m.D} : Valid m.D c M → ∀ z,
    M.ScaledLift M (m.D.action.act z) (translate m.D M z)
  model (c) : ∃ M : Model m.D, Valid m.D c M ∧
    M.R.Coherent ∧ M.R.Trimmed ∧ M.R.IsDense
  height {c} {M : Model m.D} : Valid m.D c M → M.R.Coherent →
    ∃ (H : HilbRep (TimeGroup G)) (k : Marks M.R H), HeightLaw m.D s M k
  actual (c) : (c = true → R.FormComplete) →
    Valid m.D c (m.horiz c).toArithModel ∧
    (m.horiz c).R.Coherent ∧
    HeightLaw m.D s (m.horiz c).toArithModel (actual m.D s c)
  estimate {c} {M : Model m.D} {H : HilbRep (TimeGroup G)} {k : Marks M.R H} :
    Valid m.D c M → HeightLaw m.D s M k →
    ∀ f, l.RegularLSC f → BesselReport l H f

def AmbientBessel : Prop :=
  ∀
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
    {L : ℝ}
    {R : Arith} {P : PrimePlaces R} {t : Tape P L}
    [R.Ambient]
    {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R},
    l.UnitPhase m → s.Valid → BowerLevel l m s

def ReducedBessel : Prop :=
  ∀
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
    {L : ℝ}
    {R : Arith} {P : PrimePlaces R} {t : Tape P L}
    [R.Full] [R.Trimmed]
    {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R},
    l.UnitPhase m → s.Valid → BowerLevel l m s

end OAI.NumberTheory.Langlands.FundamentalCurve.Bower
