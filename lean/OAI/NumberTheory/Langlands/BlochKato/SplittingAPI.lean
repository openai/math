module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.Weights
public import OAI.NumberTheory.Langlands.SelmerGlobal

/-!
# Splitting interfaces

The splitting engine is used to prove `NonnegativeVanishing`.
`WeightSplitting` includes pos:strict; see also
`WeightFiltrationTheory` (with pure semisimplicity).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

class NonnegativeVanishing [PeriodRings] : Prop where
  vanishing
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}
    (hX : X.Geometric) (hw : X.WeightsIn ι (Set.Ici 0)) :
    X.geomExt = ⊥

namespace WeightSplitting

open FRep

variable [PeriodRings]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

/-- A continuous extension, de Rham at places above p, whose subobject has
weights ≥ j and quotient has weights ≤ j. -/
structure Hyp
    (ι : QpBar p ≃+* ℂ) (j : ℤ)
    {X Y Z : FRep (QpBar p) (AbsGal F)}
    (i : X.Hom Y) (q : Y.Hom Z) : Prop extends ShortExact i q where
  cont : Y.IsContinuous
  loc (v : FinPlace F) : (Y.loc v).LocalGeometric
  geom_left : X.Geometric
  geom_right : Z.Geometric
  wt_left : X.WeightsIn ι (Set.Ici j)
  wt_right : Z.WeightsIn ι (Set.Iic j)

end WeightSplitting

class WeightSplitting [PeriodRings] : Prop where
  split
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X Y Z : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {j : ℤ}
    {i : X.Hom Y} {q : Y.Hom Z} (h : WeightSplitting.Hyp ι j i q) :
    ∃ s : Z.Hom Y, Function.RightInverse s q
  unique_of_strict
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X Y Z : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {j : ℤ}
    {i : X.Hom Y} {q : Y.Hom Z} (h : WeightSplitting.Hyp ι j i q)
    (hw : X.WeightsIn ι (Set.Ioi j)) :
    ∃! s : Z.Hom Y, Function.RightInverse s q

end OAI.NumberTheory.Langlands.BlochKato
