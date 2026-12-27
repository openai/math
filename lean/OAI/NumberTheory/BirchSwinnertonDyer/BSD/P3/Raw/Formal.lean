module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.CompareLocalAlpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Lengths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Recovery

/-!
# Replay with formal interiors

Including normalized length as the partial length on constant
objects divided by the rectangle volume.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3

namespace Raw

open Formal Replay Common
open scoped Formal.Lengths

universe v u

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K]

/-- As for actual, normalized length divides by slot volume. -/
def Sheet.nlenF (D : Sheet C) (X : PIP C) : ℝ :=
  flen X / D.volume

lemma Sheet.nlenF_cast (D : Sheet C) (X : Book C) :
    D.nlenF ((castOut C).obj X) = D.nlen X := by
  simp only [nlenF, nlen, flen, cast_length]

lemma Sheet.measuresF (D : Sheet C) :
    Measures (D.PWC .f) D.nlenF FinLen := by
  constructor
  intro M _ Z e
  let g := (D.pwIso M).symm ≪≫ e
  refine ⟨((cast_fin _).mpr (D.finite_PW M)).iso g, ?_⟩
  rw [← D.nlen_PW, ← D.nlenF_cast, Sheet.nlenF, Sheet.nlenF, flen_iso g]

namespace Atlas
variable (A : Atlas K S) (D : Sheet C) (J : Finset ℝ)

/-- H⁰ of formal meromorphic and Laurent. -/
def portsF : Ports S A.ref (PIP C) where
  mero := A.meroFunctorC .f D J ⋙ homologyFunctor _ _ 0
  laur v := A.anyFunctorC .f D J v.val ⋙ homologyFunctor _ _ 0
  expand v N := homologyMap (A.locAtC .f D J N v.val) 0 ≫
    homologyMap (A.toAnyC .f D J N v.val).hom 0

/-- Compact-support cohomology of formal sections. -/
def samplesF : Observables K S (PIP C) :=
  fun i ↦ A.compactFunctorC .f D J ⋙ homologyFunctor _ _ i

def comparisonArrowF (i : ℤ) :
    Replay.Precision.source S A.ref i (D.PWC .f) ⟶ A.samplesF D J i where
  app N := A.alphaC .f D J N i
  naturality _ _ f := (A.alpha_naturalityC .f D J f i).symm

/-- Derived and integral recovery, with formal interiors. -/
abbrev DerivedF (two : Two S) : Prop :=
  Recovery.{v,u} two A.ref (D.PWC .f) J.card (A.portsF D J) (A.samplesF D J)
    (A.comparisonArrowF D J) D.nlenF FinLen

theorem deriveF (two : Two S)
    (compact : ∀ i : ℤ, i < J.card → ∀ (N : FRep _), Admissible S N.obj →
      IsIso (A.alphaC .f D J N i))
    (mero : 2 ≤ J.card → ∀ (N : FRep _), Admissible S N.obj →
      IsIso (A.meroAlphaC .f D J N 0))
    (any : 2 ≤ J.card → ∀ (w : SPlace K S) (N : FRep _), Admissible S N.obj →
      IsIso (A.anyAlphaC .f D J w.val N 0)) :
    A.DerivedF.{v,u} D J two :=
  recovery D.measuresF two (fun h ↦
    { m N := A.meroAlphaC .f D J N 0
      l w N := A.anyAlphaC .f D J w.val N 0
      mero := mero h
      laur := any h
      m_nat f := A.meroAlpha_naturalityC .f D J f 0
      l_nat w {_ _} f := A.anyAlpha_naturalityC .f D J w.val f 0
      shift w N := (A.meroAlpha_locAtC_assoc .f D J N w.val 0
        (homologyMap (A.toAnyC .f D J N w.val).hom 0)).trans
          (congrArg (_ ≫ ·) (A.laurentAlpha_toAnyC .f D J N w.val 0)) })
    (A.comparisonArrowF D J) compact

end Atlas
end Raw
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
