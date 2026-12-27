module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Recovery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Len

/-!
# P3 recovery theorems, actual

This instantiates Recovery with the geographic (or rational)
section complexes and comparison. Here “actual” refers to the choice
of interiors. With at least two active axes, sections with finite auxiliary
coefficients recover the localization bicomplex and its arrows up to
vertical quasi-isomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Raw

open Common Replay

universe v u

variable {C : P4.Context} {S : Finset Nat.Primes}
    {K : Type} [Field K] [NumberField K] [Places K]

namespace Atlas
variable (A : Atlas K S) (D : Sheet C) (J : Finset ℝ)


/-- H⁰ of meromorphic and Laurent. -/
def ports : Ports S A.ref (Book C) where
  mero := A.meroFunctor D J ⋙ homologyFunctor _ _ 0
  laur v := A.anyFunctor D J v.val ⋙ homologyFunctor _ _ 0
  expand v N := homologyMap (A.locAt D J N v.val) 0 ≫
    homologyMap (A.toAny D J N v.val).hom 0

/-- Compact-support cohomology of sections. -/
def samples : Observables K S (Book C) :=
  fun i ↦ A.compactFunctor D J ⋙ homologyFunctor _ _ i

def comparisonArrow (i : ℤ) : Replay.Precision.source S A.ref i D.PW ⟶ A.samples D J i where
  app N := A.alpha D J N i
  naturality _ _ f := (A.alpha_naturality D J f i).symm

/-- Derived and integral recovery claims. -/
abbrev Derived (two : Two S) : Prop :=
  Recovery.{v,u} two A.ref D.PW J.card (A.ports D J) (A.samples D J)
    (A.comparisonArrow D J) D.nlen FinLen


variable {A D J}

lemma replay_positive (h : 2 ≤ J.card) : 0 < localRange J := by
  unfold localRange
  omega

def conductor (c : A.Comparison D J) (h : 2 ≤ J.card) :
    Conductor (A.ports D J) D.PW where
  m N := A.meroAlpha D J N 0
  l v N := A.anyAlpha D J v.val N 0
  mero N a := (c.mero N a).iso 0 (replay_positive h)
  laur v N _ := (c.any v.val N).iso 0 (replay_positive h)
  m_nat f := A.meroAlpha_naturality D J f 0
  l_nat v {_ _} f := A.anyAlpha_naturality D J v.val f 0
  shift v N := (A.meroAlpha_locAt_assoc D J N v.val 0
    (homologyMap (A.toAny D J N v.val).hom 0)).trans
      (congrArg (_ ≫ ·) (A.laurentAlpha_toAny D J N v.val 0))

end Atlas


lemma Sheet.measures (D : Sheet C) : Measures D.PW D.nlen FinLen where
  reads M _ _ e := ⟨(D.finite_PW M).iso e, (D.nlen_iso e).symm.trans (D.nlen_PW M)⟩

variable {J : Finset ℝ}

theorem Atlas.Comparison.derived {A : Atlas K S} {D : Sheet C}
    (c : A.Comparison D J) (two : Two S) :
    A.Derived.{v,u} D J two :=
  recovery D.measures two (A.conductor c) (A.comparisonArrow D J)
    (fun i hi N h ↦ (c.compact N h).iso i hi)

theorem rational_derived
    (two : Two S)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty) :
    (rational S).Derived.{v,u} D J two :=
  (rational_comparison two D live ne).derived two

theorem geographic_derived
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K)
    (two : Two S)
    (D : Sheet C) (live : (J : Set ℝ) ⊆ C.model.axes) (ne : J.Nonempty) :
    (geographic i h r).Derived.{v,u} D J two :=
  (geographic_comparison i h r two D live ne).derived two

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
