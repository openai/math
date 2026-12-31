module

public import OAI.NumberTheory.Langlands.ParamFamily.Basic
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Label
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Isobar
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Actuation
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Grades.Schur
public import OAI.NumberTheory.Langlands.ParamFamily.IsInduction.InductionDefs
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Analytic
public import OAI.NumberTheory.Langlands.ParamInd

/-! # gc:inputs:local -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open Langlands

open Langlands.GlobalLanglandsGroup Langlands.GaloisReciprocity _root_.NumberField _root_.Filter

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime]

variable (ι : QpBar p ≃+* ℂ) (A : Label p G)

section
variable (X : FRep (QpBar p) (AbsGal F)) (w : ℤ)

/-- The Satake test. The exponent is w/2 (negative of the arithmetic weight
divided by 2). -/
def Arithmetic (I : Isobar F) : Prop :=
  ∀ᶠ v : FinPlace F in cofinite, I.satake v = (X.aFrobRoots v).map
    fun x => (v.q : ℂ) ^ ((w : ℂ) / 2) * ι x

variable [PeriodRings] [LocalWDData]

/-- Specification of Π when there's a lift to a semisimple geometric
representation of geometric weight w. Use `formula` with semisimplicity
to read off finite (actual WD), infinity angles, infinity signs on φ. -/
structure Manifest (I : Isobar F) : Prop where
  satake (J : Isobar F) : Arithmetic ι X w J ↔ J = I
  formula : IsobarSpec ι X w I.dual
  centered : IsobarMatch ι X.dual (-w) I

end

variable (G) in
structure Exchange where
  page {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F} :
    Param (KF G e) → Isobar F

variable (D : Exchange G)

def Exchange.phi (Y : Param (KF G e)) : ParamFamily.Actual F :=
  (D.page Y).dual.params

/-- Analytic assertions. The completed function uses the centered
(conductor-times) normalization. -/
structure BookLaw (Y : Param (KF G e)) (L : EulerData F) : Prop where
  continuation : L.HasContinuation
  cleared : Y = 1 →
    ((linearFactor 0 * linearFactor 1) * L.completedCentered).EntireOrderOne
  entire : Y ≠ 1 → L.completedCentered.EntireOrderOne
  poles (s : ℂ) : L.completedCentered.ord s < 0 ↔ Y = 1 ∧ (s = 0 ∨ s = 1)
  simple (s : ℂ) : -1 ≤ L.completedCentered.ord s
  rh (s : ℂ) : 0 < L.completedCentered.ord s → s.re = 1 / 2

variable (e) [PeriodRings] [LocalWDData]

structure Book : Prop where
  rank (Y : Param (KF G e)) : (D.page Y).rank = Y.dim
  cusp (Y : Param (KF G e)) : (D.page Y).Cuspidal ↔ Y.Simple
  zero : D.page (0 : Param (KF G e)) = 0
  add (Y Z : Param (KF G e)) : D.page (Y + Z) = D.page Y + D.page Z
  exists_lift {Y : Param (KF G e)} : Y.Simple →
    ∃ X, X.Geometric ∧ X.Simple ∧ (A.row e X).Iso Y.rep
  pure {X : FRep (QpBar p) (AbsGal F)} : X.Geometric → X.Simple →
    X.HasWeight ι (geometricWeight X) ∧ (geometricWeight X : ℚ) = -X.arithWeight
  manifest {Y : Param (KF G e)} {X w} : (A.row e X).Iso Y.rep →
    X.Geometric → X.Semisimple → X.HasWeight ι w → Manifest ι X w (D.page Y)
  analytic {Y : Param (KF G e)} : Y.Simple → BookLaw Y (D.page Y).standardData
  tempered : Ramanujan F ⊤

  phi_zero : D.phi (0 : Param (KF G e)) = 0
  phi_add (Y Z : Param (KF G e)) : D.phi (Y + Z) = D.phi Y + D.phi Z
  one : D.phi (1 : Param (KF G e)) = 1
  dual (Y : Param (KF G e)) : D.phi Y.dual = (D.phi Y).dual
  tensor (Y Z : Param (KF G e)) : D.phi (Y * Z) = D.phi Y * D.phi Z
  schur {n : ℕ} (s : Equiv.Perm (Fin n) → ℤ) (Y : Param (KF G e)) :
    (∀ v, (D.phi (Grades.schur s Y)).finite v = Grades.schur s ((D.phi Y).finite v)) ∧
    (∀ v, (D.phi (Grades.schur s Y)).infinite v = Grades.schur s ((D.phi Y).infinite v))
  sim_fin (v : FinPlace F) : ∃ f : LocalWeil v.Comp × SU2 →ₜ* KF G e,
    ∀ Y, (D.phi Y).finite v = Y.comp f
  sim_inf (v : InfinitePlace F) : ∃ f : LocalWeil v.Comp →ₜ* KF G e,
    ∀ Y, (D.phi Y).infinite v = Y.comp f

variable {e} {E : Type} [Field E] [NumberField E] {d : ClosureHom ℚ E}

structure Adjacent (a : MotionArc G e d) : Prop where
  res (Y) (b : LocalMaps a.f.base) : D.phi (Y.comp a.mapK) = (D.phi Y).bc b
  ind (Y) (b : LocalMaps a.f.base) : D.phi (Y.ind a.mapK) = (D.phi Y).ind b

structure InputsSpec : Prop where
  book {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F) : Book e ι A D
  fields {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {e : ClosureHom ℚ F} {d : ClosureHom ℚ E} (a : MotionArc G e d) : Adjacent D a

/-- Reciprocity in one position. -/
def InputsLocal : Prop := ∃ D, InputsSpec ι A D

end OAI.NumberTheory.Langlands.BlochKato.GCC
