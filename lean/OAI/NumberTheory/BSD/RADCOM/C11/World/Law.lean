module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnBox
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.PressureDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {C : Sheet}

namespace Chart

/-- Integrality of scalars. -/
def Scalars {S : Shell C} (c : Chart S ℝ) (K : Type*) [Field K] [C.Linear K] : Prop :=
  ∀ ⦃A⦄, S.Ok A → ∀ a : K, c.Integral A A ((S.η A).sca a)

end Chart

namespace C11

structure Corr (U : Type) where
  val {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] : (I → U) → ℝ

instance {U : Type} : Zero (Corr U) := ⟨⟨fun _ => 0⟩⟩

variable [C.Tensor] {U : Type} {W : C.Ob}

def Corr.on {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (c : Corr U)
    (p : I → U) (A : (W.word I).Col) : ℝ :=
  Nat.card A.I * c.val p

/-- Visibility sets; no closedness assumed until final limit. -/
structure Vis (W : C.Ob) where
  mem {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] :
    (W.word I).Col → C.Cut → Prop

def Vis.lat {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (v : Vis W)
    (A : (W.word I).Col) : Set A.total.Lat :=
  {x | v.mem A x.val}

structure Vis.Valid (v : Vis W) (w : Words W U) : Prop where
  reg {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {p : I → U} {A : (W.word I).Col} {x} : (w.chart p).Reg A x → v.mem A x
  le {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : (W.word I).Col} {x} : v.mem A x → x ≤ A.total.full
  inf {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : (W.word I).Col} {x y} : v.mem A x → v.mem A y → v.mem A (x ⊓ y)
  sup {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : (W.word I).Col} {x y} : v.mem A x → v.mem A y → v.mem A (x ⊔ y)

namespace Words

variable (w : Words W U)

def Scalars (K : Type*) [Field K] [C.Linear K] : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → U), (w.chart p).Scalars K

def ZeroTotal : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → U) (A : (W.word I).Col), (w.chart p).d A = 0

def Nonpos : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → U) {A : (W.word I).Col} {x}, (w.chart p).Reg A x → (w.chart p).deg A x ≤ 0

variable [C.Length] [C.Rectangle]

structure Law : Prop where
  law {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → U) : (w.chart p).Law
  columns {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → U) : (w.chart p).Columns
  reg {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p q : I → U) (A : (W.word I).Col) (x) :
    (w.chart p).Reg A x ↔ (w.chart q).Reg A x
  rename' {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (e : J ≃ I) (p : I → U) (A : (W.word J).Col) (hi) :
    ((w.chart p).D (A.repart (W.wordRename_on e) hi)).Same ((w.chart (p ∘ e)).D A)
  boxed' {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    (e : J ⊕ K ≃ I) (p : I → U) (hi) :
    (w.chart (p ∘ e ∘ Sum.inl)).Boxed (w.chart (p ∘ e ∘ Sum.inr)) (w.chart p)
      (columnBox (W.wordSplit_on e) hi)

structure Spectator [Zero U] : Prop where
  zero {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : (W.word I).Col} {x} : (w.chart (I := I) 0).Reg A x → (w.chart (I := I) 0).deg A x = 0
  cyl' {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    (e : J ⊕ K ≃ I) (p : I → U) (hi) :
    p ∘ e ∘ Sum.inr = 0 →
    (w.chart (p ∘ e ∘ Sum.inl)).Cyl (w.chart (I := K) 0) (w.chart p)
      (columnBox (W.wordSplit_on e) hi)

end Words
end C11
end OAI.NumberTheory.BSD.RADCOM
