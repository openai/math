module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Cell
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Match
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Probe

/-!
# Variation interface on words

A display specifies horizontal degrees to go with the vertical ones
on all columns. This data has a number of predicates (`Base` for the
structural conditions, `Fit` for centering and height conditions;
`Good` also the raw variational inequality; `Success` the outcomes
of variation).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Quat
open Variation OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] {W : C.Ob} {σ : Type}

structure Display (w : Quat W σ) where
  h {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : (W.word I).Col) : QCol (I × σ) → Deg A.total.Lat ℝ

namespace Display

variable {w : Quat W σ} (d : w.Display)

def cell {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : (W.word I).Col) : Cell A.total.Lat (I × σ) :=
  ⟨(w.chart I).lat A, d.h A⟩

abbrev one (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :=
  d.cell (W.word I).oneCol

variable [C.Length] [C.Complete]

def HasCylinder [Finite σ]
    {I J K : Type}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (e : J ⊕ K ≃ I) (A : (W.word J).Col) (B : (W.word I).Col) : Prop :=
  ∃ f, (d.cell A).Cylinder (d.one K) (d.cell B)
    (QMat.select (fun p => (e (.inl p.1), p.2)))
    (QMat.select (fun p => (e (.inr p.1), p.2))) f

structure Base [Finite σ] : Prop where
  base {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : (W.word I).Col) : (d.cell A).Base
  cylinder {I J K : Type}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (e : J ⊕ K ≃ I) :
    total (W.word K).Lat = 1 → (d.one K).d.deg ⊤ = 0 →
      d.HasCylinder e (W.word J).oneCol (W.word I).oneCol ∧
      ∀ A : (W.word J).Col,
        ∃ B : (W.word I).Col, Nat.card B.I = Nat.card A.I ∧ d.HasCylinder e A B

structure Fit (β : Beta) : Prop where
  mass {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : (W.word I).Col) : total A.total.Lat = Nat.card A.I
  fit {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : (W.word I).Col) : (d.cell A).Fit β

structure Success [Fintype σ] [DecidableEq σ] (β : Beta) (e : QEuler σ) : Prop where
  symm : e.IsSymm
  cell {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : (W.word I).Col) :
    (d.cell A).Success β ((Nat.card A.I : ℝ) • e.word I)

variable {R Λ : Type} {w : Quat W (R × Bool)} (d : w.Display)

structure Good [Finite R] [Nonempty R]
    (β : Beta) (P : PairData β.val) (M : Match R Λ) : Prop
    extends d.Base, d.Fit β where
  dual {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : (W.word I).Col) :
    (d.cell A).Dual β ((Nat.card A.I : ℝ) • P.raw M I)

end Display
end OAI.NumberTheory.BSD.RADCOM.C11.Quat
