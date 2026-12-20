module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Gauge
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Robust
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Splitter
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Probe
public import OAI.NumberTheory.BSD.RADCOM.C11.Word.Equiv
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeDefs

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {C : Sheet}

abbrev Chart.famShapes [C.Ab] {S : Shell C} {V : Type*} (c : Chart S V) :=
  S.freeShapes c.Reg

abbrev Sheet.Ob.familyBase (X : C.Ob) :=
  X.columnShell.embed X.oneCol

namespace C11

variable [C.Linear KB]

namespace GaugeOp

variable [C.Ab] {X : C.Ob} {I : Type} [Fintype I] {S : Shell C}

/-- The gauge is isometric at each torsion tuple. -/
def Gauged (P : GaugeOp X I) (c : Chart S ℝ) (q : S.Shapes) (F : S.F) : Prop :=
  ∀ t, c.Isom (P.objL q F (C11EC.torLine t) (P.base t)) F (P.arrow t)

end GaugeOp

variable [C.Tensor]

structure WordOps (W : C.Ob) where
  point (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    GaugeOp (W.word I) (I × Fin 2)
  reindex {I J : Type}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (e : I ≃ J) :
    (point I).Reindex (point J) (Word.renameCoord e _) (W.wordRename e).inv
  product {I J K : Type}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (e : I ⊕ J ≃ K) :
    (point I).Product (point J) (point K) (Word.splitCoord e _) (W.wordSplit e).inv

namespace WordOps

variable {W : C.Ob} {U : Type} (P : WordOps W) (w : Words W U)

def Integral : Prop :=
  ∀ ⦃I : Type⦄ [Fintype I] [DecidableEq I] [Nonempty I] (p : I → U),
    (P.point I).Integral (w.chart p).free (W.word I).familyBase

def Generates : Prop :=
  ∀ ⦃I J K : Type⦄
    [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (e : I ⊕ J ≃ K),
    GenInv (Set.range (P.product e).left.φ ∪ Set.range (P.product e).right.φ)

variable [C.Ab]

structure Valid : Prop where
  good {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → U) :
    (P.point I).Good (w.chart p).free (w.chart p).famShapes (W.word I).familyBase
  rational {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → U) :
    (P.point I).Rational (w.chart p).free (W.word I).familyBase
  gauged {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → U) :
    (P.point I).Gauged (w.chart p).free (w.chart p).famShapes (W.word I).familyBase

structure Rich (w : Words W PProbe) : Prop extends P.Valid w where
  robust {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → PProbe) :
    (P.point I).Robust (w.chart p).free (w.chart p).famShapes (W.word I).familyBase
  generates : P.Generates
  splits (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    ∃ s : (P.point I).Splitter, ∀ (p : I → PProbe) (u : I → Fin 2 → ℤ),
      (∀ i, IsCoprime (u i 0) (u i 1)) →
      (∀ i, (∑ j, (u i j : ℝ) * (p i).x j) = 0) →
      (P.point I).Pure (w.chart p).free (W.word I).familyBase (s.edge u)

end WordOps
end C11
end OAI.NumberTheory.BSD.RADCOM
