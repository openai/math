module

public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.C06.Frame.Input
public import OAI.NumberTheory.BSD.C06.Forge.Input
public import OAI.NumberTheory.BSD.C06.Forge.Lim
public import OAI.NumberTheory.BSD.C06.Orient.Score
public import OAI.NumberTheory.BSD.C06.Split.Defs
public import OAI.NumberTheory.BSD.Prob.Label.Ops

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Frame

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage Edge LexMod MeasureTheory

variable [AG.stage.GradeAPI]

/-- Conditioned single-edge module, its renamed copy and product. -/
structure SinglePair (E : Geo) (S : RankStage) (c : Color)
    (s : ℝ) (μ : Measure (Good Bool)) where
  F : LexMod (widthChart E (base c).scope) S.C
  linear : F.IsLinear S.k.toScalars
  good : F.GoodPD
  G : LexMod (widthChart E (twin c).scope) S.C
  iso : (F.rename (stdEq c)).Iso G
  H : LexMod (widthChart E ((base c).scope ∪ (twin c).scope)) S.C
  xp : IsBox₂ F G H
  diag (a b : ℝ) : F.volEuler (a • (base c).a.sq + b • (base c).b.sq) = s * (a+b)
  tPair : testPair (base c) (twin c) H.volEuler = ∫ g, g.traceTest c false true ∂μ
  tPhase : c = .M → testPhase (base c) (twin c) H.volEuler = ∫ g, g.phaseTest false true ∂μ

/-- Conditioning principle on a pair of label-bearing copies. -/
def Supports (E : Geo) (S : RankStage) {A : S.C.Obj}
    (x : Label A.Cut (Good Unit))
    (y : Label (A ⊗ₒ A).Cut (Good Bool)) : Prop :=
  ∃ ok : Cell (A ⊗ₒ A).Cut → Prop, Cell.Closed ok ∧ y.All ok ∧
    (∀ p : Cell A.Cut, ok (p.right A)) ∧
    ∀ p : Cell A.Cut, ok (p.left A) →
      x.All (·.Comm p) ∧
      y.Preserves (p.yes ⊗ₛ p.yes) ∧
      ∀ c, Nonempty (SinglePair E S c (HeckeWeil.AR.len p.yes) (y.massOn (p.yes ⊗ₛ p.yes)))

/-- Labels in one, two, three copies are consistent; one copy live. -/
structure LiveTriple {C : Stage} [C.Full] [C.Tensor] {A : C.Obj}
    (x : Label A.Cut (Good Unit))
    (y : Label (A ⊗ₒ A).Cut (Good Bool))
    (z : Label ((A ⊗ₒ A) ⊗ₒ A).Cut (Good (Fin 3))) : Prop where
  live : ∃ r : ℝ, r < 1 ∧ ∀ᵐ g ∂x.mass, g.Live r ()
  l : x.left A = y.map fun g => g.res fun _ => false
  r : x.right A = y.map fun g => g.res fun _ => true
  e12 : y.edge12 A = z.map fun g => g.res fun b => cond b 1 0
  e23 : y.edge23 A = z.map fun g => g.res fun b => cond b 2 1
  e13 : y.edge13 A = z.map fun g => g.res fun b => cond b 2 0

/-- Input to orientation: live triple supporting conditioning even after mapping out. -/
def Output (E : Geo) (S : RankStage) : Prop :=
  ∃ (A : S.C.Obj) (x : Label A.Cut (Good Unit)) (y : Label (A ⊗ₒ A).Cut (Good Bool))
    (z : Label ((A ⊗ₒ A) ⊗ₒ A).Cut (Good (Fin 3))),
    0 < A.vol ∧ LiveTriple x y z ∧
    ∀ T (m : RankStage.Map S T),
      Supports E T (m.F.label x) (((m.F.root A).tens (m.F.root A)).label y)

class Theorem : Prop where
  build {E : Geo} {R} {P : RankStage → Prop} :
    RankStage.UltraClosed P → Input E R → P R → ∃ S, P S ∧ Output E S

end OAI.NumberTheory.BSD.C06.Frame
