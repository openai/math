module

public import OAI.NumberTheory.Langlands.DG.Db
public import OAI.NumberTheory.Langlands.DG.Db.Total
public import OAI.NumberTheory.Langlands.Derived.Presentation

/-! Inputs about complexes used to present the quotient. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Db

open _root_.CategoryTheory Limits
open scoped Ac ZeroObject

attribute [local instance] linearA

class Base : Prop where
  complexes (A : Ac.{0}) [QLinear A] :
    Derived.Complexes (C := (cpx A).triCat) (cpx.ι A)
  control (A : Ac.{0}) [QLinear A] (D : DGCat.{0}) [Stable D] :
    Control (cpx A) D (cpx.ι A)
  extend {A : Ac.{0}} [QLinear A] {D : DGCat.{0}} [Stable D]
    (f : A ⥤ D.Obj) [f.Additive] (neg : ∀ X Y, D.NoNeg (f.obj X) (f.obj Y)) :
    ∃ F : Enh (cpx A) D, cpx.ι A ⋙ F.h = f

end OAI.NumberTheory.Langlands.DG.Db
