module

public import OAI.NumberTheory.BSD.C06.XP.Geometry
public import OAI.NumberTheory.BSD.AG.Rel.Product
public import OAI.NumberTheory.BSD.C06.XP.Base
public import OAI.NumberTheory.BSD.C11.H.Final.Reading
public import OAI.NumberTheory.BSD.C11.H.Spect.Script
import OAI.NumberTheory.BSD.AG.Rel.Linear

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11
open AG AuxGeom ShaFiniteness Stage

variable {ι κ : Type}

/-- Restrict rows on the parameter site. -/
@[implicit_reducible]
def selectRows (f : ι → κ) : Map (pow (κ × Fin 2)) (pow (ι × Fin 2)) :=
  .select (fun i => (f i.1, i.2))

theorem proj_selectRows (f : ι → κ) (i : ι × Fin 2) :
    (Map.proj i).comp (selectRows f) = Map.proj (f i.1, i.2) := rfl

theorem selectRows_prod (ι κ : Type) :
    IsProd Kalg (selectRows (Sum.inl : ι → ι ⊕ κ)).hom (selectRows Sum.inr).hom :=
  isProd_select _ _ (Equiv.sumProdDistrib _ _ _).symm.bijective

theorem front_row [Fintype ι] (t : ι → ℤ) :
    Map.row (front t) = ∑ i, t i • Map.proj (i, (0 : Fin 2)) := by
  simp [Map.row, Fintype.sum_prod_type, front]

theorem front_row_sum [Fintype ι] [Fintype κ] (t : ι → ℤ) (t' : κ → ℤ) :
    Map.row (front (Sum.elim t t')) =
      (Map.row (front t)).comp (selectRows Sum.inl) +
      (Map.row (front t')).comp (selectRows Sum.inr) := by
  simp [front_row, Fintype.sum_sum_type, Map.sum_comp, Map.zsmul_comp, proj_selectRows]

open LexMod Obj

/-- Cylinder compatibility without second-limit passage. -/
class CylinderAPI : Prop where
  ok₂ (ι κ : Type) [Fintype ι] [Fintype κ] :
    ProductOK₂ Kalg (selectRows (Sum.inl : ι → ι ⊕ κ)).hom (selectRows Sum.inr).hom
  pair {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat]
    {Y : C.Obj} {S : Script Y (Fin 2)} {F : Folios S}
    (k : C.KLin Kalg) (h : F.Good k.toScalars)
    (ι κ : Type)
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    ∃ x : XP₂ (selectRows Sum.inl).hom (selectRows Sum.inr).hom
        (F.on ι).g.F (F.on κ).g.F (F.on (ι ⊕ κ)).g.F,
      x.base.trans ((F.on ι).g.gaugeBase.tens (F.on κ).g.gaugeBase) =
        (F.on _).g.gaugeBase.trans (tensorSum fun _ : ι ⊕ κ => Y)
  compatible {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
    {Y : C.Obj} (hY : Y.vol = 1)
    {S : Script Y (Fin 2)} (hw : S.Warps) (hs : S.Spect)
    {F : Folios S} (k : C.KLin Kalg) (h : F.Good k.toScalars) :
    F.Compatible

end OAI.NumberTheory.BSD.C11
