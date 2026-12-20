module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Catalytic
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
import OAI.NumberTheory.BSD.RADCOM.MRP.CatalyticUP
import OAI.NumberTheory.BSD.RADCOM.MRP.CatalyticMap
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
variable {W V D : Coh} [W.Strict] [V.Strict] [W.Scaled]

public theorem Ultra.catalytic (L : Ultra U (fun _ => V) D) (F : W.Map V) :
    D.G.Catalytic := by
  apply L.g.catalytic
  apply UP.catalytic
  obtain ⟨A, _, _, _, _, h, _⟩ := Scaled.exists_scale (W := W) (1/2) (by norm_num)
  refine ⟨(UP.diag U V.G).ob (F.g.ob (W.η.ob A)), ?_⟩
  rw [Sheet.Map.rk_ob, F.rk, ← Coh.r, h]
  · norm_num
  · exact Sheet.Map.dom_all _ _

end OAI.NumberTheory.BSD.RADCOM.Coh
