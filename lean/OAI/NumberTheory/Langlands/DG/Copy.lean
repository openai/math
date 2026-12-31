module

public import OAI.NumberTheory.Langlands.DG.CurrySpec

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v

namespace Diag

variable {K : Shape} {D : DGCat}

/-- Copy with specified vertex assignment. -/
@[instance_reducible]
def withOb (f : Diag K D) (o : K.Obj → D.Obj) (e : f.ob = o) : Diag K D :=
  MCData.out (f := o) (e ▸ asData f)

theorem withOb_ob (f : Diag K D) o e : (withOb f o e).ob = o := rfl

theorem withOb_eq (f : Diag K D) o e : withOb f o e = f := by
  cases e
  rfl

end Diag

namespace Strict

variable {C : DGCat.{u}} {D : DGCat.{v}}

@[instance_reducible]
def withObj (F : Strict C D) (o : C.Obj → D.Obj) (e : F.obj = o) : Strict C D :=
  StrictData.out (f := o) (e ▸ F.asData)

theorem withObj_obj (F : Strict C D) o e : (withObj F o e).obj = o := rfl

theorem withObj_eq (F : Strict C D) o e : withObj F o e = F := by
  cases e
  rfl

end Strict
end OAI.NumberTheory.Langlands.DG
