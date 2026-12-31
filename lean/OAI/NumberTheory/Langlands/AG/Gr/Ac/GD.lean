module

public import OAI.NumberTheory.Langlands.AG.Gr.Basic
public import OAI.NumberTheory.Langlands.AG.GD.Basic

/-! # Action groupoid -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [CommRing k] {G H : Space k} [Gr G] [Gr H]
  {X Y : Space k}

namespace Ac

set_option backward.isDefEq.respectTransparency.types false in
def gd (a : Ac G X) : GD X where
  arr := G ×ₛ X
  src := Space.prod.snd
  tgt := a.mor
  id := {
    app x := (1,x)
    naturality _ _ := by simp [base_one] }
  inv := {
    app x := (x.1⁻¹, a.act x.1 x.2)
    naturality _ _ := by simp [base_inv,a.natural] }
  comp x y _ := (y.1 * x.1, x.2)
  map_comp _ _ _ _ := Prod.ext (base_mul ..) rfl
  src_id _ := rfl
  tgt_id _ := a.one_act _
  src_inv _ := rfl
  tgt_inv _ := a.inv_act ..
  src_comp _ _ _ := rfl
  tgt_comp x y e := (a.mul_act ..).trans (congrArg (a.act y.1) e)
  id_comp x y e := Prod.ext (mul_one _) ((a.one_act _).symm.trans e)
  comp_id _ _ _ := Prod.ext (one_mul _) rfl
  comp_inv _ _ := Prod.ext (inv_mul_cancel _) rfl
  inv_comp _ _ := Prod.ext (mul_inv_cancel _) rfl
  assoc _ _ _ _ _ := Prod.ext (mul_assoc ..).symm rfl

def gdMap (a : Ac G X) (b : Ac H Y)
    {f : X ⟶ Y} {q : G ⟶ H}
    (hq : IsHom q) (hf : a.Equivariant (b.along hq) f) :
    a.gd.Map b.gd f where
  arr := Space.prod.map q f
  src _ := rfl
  tgt x := (hf x.1 x.2).symm
  comp _ _ _ := Prod.ext (hq.mul ..) rfl

def Equivariant.gdMap {a : Ac G X} {b : Ac G Y} {f : X ⟶ Y}
    (hf : a.Equivariant b f) : a.gd.Map b.gd f :=
  a.gdMap b (.id G) hf

end Ac
end OAI.NumberTheory.Langlands.AG.Gr
