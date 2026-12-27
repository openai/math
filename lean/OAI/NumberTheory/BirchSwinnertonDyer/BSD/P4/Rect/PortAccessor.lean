module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PortImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.PortAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.PortAPI

/-!
# Identifying the lightweight port with its implementation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars


open SharedCat Category
attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

universe v
variable {p : Cfg} [fl : Flooring p] {C D D' : Type*}
  [Category.{v} C] [Category.{v} D] [Category.{v} D']
  [Abelian C] [Abelian D] [Abelian D']
  {X : Raw p C} {Y : Raw p D} {Z : Raw p D'}
  {x : Valid X} {y : Valid Y} {z : Valid Z}

lemma Valid.impl_eq (x : Valid X) : x.vImpl = x.V := by
  rfl

lemma Between.impl_commutes (f : Between x y) (i) :
    f.t.pip.map ((eqToHom x.impl_eq).app i) ≫ (x.vmap y f.t f.link).app i =
      f.vImpl.app i ≫ (eqToHom y.impl_eq).app i := by
  change f.t.pip.map (𝟙 (x.vImpl.obj i)) ≫ f.vImpl.app i = f.vImpl.app i ≫ 𝟙 _; rw [f.t.pip.map_id, id_comp, comp_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
