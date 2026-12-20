module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp

/-!
# Precomposing a symmetric sheet map with a tensor strict sheet map
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map


open Sheet.Arr Ob
variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable (G : D.Map E) (F : C.Map D)
variable [F.Sym] [F.StrictMul] [G.Sym]

theorem comp_unit_strict :
    (G.comp F).unit = G.unit := by
  rwₒ [comp_unit,unit_eq_one F,← id_one,arr_id,comp_id]

theorem comp_split_strict {X Y} (hx : (G.comp F).Dom X) (hy : (G.comp F).Dom Y) :
    (G.comp F).split X Y = G.split (F.ob X) (F.ob Y) := by
  rwₒ [comp_split,F.split_id,arr_id,comp_id]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
