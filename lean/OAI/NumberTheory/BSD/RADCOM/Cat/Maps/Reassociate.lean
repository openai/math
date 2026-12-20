module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp

/-!
# Reassociating composites

Object, arrow and cut actions of composites are definitionally the
same regardless of parenthesization and insertion of inclusions.
To turn a transformation between some composites into a transformation
between differently parenthesized ones, reuse its components (and
typing), and reuse naturality by supplying domain proofs explicitly,
e.g. `η.natural' f (by wt) (by wt)` at f with domain hypotheses.
Likewise for most properties. For monoidality, use first the
equations below to adjust the split/unit expressions. Note `wt` can
see the domain equivalence more easily left-to-right: use a hypothesis
`((H.comp G).comp F).Dom X` rather than the converse if possible.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Ob Arr

variable {A B C D : Sheet}

theorem assoc_dom (H : C.Map D) (G : B.Map C) (F : A.Map B) (X) :
    ((H.comp G).comp F).Dom X ↔ (H.comp (G.comp F)).Dom X := and_assoc.symm

variable [A.Tensor] [B.Tensor] [C.Tensor] [D.Tensor]

section
variable (H : C.Map D) (G : B.Map C) (F : A.Map B) [H.Sym] [G.Sym] [F.Sym]

theorem assoc_unit :
    ((H.comp G).comp F).unit = (H.comp (G.comp F)).unit := by
  have := ((H.comp G).comp F).dom_one
  have := (H.comp G).dom_one
  rwₒ [comp_unit, comp_unit, comp_arr, comp_unit, comp_unit,
    comp_assoc, H.arr_comp]

theorem assoc_split {X Y} (d : ((H.comp G).comp F).Dom X) (e : ((H.comp G).comp F).Dom Y) :
    ((H.comp G).comp F).split X Y = (H.comp (G.comp F)).split X Y := by
  have := ((H.comp G).comp F).dom_mul d e
  have : (H.comp G).Dom (F.ob X * F.ob Y) := (H.comp G).dom_mul (by wt) (by wt)
  rwₒ [comp_split, comp_split, comp_arr, comp_split, comp_split,
    comp_assoc, H.arr_comp, comp_ob, comp_ob]
end

section
variable (P : C.Ob → Prop) [AdditiveDomain P] [TensorDomain P]

section
variable (F : B.Map C) [F.Sym]

theorem inclusion_comp_unit :
    ((inclusion P).comp F).unit = F.unit := by
  rwₒ [comp_unit, inclusion_unit, inclusion_arr, ← id_one, id_comp]

theorem inclusion_comp_split (X Y) :
    ((inclusion P).comp F).split X Y = F.split X Y := by
  rwₒ [comp_split, inclusion_split, inclusion_arr, id_comp]

end

variable (G : C.Map D) [G.Sym]

theorem comp_inclusion_unit :
    (G.comp (inclusion P)).unit = G.unit := by
  rwₒ [comp_unit, inclusion_unit, ← id_one, arr_id, comp_id]

theorem comp_inclusion_split {X Y} (d : G.Dom X) (e : G.Dom Y) :
    (G.comp (inclusion P)).split X Y = G.split X Y := by
  rwₒ [comp_split, inclusion_split, arr_id, inclusion_ob, inclusion_ob, comp_id]
end

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
