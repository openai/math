module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tower
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp

/-!
# Composition, linearity, and unit object endomorphisms
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

variable {C D E : Sheet}
variable {K L : Type*} [Field K] [Field L]

namespace Map

variable (F : C.Map D) [C.Linear K] [D.Linear K] [F.Linear K]

theorem arr_scaT [F.Total] (X : C.Ob) (a : K) :
    F.arr (X.sca a) = (F.ob X).sca a := F.arr_sca (by wt) a

theorem arr_smulT [F.Total] (a : K) (f : C.Arr) :
    F.arr (a • f) = a • F.arr f := F.arr_smul a (by wt) (by wt)

theorem arr_sca_one [C.Tensor] [D.Tensor] [F.Sym] [F.StrictMul] (a : K) :
    F.arr ((1 : C.Ob).sca a) = (1 : D.Ob).sca a := by
  rwₒ [arr_sca, ob_one]

end Map

variable [C.Tensor] [D.Tensor] [E.Tensor]

theorem Tower.of_unit [Algebra K L]
    [C.Linear K] [C.Linear L] [C.Compatible K] [C.Compatible L]
    (h : ∀ a : K, (1 : C.Ob).sca (algebraMap K L a) = (1 : C.Ob).sca a) :
    C.Tower K L where
  sca X a := by rw [X.sca_eq, h, ← X.sca_eq]

namespace Map

variable (G : D.Map E) (F : C.Map D) [F.Sym] [G.Sym]

theorem mapUnit_arr_comp (a : C.UnitEnd) :
    (F.mapUnit a).arr ⊚ F.unit = F.unit ⊚ F.arr a.arr :=
  Link.arr_iso 1 1 a.on.src

theorem mapUnit_comp (a : C.UnitEnd) :
    (G.comp F).mapUnit a = G.mapUnit (F.mapUnit a) := by
  have d := (G.comp F).dom_one
  have : G.Dom (F.ob 1) := d.2
  apply Hom.ext
  rwₒ [arr_mapUnit]
  apply Link.arr_eq _ _ (by wt) (by wt)
  rwₒ [Link.iso_one, comp_unit, ← comp_assoc, mapUnit_arr_comp, comp_assoc,
    ← G.arr_comp, F.mapUnit_arr_comp, G.arr_comp, comp_arr, comp_assoc]

theorem arr_mapUnit_strict [F.StrictMul] (a : C.UnitEnd) :
    (F.mapUnit a).arr = F.arr a.arr := by
  have h := F.mapUnit_arr_comp a
  rwₒ [unit_eq_one, comp_one, one_comp] at h
  exact h

variable [C.Linear K] [D.Linear K] [E.Linear K]
  [C.Compatible K] [D.Compatible K] [E.Compatible K]

theorem linear_comp_iff_left [F.Linear K] :
    (G.comp F).Linear K ↔ G.Linear K := by
  rw [linear_iff_unit, linear_iff_unit]
  simp_rw [mapUnit_comp, (F.linear_iff_unit (K := K)).mp (by infer_instance)]

theorem linear_iff_unit_strict [F.StrictMul] :
    F.Linear K ↔ ∀ a : K, F.arr ((1 : C.Ob).sca a) = (1 : D.Ob).sca a := by
  rw [linear_iff_unit]
  exact forall_congr' fun a => by
    constructor
    · intro h
      simpa only [arr_mapUnit_strict, Hom.arr_algebraMap] using congrArg Hom.arr h
    · intro h
      exact Hom.ext (by rw [arr_mapUnit_strict]; exact h)

end Map
end OAI.NumberTheory.BSD.RADCOM.Sheet
