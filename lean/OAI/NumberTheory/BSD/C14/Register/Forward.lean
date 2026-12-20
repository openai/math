module

public import OAI.NumberTheory.BSD.C14.Register.IsoEmbed

import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
Rank isomorphisms on dual cut lattices (`dcomapRIso` forward).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Iso

open HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

variable {C : Stage} [C.Full] {X Y Z : C.Obj} (e : X ≅ₒ Y)

def dmapRIso : RIso Y.DCut X.DCut := ⟨e.dmapIso, e.len_dmap⟩
def dcomapRIso : RIso X.DCut Y.DCut := ⟨e.dmapIso.symm, e.len_dcomap⟩

theorem dmapRIso_apply (V) : e.dmapRIso V = e.hom.dmap V := rfl
theorem dcomapRIso_apply (U) : e.dcomapRIso U = e.hom.dcomap U := rfl

theorem dmapRIso_symm : e.dmapRIso.symm = e.dcomapRIso := rfl
theorem dcomapRIso_symm : e.dcomapRIso.symm = e.dmapRIso := rfl

theorem symm_dmapRIso : e.symm.dmapRIso = e.dcomapRIso := by
  apply RIso.ext; intro U
  rw [dmapRIso_apply, dcomapRIso_apply, dcomap_eq]

theorem symm_dcomapRIso : e.symm.dcomapRIso = e.dmapRIso := by
  rw [← symm_dmapRIso, symm_symm]

theorem refl_dmapRIso (X : C.Obj) : (Iso.refl X).dmapRIso = 1 := by
  apply RIso.ext; intro U
  simp [dmapRIso_apply]

theorem refl_dcomapRIso (X : C.Obj) : (Iso.refl X).dcomapRIso = 1 := by
  rw [← symm_dmapRIso, symm_refl, refl_dmapRIso]

theorem trans_dmapRIso (g : Y ≅ₒ Z) :
    (e.trans g).dmapRIso = g.dmapRIso.trans e.dmapRIso := by
  apply RIso.ext; intro U
  rw [dmapRIso_apply, trans_hom, Hom.comp_dmap, RIso.trans_apply,
    dmapRIso_apply, dmapRIso_apply]

theorem trans_dcomapRIso (g : Y ≅ₒ Z) :
    (e.trans g).dcomapRIso = e.dcomapRIso.trans g.dcomapRIso := by
  apply RIso.ext; intro U
  rw [dcomapRIso_apply, trans_hom, Hom.comp_dcomap, RIso.trans_apply,
    dcomapRIso_apply, dcomapRIso_apply]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Iso
