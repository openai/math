module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep.Unit

/-! # Base sheet's lamp is the unit -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Raw.Sheet

open P4 Log

variable (C : Context)

/-- Canonical identification by unit relabelling. -/
def flame : (base C).lamp ≅ Raw.unit C.R.A :=
  C.R.rectW.mapIso (eqToIso base_rect) ≪≫ C.R.rep.unit.symm

@[instance_reducible]
def wick_unique : Unique (base C).lamp.shape := by
  change Unique (C.R.rectW.obj (base C).rect).shape
  rw [base_rect]
  exact inferInstanceAs (Unique (P2.Box.base : C.R.Rect).Index)

def wick : (base C).lamp.shape := (wick_unique C).default

lemma wick_eq (i : (base C).lamp.shape) : i = wick C := (wick_unique C).uniq i

lemma lamp_proj : ∀ i j, (base C).lamp.proj i j = 1 := by
  change ∀ i j, (C.R.rectW.obj (base C).rect).proj i j = 1
  rw [base_rect]
  exact C.R.rep.entry_base

private lemma entry {D : C.R.Rect} (h : D = P2.Box.base) :
    let e := C.R.rectW.mapIso (eqToIso h) ≪≫ C.R.rep.unit.symm
    (∀ i j, e.hom.matrix i j = 1) ∧ ∀ i j, e.inv.matrix i j = 1 := by
  subst D
  simpa using! And.intro C.R.rep.unit_inv_entry C.R.rep.unit_hom_entry

lemma flame_hom (i j) : (flame C).hom.matrix i j = 1 :=
  (entry C base_rect).1 i j

lemma flame_inv (i j) : (flame C).inv.matrix i j = 1 :=
  (entry C base_rect).2 i j

lemma flame_hom_over (S : Subring C.R.A) : (flame C).hom.over S :=
  fun i j => by rw [flame_hom]; exact S.one_mem

lemma flame_inv_over (S : Subring C.R.A) : (flame C).inv.over S :=
  fun i j => by rw [flame_inv]; exact S.one_mem

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
