module

public import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Conjugation of endomorphisms

`Iso.conj` is a ring equivalence. We record basic rules including
`conj_eq_iff` (intertwining) and `conj_range`. Used e.g. to assemble local
actions on a tensor object via a prescribed factorization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Iso

variable {C : Stage} {X Y Z : C.Obj}

/-- Transport endomorphisms along an isomorphism. -/
def conj (e : X ≅ₒ Y) : (X ⟶ₒ X) ≃+* (Y ⟶ₒ Y) where
  toFun g := e.hom ∘ₒ g ∘ₒ e.symm.hom
  invFun g := e.symm.hom ∘ₒ g ∘ₒ e.hom
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_mul' _ _ := by ext; simp
  map_add' _ _ := by ext; simp

lemma conj_apply (e : X ≅ₒ Y) (f : X ⟶ₒ X) :
    e.conj f = e.hom ∘ₒ f ∘ₒ e.symm.hom := rfl

lemma conj_apply_apply (e : X ≅ₒ Y) (f : X ⟶ₒ X) (y) :
    e.conj f y = e (f (e.symm y)) := rfl

lemma conj_symm_apply (e : X ≅ₒ Y) (g : Y ⟶ₒ Y) :
    e.conj.symm g = e.symm.hom ∘ₒ g ∘ₒ e.hom := rfl

lemma conj_hom (e : X ≅ₒ Y) (f : X ⟶ₒ X) :
    e.conj f ∘ₒ e.hom = e.hom ∘ₒ f := by
  ext
  simp [conj_apply_apply]

lemma conj_eq_iff {e : X ≅ₒ Y} {f : X ⟶ₒ X} {g : Y ⟶ₒ Y} :
    e.conj f = g ↔ e.hom ∘ₒ f = g ∘ₒ e.hom := by
  rw [← conj_hom, Hom.cancel_right e.surjective]

lemma symm_conj (e : X ≅ₒ Y) : e.symm.conj = e.conj.symm := by
  apply RingEquiv.ext
  intro g
  rw [conj_apply, symm_symm, conj_symm_apply]

lemma trans_conj (e : X ≅ₒ Y) (d : Y ≅ₒ Z) :
    (e.trans d).conj = e.conj.trans d.conj := by
  apply RingEquiv.ext
  intro g
  rw [RingEquiv.trans_apply, conj_apply, conj_apply, conj_apply, symm_trans]
  rfl

lemma refl_conj (X : C.Obj) : (Iso.refl X).conj = RingEquiv.refl _ := by
  apply RingEquiv.ext
  intro g
  rw [conj_apply, symm_refl]
  rfl

lemma conj_map (e : X ≅ₒ Y) (f : X ⟶ₒ X) (U : X.Cut) :
    (e.conj f).map (e.hom.map U) = e.hom.map (f.map U) := by
  rw [← Hom.comp_map, conj_hom, Hom.comp_map]

lemma conj_range (e : X ≅ₒ Y) (f : X ⟶ₒ X) :
    (e.conj f).range = e.hom.map f.range := by
  rw [conj_apply, Hom.range_comp, Hom.range_comp, range_hom, Hom.map_top]

lemma conj_ker (e : X ≅ₒ Y) (f : X ⟶ₒ X) :
    (e.conj f).ker = e.hom.map f.ker := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Hom.mem_ker, conj_apply_apply, e.symm_apply_apply]
  rw [Hom.mem_map]
  simp [e.injective.eq_iff]
  rw [← map_zero e, e.injective.eq_iff]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Iso

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

variable {C D : Stage} {F : AddFun C D}
variable {X Y : C.Obj} {x y : D.Obj}
variable {l : F.Link X x} {m : F.Link Y y}

lemma relIso.conj {e : X ≅ₒ Y} {d : x ≅ₒ y}
    (he : l.relIso m e d) {f : X ⟶ₒ X} {g : x ⟶ₒ x} (hf : l.relHom l f g) :
    m.relHom m (e.conj f) (d.conj g) := by
  have he' : l.relHom m e.hom d.hom := he
  suffices (m.map m (e.conj f)) ∘ₒ d.hom = d.conj g ∘ₒ d.hom from
    (Obj.Hom.cancel_right d.surjective).mp this
  rw [d.conj_hom, ← he', ← hf, ← map_comp, e.conj_hom, ← map_comp]

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
