module

public import OAI.NumberTheory.BSD.C08.Slot.Core
public import OAI.NumberTheory.BSD.Cat.TensorRightComm
import OAI.NumberTheory.BSD.C08.Slot.Pair
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.IsoCut

/-!
# Spectator naturality of cylinders

Useful when a slot extends a section by a disjoint factor.
The right-hand factor of the source remains available for spectators.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot
open Obj

variable {C : Stage} [C.Tensor] {X S Y E F : C.Obj}

/-- Backing of a cylinder with spectator on the right. -/
def whiskerFac (e : X ⊗ₒ S ≅ₒ Y) (E : C.Obj) :
    (X ⊗ₒ E) ⊗ₒ S ≅ₒ Y ⊗ₒ E :=
  ((rightComm X S E).symm).trans (e.tens (.refl E))

theorem whiskerFac_relHom (e : X ⊗ₒ S ≅ₒ Y) (f : E ⟶ₒ F) :
    (facLink (whiskerFac e E)).relHom (facLink (whiskerFac e F))
      (X.id ⊗ₕ f) (Y.id ⊗ₕ f) := by
  apply (AddFun.Link.relHom_iff_sq ..).mpr
  have h := (rightComm_sq X.id S.id f).vinv
  rw [id_tens_id] at h
  exact h.vert ((Sq.hid e.hom).tens (Sq.vid f))

section
variable [Core C]

theorem tens_of_id (e : X ⊗ₒ S ≅ₒ Y) (E : C.Obj) :
    (of e).tens (id E) = of (whiskerFac e E) := by
  unfold whiskerFac
  rw [rightComm_symm, ← iso_comp_left e, ← iso_comp_left]
  apply ext_lr <;> simp [rightComm]

variable [C.TensorVol] [C.Strict]

theorem cut_tens_map (p : Slot X Y) (f : E ⟶ₒ F) (U : (X ⊗ₒ E).Cut) :
    (p.tens (.id F)).cut ((X.id ⊗ₕ f).map U) =
      (Y.id ⊗ₕ f).map ((p.tens (.id E)).cut U) := by
  obtain ⟨S, e, rfl⟩ := p.rep
  rw [tens_of_id, tens_of_id, of_cut_facLink, of_cut_facLink]
  exact (whiskerFac_relHom e f).map rfl

theorem cut_tens_comap [C.TensorFlat] (p : Slot X Y) (f : E ⟶ₒ F) (U : (X ⊗ₒ F).Cut) :
    (p.tens (.id E)).cut ((X.id ⊗ₕ f).comap U) =
      (Y.id ⊗ₕ f).comap ((p.tens (.id F)).cut U) := by
  obtain ⟨S, e, rfl⟩ := p.rep
  rw [tens_of_id, tens_of_id, of_cut_facLink, of_cut_facLink]
  exact (whiskerFac_relHom e f).comap rfl

end

variable {X' Y' S' : C.Obj}

/-- A compatibility condition between two slots and a pair of (vertical)
maps: taking cylinders commutes with image and preimage.

This should not be expected simply from the condition `Slot.Square`:
we use it when a literal backing spectator is itself unchanged,
and the maps are related accordingly. -/
structure Vertical (p : Slot X Y) (p' : Slot X' Y') (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') : Prop where
  map (U : X.Cut) : p'.cut (f.map U) = g.map (p.cut U)
  comap (U : X'.Cut) : p.cut (f.comap U) = g.comap (p'.cut U)

variable [C.TensorVol] [C.Strict]

theorem Vertical.comp {p : Slot X Y} {p' : Slot X' Y'} {q : Slot Y S} {q' : Slot Y' S'}
    {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} {h : S ⟶ₒ S'}
    (hq : q.Vertical q' g h) (hp : p.Vertical p' f g) :
    (q.comp p).Vertical (q'.comp p') f h where
  map U := by rw [comp_cut, hp.map, hq.map, comp_cut]
  comap U := by rw [comp_cut, hp.comap, hq.comap, comp_cut]

theorem vertical_iso {i : X ≅ₒ Y} {j : X' ≅ₒ Y'} {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}
    (s : Sq i.hom j.hom f g) : (iso i).Vertical (iso j) f g where
  map U := by rw [iso_cut, iso_cut, s.w_map]
  comap U := by rw [iso_cut, iso_cut, s.w_map_comap]

theorem vertical_assoc (X S : C.Obj) (f : E ⟶ₒ F) :
    (iso (assoc X S E)).Vertical (iso (assoc X S F))
      ((X ⊗ₒ S).id ⊗ₕ f) (X.id ⊗ₕ S.id ⊗ₕ f) :=
  vertical_iso (by rw [← id_tens_id]; exact assoc_sq ..)

theorem vertical_assoc_symm (X S : C.Obj) (f : E ⟶ₒ F) :
    (iso (assoc X S E).symm).Vertical (iso (assoc X S F).symm)
      (X.id ⊗ₕ S.id ⊗ₕ f) ((X ⊗ₒ S).id ⊗ₕ f) :=
  vertical_iso (by rw [← id_tens_id]; exact (assoc_sq ..).vinv)

variable [C.TensorFlat] [Core C]

theorem vertical_tens (p : Slot X Y) (f : E ⟶ₒ F) :
    (p.tens (.id E)).Vertical (p.tens (.id F)) (X.id ⊗ₕ f) (Y.id ⊗ₕ f) :=
  ⟨cut_tens_map p f, cut_tens_comap p f⟩

theorem vertical_tens_right (p : Slot X Y) (S : C.Obj) (f : E ⟶ₒ F) :
    (p.tens (right S E)).Vertical (p.tens (right S F))
      (X.id ⊗ₕ f) (Y.id ⊗ₕ S.id ⊗ₕ f) := by
  have h (W : C.Obj) : p.tens (right S W) =
      (iso (assoc Y S W)).comp (((left Y S).comp p).tens (.id W)) := by
    apply ext_lr <;> simp
  rw [h, h]
  exact (vertical_assoc Y S f).comp (vertical_tens _ f)

theorem vertical_tens_tens (p : Slot X Y) (q : Slot S S') (f : E ⟶ₒ F) :
    (p.tens (q.tens (.id E))).Vertical (p.tens (q.tens (.id F)))
      (X.id ⊗ₕ S.id ⊗ₕ f) (Y.id ⊗ₕ S'.id ⊗ₕ f) := by
  have h (W : C.Obj) : p.tens (q.tens (.id W)) =
      (iso (assoc Y S' W)).comp
        (((p.tens q).tens (.id W)).comp (iso (assoc X S W).symm)) := by
    apply ext_lr
    · simp
    · apply ext_lr <;> simp
  rw [h, h]
  exact (vertical_assoc Y S' f).comp ((vertical_tens _ f).comp (vertical_assoc_symm X S f))

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
