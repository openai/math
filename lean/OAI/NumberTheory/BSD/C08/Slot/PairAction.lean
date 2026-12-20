module

public import OAI.NumberTheory.BSD.C08.Slot.JointDefs
public import OAI.NumberTheory.BSD.C08.Slot.Action
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
# Actions at apart slots

Slot actions on endomorphisms and cuts satisfy binary formulas: on a tensor
of two factors, the action is through the two factors independently. In
particular, for apart slots, endomorphisms commute and cuts are stable by
endomorphisms in the other slot.
-/

public section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot
open Obj HeckeWeil.AR

variable {C : Stage} [C.Tensor] [C.TensorVol] [C.Strict] {A X Y : C.Obj}

lemma end_tens (p : Slot (X ⊗ₒ Y) A) (f : X ⟶ₒ X) (g : Y ⟶ₒ Y) :
    p.end (f ⊗ₕ g) = (p.comp (left X Y)).end f * (p.comp (right X Y)).end g := by
  rw [comp_end, left_end, comp_end, right_end, ← map_mul]
  exact congrArg p.end (Hom.tens_gf f g)

lemma cut_tens [C.TensorFlat] (p : Slot (X ⊗ₒ Y) A) (U : X.Cut) (V : Y.Cut) :
    p.cut (U ⊗ₛ V) = (p.comp (left X Y)).cut U ⊓ (p.comp (right X Y)).cut V := by
  rw [Cut.tens_eq_inf, cut_inf, comp_cut, comp_cut, left_cut, right_cut]

lemma cut_cross (p : Slot (X ⊗ₒ Y) A) (U : X.Cut) (V : Y.Cut) :
    p.cut (U.cross V) = (p.comp (left X Y)).cut U ⊔ (p.comp (right X Y)).cut V := by
  rw [Cut.cross, cut_sup, comp_cut, comp_cut, left_cut, right_cut]

variable {p : Slot X A} {q : Slot Y A}

lemma Apart.commute (h : p.Apart q) (f : X ⟶ₒ X) (g : Y ⟶ₒ Y) :
    Commute (p.end f) (q.end g) := by
  obtain ⟨_, rfl, rfl⟩ := h
  rw [comp_end, comp_end, left_end, right_end]
  apply Commute.map
  exact (Hom.tens_gf f g).symm.trans (Hom.tens_fg f g)

lemma Apart.stable (h : p.Apart q) (f : X ⟶ₒ X) (V : Y.Cut) :
    (p.end f).Stable (q.cut V) := by
  obtain ⟨_, rfl, rfl⟩ := h
  rw [comp_end, comp_cut, left_end, right_cut, Hom.Stable, ← cut_map, Hom.map_tens, Hom.id_map]
  exact cut_mono _ (Cut.tens_mono le_top le_rfl)

@[simp] lemma pair_end_tens (h : p.Apart q) (f : X ⟶ₒ X) (g : Y ⟶ₒ Y) :
    (p.pair q h).end (f ⊗ₕ g) = p.end f * q.end g := by
  rw [end_tens, pair_comp_left, pair_comp_right]

@[simp] lemma pair_cut_tens [C.TensorFlat] (h : p.Apart q) (U : X.Cut) (V : Y.Cut) :
    (p.pair q h).cut (U ⊗ₛ V) = p.cut U ⊓ q.cut V := by
  rw [cut_tens, pair_comp_left, pair_comp_right]

@[simp] lemma pair_cut_cross (h : p.Apart q) (U : X.Cut) (V : Y.Cut) :
    (p.pair q h).cut (U.cross V) = p.cut U ⊔ q.cut V := by
  rw [cut_cross, pair_comp_left, pair_comp_right]

lemma Apart.map_inf [C.TensorFlat] (h : p.Apart q) (f : X ⟶ₒ X) (U : X.Cut) (V : Y.Cut) :
    (p.end f).map (p.cut U ⊓ q.cut V) = p.cut (f.map U) ⊓ q.cut V := by
  obtain ⟨r, rfl, rfl⟩ := h
  rw [← cut_tens, ← cut_tens, comp_end, left_end, ← cut_map, Hom.map_tens, Hom.id_map]

lemma Apart.len_inf [C.TensorFlat] (h : p.Apart q) (U : X.Cut) (V : Y.Cut) :
    len (p.cut U ⊓ q.cut V) * X.vol = len U * len (q.cut V) := by
  obtain ⟨r, rfl, rfl⟩ := h
  rw [← cut_tens, comp_cut, right_cut, len_cut, len_cut, Cut.len_tens, Cut.len_tens, len_top]
  ac_rfl

variable {ι : Type*} {Z : ι → C.Obj} {s : ∀ i, Slot (Z i) A}

lemma Joint.commute (h : Joint s) {i j : ι} (hne : i ≠ j) (f : Z i ⟶ₒ Z i) (g : Z j ⟶ₒ Z j) :
    Commute ((s i).end f) ((s j).end g) :=
  (h.apart hne).commute f g

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
