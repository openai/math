module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Geometry

/-! # From ponds to the fixed-window recurrence -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open CategoryTheory P3.Stars Rope

variable {P : Config} {a b : Test P} {j r k : ℕ} {w : Window}

lemma Rope.Test.Direct.cover (h : a.Direct b j) (eq : w = P.F) :
    a.Cover b j a.center w :=
  .center_of h.toGraft (eq.trans h.win.symm).le

lemma Rope.Test.Branch.cover (h : a.Branch b j r k) (eq : w = P.F) :
    a.Cover b j r w := by
  subst w
  refine .leaf_of h.toGraft h.attach ?_
  have hj : b.Leaf j := by
    change j ∈ b.face ∧ j ≠ b.center
    rw [h.face, h.center]
    exact ⟨Finset.mem_insert_self .., Ne.symm (ne_of_mem_of_not_mem a.mem h.fresh)⟩
  have ne := Ne.symm (ne_of_mem_of_not_mem h.attach.1 h.fresh)
  rw [← h.wind h.attach, h.shape _ (h.restrict.leaf h.attach), _root_.ite_eq_left rfl, h.shape _ hj, _root_.ite_eq_right ne]
  exact fun _ _ => P.cover_branch k


namespace Pond
variable {M : Type} {W : M → Window} {C : Type*} [Category* C]
variable (X : Pond (short P) W C) (m : M) (hw : W m = P.F)

/-- System for the fixed-window recurrence. -/
@[instance_reducible] def rope : Sys P C where
  toSlice := X.toSlice
  direct h := X.remove m (h.cover hw)
  branch h := X.remove m (h.cover hw)

def ropeStep : Rope.Step P a b → Pond.Step (short P) W a b
  | .arr h => .arr h
  | .cut s h => .cut s h
  | .inv s h => .inv s h
  | .direct _ h => .remove m _ _ (h.cover hw)
  | .branch _ _ _ h => .remove m _ _ (h.cover hw)

lemma rope_step (e : Rope.Step P a b) :
    (X.rope m hw).step e = X.step (ropeStep m hw e) := by cases e <;> rfl

variable {X}

/-- Adjust the attachment coordinate of a removal. -/
lemma remove_congr {ι : Type} [DecidableEq ι] {p : Aster ι Unit → Prop}
    (Y : Pond p W C) (n : M) {u v : Slice.Test p} {j r s}
    {h : u.Cover v j r (W n)} {h' : u.Cover v j s (W n)} (eq : r = s) :
    Y.remove n h = Y.remove n h' := by subst s; rfl


lemma Laws.rope [Preadditive C] (L : X.Laws) :
    (X.rope m hw).Laws where
  toLaws := L.toLaws
  section_direct h := L.section_remove m (h.cover hw)
  direct_arr {a b a' b'} {j} h h' f g hc := by
    have hv : a'.Cover b' j a.center (W m) := hc.symm ▸ h'.cover hw
    exact (L.remove_arr m (h.cover hw) hv f g).trans
      (congrArg (_ ≫ ·) (X.remove_congr m (h' := h'.cover hw) hc))
  direct_cut h _ hs := L.remove_cut m (h.cover hw) hs
  direct_comm {a b c d} {j k} h h' f f' := by
    have hj : c.Cover d j a.center (W m) := f.center ▸ h'.cover hw
    have hk : b.Cover d k a.center (W m) := h.center ▸ f'.cover hw
    have eqn := L.remove_comm m m (h.cover hw) hj (f.cover hw) hk
    rw [← X.remove_congr m (h := h'.cover hw) (h' := hj) f.center,
        ← X.remove_congr m (h := f'.cover hw) (h' := hk) h.center] at eqn
    exact eqn
  branch_cut h _ hs := L.remove_cut m (h.cover hw) hs
  arr_branch {a b u v w} {j r k} h f g gr _ center h' sh _ := by
    subst r
    let hc := h'.cover hw
    have hv : u.Cover v j u.center (W m) := .center_of gr
      ((hc.atCenter rfl).trans (sh.wind ((sh.leaf_iff j).mpr hc.leaf)))
    have eqn := L.remove_arr m hv hc le_rfl sh.le
    rw [L.arr_refl, Category.comp_id] at eqn
    dsimp only [Pond.rope]
    rw [← L.remove_arr m hv (h.cover hw) f g, eqn, Category.assoc]

@[instance_reducible] def Hom.rope {Y : Pond (short P) W C} (f : X ⟶ Y) :
    X.rope m hw ⟶ Y.rope m hw where
  app := f.app
  naturality e := by
    rw [rope_step, rope_step]
    exact f.naturality _

lemma map_rope {D : Type*} [Category* D] (F : C ⥤ D) :
    (X.rope m hw).map F = (X.map F).rope m hw := rfl

end Pond
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
