module
public import OAI.NumberTheory.BirchSwinnertonDyer.Unary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.ProlongProof.ProlongProof


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C] [Preadditive C]
variable {P W : Type*}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
  {o : W}
  {V : P ⥤ C}

theorem Binary.exists_arced (h : Binary o V) (z : Zoom P o) :
    ∃ F : Arc P ⥤ C, Arced o F ∧ Calibrated z F ∧ secs P ⋙ F = V :=
  ProlongProof.exists_arced h z

namespace Binary
variable (h : Binary o V) (z : Zoom P o)

/-- The extension to full slots and obstructions, with objects specified
by `z`. -/
def prolong : Arc P ⥤ C :=
  (h.exists_arced z).choose.resetObj (fun x => V.obj (z.rep x)) fun x =>
    ((h.exists_arced z).choose_spec.2.1.obj_rep x).trans
      (Functor.congr_obj (h.exists_arced z).choose_spec.2.2 (z.rep x))

theorem prolong_obj (x : Arc P) : (h.prolong z).obj x = V.obj (z.rep x) := rfl

theorem prolong_arced : Arced o (h.prolong z) := by
  rw [prolong, Functor.resetObj_eq]
  exact (h.exists_arced z).choose_spec.1

theorem prolong_calibrated : Calibrated z (h.prolong z) := by
  rw [prolong, Functor.resetObj_eq]
  exact (h.exists_arced z).choose_spec.2.1

theorem prolong_secs : secs P ⋙ h.prolong z = V := by
  rw [prolong, Functor.resetObj_eq]
  exact (h.exists_arced z).choose_spec.2.2

theorem prolong_go {a b : P} (f : a ≤ b) : (h.prolong z).go (secLE f) = V.go f := by
  have hh : (h.prolong z).go (secLE f) ≫ 𝟙 _ = 𝟙 _ ≫ V.go f :=
    Functor.congr_go (h.prolong_secs z) f
  rw [Category.comp_id, Category.id_comp] at hh
  exact hh

end Binary

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
