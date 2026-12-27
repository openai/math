module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Linear
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo

/-! # Iterates of square relations -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
variable {C D : Type*} [Category* C] [Category* D] {X Y : C}

namespace BSD.SharedCat.Adic

lemma map_iter (F : C ⥤ D) (f : X ⟶ X) (n : ℕ) :
    F.map (iter f n) = iter (F.map f) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iter_succ, iter_succ, F.map_comp, ih]

lemma iter_app {J : Type*} [Category* J] {G : J ⥤ C}
    (f : G ⟶ G) (n : ℕ) (j : J) :
    (iter f n).app j = iter (f.app j) n :=
  map_iter ((evaluation J C).obj j) f n

@[reassoc]
lemma iter_sq {f : X ⟶ X} {g : Y ⟶ Y} {i : X ⟶ Y}
    (sq : f ≫ i = i ≫ g) (n : ℕ) :
    iter f n ≫ i = i ≫ iter g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iter_succ, iter_succ, assoc, sq, ← assoc, ih, assoc]

end BSD.SharedCat.Adic

namespace CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject

variable [Abelian C] {f : X ⟶ X} {s : Subobject X}
open BSD.SharedCat.Adic

lemma MapsTo.iter (h : MapsTo f s s) (n : ℕ) :
    MapsTo (iter f n) s s := by
  induction n with
  | zero => rw [iter_zero]; exact MapsTo.id s
  | succ n ih => rw [iter_succ]; exact ih.comp h

end CategoryTheory.Subobject

namespace BSD.SharedCat.Adic
open Subobject Preadditive

variable [Abelian C] {f : X ⟶ X} {s : Subobject X}

lemma maps_iter_sub_iter {g : X ⟶ X} {t : Subobject X}
    (hf : MapsTo f s s) (hg : MapsTo g t t) (h : MapsTo (f - g) s t) (n : ℕ) :
    MapsTo (iter f n - iter g n) s t := by
  induction n with
  | zero => simpa only [iter_zero, sub_self] using MapsTo.zero s t
  | succ n ih =>
    have e := ((hf.iter n).comp h).add (ih.comp hg)
    rw [comp_sub, sub_comp, sub_add_sub_cancel, ← iter_succ, ← iter_succ] at e
    exact e

lemma maps_iter_sub_shift (hf : MapsTo f s s) (p n : ℕ) :
    MapsTo (iter f n - iter (f - p • 𝟙 X) n) s (s.push (p • 𝟙 X)) := by
  refine maps_iter_sub_iter hf (.sub ?_ ((MapsTo.id _).nsmul _)) ?_ n
  · exact hf.sq_push (by rw [comp_nsmul, nsmul_comp, id_comp, comp_id])
  · rw [sub_sub_cancel]
    exact MapsTo.push ..

end BSD.SharedCat.Adic

end OAI.NumberTheory.BirchSwinnertonDyer
