module

public import OAI.NumberTheory.Langlands.Derived.Presentation
import OAI.NumberTheory.Langlands.ConcreteBasic

/-! Effaceability. Finite amplitude. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Derived

open CategoryTheory Limits
open scoped Ac ZeroObject

variable {A : Ac.{0}} {C : TriCat.{0}}

variable {i : A ⥤ C} {X Y Z : C}

lemma Orth.zero (h : IsZero X) : Orth i X := fun _ f => h.eq_of_tgt f 0

lemma Orth.ext (e : C.ext X Y Z) (x : Orth i X) (z : Orth i Z) : Orth i Y :=
  fun T => e.right (x T) (z T)

lemma shift_zero_obj (n) : IsZero (C.shift 0 n) := by
  refine TriCat.shift_ind (p := fun n => IsZero (C.shift 0 n)) ?_
    (fun n => (C.susp_shift _ n).isZero_iff.symm) n
  rw [C.shift_zero]
  exact isZero_zero C

lemma Complexes.low (h : Complexes i) (X : C) :
    ∃ m, ∀ n ≤ m, Orth i (C.shift X n) := by
  refine h.generates (fun X => ∃ m, ∀ n ≤ m, Orth i (C.shift X n)) ?_
    (fun X => ⟨-1, fun n hn => h.orth X (by omega)⟩) X
  constructor
  · exact ⟨0, fun _ _ => Orth.zero (shift_zero_obj _)⟩
  · rintro X Y Z e ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨min a b, fun n hn =>
      Orth.ext ((e.shift n).rot' (C.susp_shift' Z n)) (hb _ (by omega)) (ha _ (by omega))⟩
  · rintro X Y Z e ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨min a b, fun n hn => Orth.ext (e.shift n) (ha _ (by omega)) (hb _ (by omega))⟩
  · rintro X Y Z e ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨min a b - 1, fun n hn =>
      Orth.ext ((e.shift n).rot (C.susp_shift X n)) (hb _ (by omega)) (ha _ (by omega))⟩

variable [Abel A]

lemma Orth.eff (x : Orth i X) : Eff i X :=
  fun T f => ⟨T, aid T, (fun x => ⟨x, by simp⟩), by rw [x T f, comp_zero]⟩

lemma Eff.ext (e : C.ext X Y Z) (x : Eff i X) (z : Eff i Z) : Eff i Y := by
  obtain ⟨a, b, t⟩ := e
  intro T f
  obtain ⟨U, p, hp, h⟩ := z T (f ≫ b)
  rw [← Category.assoc] at h
  obtain ⟨g, hg⟩ := t.lift h
  obtain ⟨V, q, hq, h⟩ := x U g
  refine ⟨V, q ≫ₐ p, hq.seq hp, ?_⟩
  rw [arr_seq, Category.assoc, ← hg, ← Category.assoc, h, zero_comp]

lemma Eff.retract (e : Retract X Y) (y : Eff i Y) : Eff i X := by
  intro T f
  obtain ⟨U, p, hp, h⟩ := y T (f ≫ e.i)
  exact ⟨U, p, hp, by simpa using (congrArg (· ≫ e.r) h)⟩

lemma Eff.iso (x : Eff i X) (e : X ≅ Y) : Eff i Y :=
  Eff.retract ⟨e.inv, e.hom, e.inv_hom_id⟩ x

theorem Complexes.thick (h : Complexes i) :
    C.Thick (fun X => ∀ n, Eff i (C.shift X n)) where
  zero n := (Orth.zero (shift_zero_obj n)).eff
  left {_ _ Z} e y z n := Eff.ext ((e.shift n).rot' (C.susp_shift' Z n)) (z _) (y _)
  mid e x z n := Eff.ext (e.shift n) (x _) (z _)
  right {X _ _} e x y n := Eff.ext ((e.shift n).rot (C.susp_shift X n)) (y _) (x _)
  retract r y n := Eff.retract (h.retract n r).some (y n)

end OAI.NumberTheory.Langlands.Derived
