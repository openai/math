module
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Link

/-!
# Transporting wire evaluations along an exact functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.PP

open OAI.NumberTheory.HeckeWeil.AR Sheet

set_option autoImplicit false

variable {Q : Shape} {C D : Sheet} {X Y Z : Tree Q}

namespace Rep
variable {a b c : Rep Q C} {m n : Q.Lane → C.Arr}

/-- Use `a.links F X` to compare this representation with the mapped one. -/
def links (a : Rep Q C) (F : C.Map D) [F.Total] : Tree Q → F.Link
  | .leaf x => F.link (a.ob x)
  | .plus X Y => links a F X ⊞ links a F Y

variable (F : C.Map D) [F.Total]

@[simp] theorem links_src (a : Rep Q C) (X) :
    (a.links F X).src = a.obj X := by
  induction X <;> simp [links, *]

@[simp] theorem links_tgt (a : Rep Q C) (X) :
    (a.links F X).tgt = (a.map F).obj X := by
  induction X <;> simp [links, *]

open Map.Link in
theorem Valid.links_arr (ha : a.Valid) (w : Wire X Y) :
    (a.links F X).arr (a.links F Y) (a.eval w) = (a.map F).eval w := by
  have on {X Y : Tree Q} (w : Wire X Y) :
      a.eval w :ₒ (a.links F X).src ⟶ (a.links F Y).src := by
    rw [links_src, links_src]
    apply ha.eval
  induction w with
  | edge p => simpa [links] using F.link_arr (ha p) (by simp) (by simp)
  | neg _ ih => rw [Rep.eval, Rep.eval, arr_neg _ _ (on _), ih]
  | add _ _ ih jh => rw [Rep.eval, Rep.eval, arr_add _ _ (on _) (on _), ih, jh]
  | comp _ _ ih jh => rw [Rep.eval, Rep.eval, arr_comp _ _ _ (on _) (on _), ih, jh]
  | _ => simp [links, arr_id_of, arr_zero_of, arr_fst_of, arr_snd_of, arr_inl_of, arr_inr_of]

theorem Valid.links_comm (ha : a.Valid) (w : Wire X Y) :
    (a.map F).eval w ⊚ (a.links F X).iso = (a.links F Y).iso ⊚ F.arr (a.eval w) := by
  rw [← ha.links_arr F, Map.Link.arr_iso]
  rw [links_src, (ha.eval w).src]

end Rep

end OAI.NumberTheory.BSD.RADCOM.C06.PP
