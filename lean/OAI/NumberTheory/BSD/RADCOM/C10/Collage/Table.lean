module

public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Collage
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Reading through a table

A table inclusion `f : E ⟶ d.board s` identifies `E` with the unqueried
full-exit cut (`d.core s`). Here we read the value of a term back in
`E * Y`. The usual coefficient operations commute with this reading
(no positivity assumptions).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR

variable {s : Kit} {I : Type} [Fintype I] {P : Pins I}
variable {E Y Z : s.N.Ob} {f g : s.N.Arr}

@[wt]
theorem Ctx.read_le_src (c : Ctx P) (f : s.N.Arr) (T : Term s P Y) :
    c.read f T ≤ (f.src * Y).full := by unfold read; wt

theorem Ctx.read_cast (c : Ctx P) (f : s.N.Arr) (T : Term s P Y) (h : Y = Z) :
    c.read f (T.cast h) = c.read f T := by cases h; rfl

theorem Ctx.read_lift {I' : Type} [Fintype I'] {P' : Pins I'} (c' : Ctx P')
    (f : s.N.Arr) (T : Term s P Y) (e : PinEmb P P') :
    c'.read f (T.lift e) = (c'.restrict e).read f T := rfl


theorem Ctx.read_inf (c : Ctx P) (f : s.N.Arr) (T U : Term s P Y) :
    c.read f (T ⊓ U) = c.read f T ⊓ c.read f U :=
  comap_inf ..

namespace Desk.Table

variable {d : Desk} {c : Ctx P}

@[wt_fwd]
theorem on_mono (t : d.Table s E f) :
    (f :ₒ E ⟶ d.board s) ∧ f.Mono :=
  ⟨t.on, t.mono⟩

theorem im_mul_id (t : d.Table s E f) (Y : s.N.Ob) :
    (f * Y.id).im = d.core s * Y.full := by
  rw [im_mul, t.im, Y.im_id]

theorem len_core (t : d.Table s E f) :
    len (d.core s) = E.rk := by
  rw [← t.im, len_im, t.mono.len_eq, t.on.src]

variable (t : c.toDesk.Table s E f)
include t

theorem read_le (T : Term s P Y) :
    c.read f T ≤ (E * Y).full := by wt

theorem eval_le_im (T : Term s P Y) :
    T.eval c ≤ (f * Y.id).im := by rw [t.im_mul_id]; exact T.eval_le c

theorem map_read (T : Term s P Y) :
    (f * Y.id).map (c.read f T) = T.eval c :=
  map_comap_of_le (t.eval_le_im T)

theorem len_read (T : Term s P Y) :
    len (c.read f T) = len (T.eval c) := by
  rw [← t.map_read T]
  exact (Mono.len_map (by wt) (by wt)).symm

theorem read_sup (T U : Term s P Y) :
    c.read f (T ⊔ U) = c.read f T ⊔ c.read f U :=
  comap_sup (t.eval_le_im U) _

theorem read_bot (Y : s.N.Ob) :
    c.read f (⊥ : Term s P Y) = ⊥ := by
  exact show (f * Y.id).Mono by wt

theorem read_top (Y : s.N.Ob) :
    c.read f (⊤ : Term s P Y) = (E * Y).full := by
  rw [Ctx.read, Term.eval_top, ← t.im_mul_id, comap_im, src_mul, Y.src_id, t.on.src]

theorem read_eq_of_map_eq (T : Term s P Y) {V : s.N.Cut} (hv : V ≤ (E * Y).full)
    (h : (f * Y.id).map V = T.eval c) :
    c.read f T = V :=
  (Mono.map_inj (by wt) (by wt) (by wt)).mp ((t.map_read T).trans h.symm)

theorem read_extCut {U} (h : U ≤ Y.full) :
    c.read f (Term.extCut s P Y U) = E.full * U := by
  refine t.read_eq_of_map_eq _ (by wt) ?_
  rwₒ [map_mul_id, map_full, t.im, Term.eval_extCut, inf_eq_left.mpr h]

omit t in
private theorem slide {B : s.N.Ob} (hf : f :ₒ E ⟶ B) (hg : g :ₒ Y ⟶ Z) :
    (f * Z.id) ⊚ (E.id * g) = (B.id * g) ⊚ (f * Y.id) := by
  rwₒ [← comp_mul_comp, ← comp_mul_comp, comp_id, id_comp, id_comp, comp_id]

theorem read_map (T : Term s P Y) (hg : g :ₒ Y ⟶ Z) :
    c.read f (T.map Z g) = (E.id * g).map (c.read f T) := by
  refine t.read_eq_of_map_eq _ (by wt) ?_
  rwₒ [← map_comp, slide t.on hg, map_comp, t.map_read, Term.eval_map]

theorem read_comap (T : Term s P Z) (hg : g :ₒ Y ⟶ Z) :
    c.read f (T.comap Y g) = (E.id * g).comap (c.read f T) := by
  unfold Ctx.read
  rwₒ [Term.eval_comap, ← t.im_mul_id, comap_inf, comap_im,
    inf_eq_right.mpr (comap_le_full ..), ← comap_comp, ← slide t.on hg, comap_comp]

theorem read_amp (T : Term s P Y) (Z : s.N.Ob) :
    c.read f (T.amp Z) = c.read f T * Z.full := by
  refine t.read_eq_of_map_eq _ (by wt) ?_
  rwₒ [Ob.id_mul, ← mul_assoc, map_mul_id, t.map_read, Term.eval_amp]

end Desk.Table

end OAI.NumberTheory.BSD.RADCOM.C10
