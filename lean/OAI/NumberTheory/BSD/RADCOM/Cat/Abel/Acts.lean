module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Universal

/-!
# Host-induced arrows in a book
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K I' J' K' T S : Tile C} {a b c a' b' c' : C.Arr}
variable {j : C.Map D} [j.PP] [j.Total]
variable {f g f' g' : D.Arr}

namespace Book

/-- Shorthand for a test on pages. -/
abbrev Check (w : Book j) (I J : Tile C) (f : D.Arr) :=
  Test (w.page I) (w.page J) f

/-- An arrow induced by a host map. -/
def Acts (w : Book j) (I J : Tile C) (f : D.Arr) (a : C.Arr) : Prop :=
  w.Check I J f I I.X.id a

variable {w : Book j}

namespace Acts

lemma check (h : w.Acts I J f a) : w.Check I J f I I.X.id a := h

lemma on (h : w.Acts I J f a) : f :ₒ w.idx I ⟶ w.idx J := h.check.on

lemma leg (h : w.Acts I J f a) : Leg I J a := h.check.right

lemma test (h : w.Acts I J f a) (hb : Leg T I b) :
    w.Check I J f T b (a ⊚ b) := by
  have t := h.check.pre (j.dom_all _) hb
  rw [id_comp hb.on.tgt] at t
  exact t

lemma unique (h : w.Acts I J f a) (k : w.Acts I J g a) : f = g :=
  h.check.unique k.check I.cover_id

lemma comp (k : w.Acts J K g b) (h : w.Acts I J f a) :
    w.Acts I K (g ⊚ f) (b ⊚ a) :=
  (k.test h.leg).comp h.check

end Acts

variable (w)

lemma acts_id (I) : w.Acts I I (w.idx I).id I.X.id := Test.id _

lemma acts_arr {X Y} (ha : a :ₒ X ⟶ Y) :
    w.Acts (.all X) (.all Y) (j.arr a) a := by
  unfold Acts Check
  rw [w.page_all, w.page_all]
  exact Test.full _ _ ha

lemma has_act [D.Reg] (ha : Carries I J a) : ∃ f, w.Acts I J f a := by
  apply descend _ _ (j.dom_all _) (.id _) ha.toLeg I.cover_id
  intro x hx
  obtain ⟨hx,h⟩ := (mem_null (Leg.id I).on).mp hx
  rw [id_apply (I.bound hx)] at h
  exact (mem_null ha.on).mpr ⟨hx, ha.den h⟩

end Book

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
