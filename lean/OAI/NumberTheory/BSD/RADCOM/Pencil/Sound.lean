module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs

/-!
# Packaging for exact pencils

Small predicates `Fine` and `Sound`, used e.g. in the quaternionic Gram API.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
variable {T : Tower} {C : Sheet} [C.Linear KB]

/-- Exact linear pencil module, nonempty domain. -/
structure Fine (F : Pen T C) : Prop extends F.Ex, F.Linear where
  nonempty : F.dom.Nonempty

/-- Additionally, values satisfy a fixed predicate. -/
structure Sound (F : Pen T C) (P : C.Ob → Prop) : Prop extends F.Fine where
  all : F.All P

variable {F : Pen T C} {P : C.Ob → Prop}

namespace Fine
variable (h : F.Fine)
include h

lemma ex : F.Ex := h.toEx
lemma lex : F.Lex := h.toLex
lemma act : F.Act := h.toAct
lemma linear : F.Linear := h.toLinear
lemma domain : Domain F.supp F.dom := h.toDomain

lemma sound (ha : F.All P) : F.Sound P := ⟨h,ha⟩

lemma sound_true : F.Sound (fun _ => True) := h.sound fun _ _ => trivial

end Fine

lemma Sound.fine (h : F.Sound P) : F.Fine := h.toFine

lemma Sound.imp {Q : C.Ob → Prop} (h : F.Sound P) (pq : ∀ ⦃X⦄, P X → Q X) : F.Sound Q :=
  h.fine.sound fun _ hu ↦ pq (h.all hu)

end OAI.NumberTheory.BSD.RADCOM.Pen
