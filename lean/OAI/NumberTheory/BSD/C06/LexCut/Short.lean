module
public import OAI.NumberTheory.BSD.C06.LexCut.Defs
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Short exact sequences of left exact functors

Pointwise left exactness plus **local surjectivity** (elements lift at an
extension; we ask for a single extension for all elements at once).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod

open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR
open AG

variable {S : LexChart} {C : Stage} {F G H : LexMod S C}

structure Short (p : F.Hom G) (q : G.Hom H) : Prop where
  lex (U : S.Obj) : (p.app U).LExact (q.app U)
  local_surj (U : S.Obj) : ∃ (V W : S.Obj) (f : U.vb ⟶ᵥ V.vb) (g : V.vb ⟶ᵥ W.vb),
    VB.SES f g ∧ (H.map U V f).range ≤ (q.app V).range

namespace Short

variable {p : F.Hom G} {q : G.Hom H}

theorem of_pointwise (h : ∀ U, (p.app U).Short (q.app U)) : Short p q := by
  refine ⟨fun U => (h U).lexact, fun U => ?_⟩
  refine ⟨U, .ofVB (.triv _ Empty), U.vb.id, 0, ⟨fun _ => Function.injective_id, ?_, ?_⟩, ?_⟩
  · exact fun _ x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  · exact fun _ _ => ⟨0, funext (fun (i : Empty) => i.elim)⟩
  · rw [Obj.Hom.range_eq_top.mpr (h U).surjective]; exact le_top

theorem injective (h : Short p q) (U : S.Obj) : Function.Injective (p.app U) := (h.lex U).1

theorem comp_zero (h : Short p q) : q.comp p = 0 :=
  Hom.ext (fun U => (h.lex U).exact.comp_zero)

theorem range (h : Short p q) : p.range h.injective = q.ker :=
  Cut.ext (fun U => (h.lex U).2)

end Short

namespace Cut

/-- Existence of a quotient making a short exact sequence. -/
def HasQuot (X : F.Cut) : Prop :=
  ∃ (H : LexMod S C) (q : F.Hom H), Short X.incl q

theorem exists_proj (X : F.Cut) :
    ∃ (H : LexMod S C) (q : F.Hom H), X.HasQuot → Short X.incl q := by
  by_cases h : X.HasQuot
  · obtain ⟨H,q,s⟩ := h; exact ⟨H,q,fun _ => s⟩
  · exact ⟨F,0,fun h' => (h h').elim⟩

/-- Quotient, junk absent `HasQuot`. -/
def quot (X : F.Cut) := (exists_proj X).choose

def proj (X : F.Cut) : F.Hom X.quot := (exists_proj X).choose_spec.choose

theorem HasQuot.short {X : F.Cut} (h : X.HasQuot) : Short X.incl X.proj :=
  (exists_proj X).choose_spec.choose_spec h

end Cut
end OAI.NumberTheory.BSD.LexMod
