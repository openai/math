module

import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.C03.Form.Tensor
public import OAI.NumberTheory.BSD.C06.Decor.Basic

/-!
# Decorated tensor

Binary tensor structure. Intended for tensoring two kinds of diagrams,
outputting a third. Not requiring associativity, symmetry or coherence axioms:
where needed, extra compatibilities of multiple tensor structures can be
stated separately.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Decor

variable {A : AC} [A.Tensor]

structure Tensor (D E F : A.Decor) where
  map {X Y : A.G.Obj} : D.Mark X → E.Mark Y → F.Mark (X ⊗ₒ Y)

namespace Tensor

variable {D E F : A.Decor} {X X' Y Y' : A.G.Obj}

@[ext] theorem ext {t t' : D.Tensor E F}
    (h : ∀ {X Y} (x : D.Mark X) (y : E.Mark Y), t.map x y = t'.map x y) : t = t' := by
  cases t; cases t'; congr; funext; exact h ..

class Lawful (t : D.Tensor E F) : Prop where
  form {X Y : A.G.Obj} (x : D.Mark X) (y : E.Mark Y) :
    (t.map x y).form = x.form.tens y.form
  map_allows {X X' Y Y' : A.G.Obj} {x : D.Mark X} {x' : D.Mark X'}
    {y : E.Mark Y} {y' : E.Mark Y'} {f g} :
    x.Allows x' f → y.Allows y' g → (t.map x y).Allows (t.map x' y') (f ⊗ₕ g)

section
variable (t : D.Tensor E F) [t.Lawful]

theorem form_map (x : D.Mark X) (y : E.Mark Y) :
    (t.map x y).form = x.form.tens y.form := Lawful.form x y

theorem allows {x : D.Mark X} {x' : D.Mark X'} {y : E.Mark Y} {y' : E.Mark Y'} {f g}
    (hf : x.Allows x' f) (hg : y.Allows y' g) :
    (t.map x y).Allows (t.map x' y') (f ⊗ₕ g) := Lawful.map_allows hf hg

variable [D.Lawful] [E.Lawful] [F.Lawful]

theorem mono {x x' : D.Mark X} {y y' : E.Mark Y}
    (hx : x ≤ x') (hy : y ≤ y') : t.map x y ≤ t.map x' y' := by
  rw [Mark.le_def, ← id_tens_id]
  exact t.allows hx hy

theorem map_transport (x : D.Mark X) (y : E.Mark Y) (e : X ≅ₒ X') (f : Y ≅ₒ Y') :
    t.map (x.transport e) (y.transport f) = (t.map x y).transport (e.tens f) := by
  symm
  rw [Mark.transport_eq_iff, Iso.tens_symm]
  exact ⟨t.allows (x.allows_transport e) (y.allows_transport f),
    t.allows (x.transport_allows e) (y.transport_allows f)⟩

end

section
variable (g : ∀ {X Y}, D.Raw X → E.Raw Y → F.Raw (X ⊗ₒ Y))

/-- Construct a tensor by first giving it on raw decorations. -/
def ofRaw : D.Tensor E F where
  map x y := F.mark (g x.raw y.raw)

variable (hg : ∀ {X X' Y Y'} {d : D.Raw X} {d' : D.Raw X'}
  {e : E.Raw Y} {e' : E.Raw Y'} {f f'},
  D.Good d d' f → E.Good e e' f' → F.Good (g d e) (g d' e') (f ⊗ₕ f'))

include hg

theorem lawful_ofRaw [F.Lawful]
    (h : ∀ {X Y} (d : D.Raw X) (e : E.Raw Y),
      F.form (g d e) = (D.form d).tens (E.form e)) :
    (ofRaw g).Lawful where
  form x y := by
    rw [ofRaw, form_mark]
    exact h _ _
  map_allows hf hf' := (hg hf.good hf'.good).allows

theorem ofRaw_mark [D.Lawful] [E.Lawful] (d : D.Raw X) (e : E.Raw Y) :
    (ofRaw g).map (D.mark d) (E.mark e) = F.mark (g d e) := by
  apply mark_eq_of_good_id
  · rw [← id_tens_id]
    exact hg (D.good_raw_mark' _) (E.good_raw_mark' _)
  · rw [← id_tens_id]
    exact hg (D.good_raw_mark _) (E.good_raw_mark _)

end

end Tensor
end OAI.NumberTheory.BSD.AC.Decor
