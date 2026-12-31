module

public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.AG.Op.Post
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs

/-!
# Correspondences between sheets

Used for transport of branch selections and their operational classes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD.Action
open CategoryTheory Space

variable {k : Type} [Field k] {X Y Z W : Space k} {G : GD X} {H : GD Y}
  {p : Z ⟶ X} {q : W ⟶ Y} {f : Y ⟶ X}

/-- Equivariant span from a subpiece at higher precision (`Q`)
to an older piece (`P`). Good geometry: `Valid`. -/
structure Span (P : G.Action p) (Q : H.Action q) (m : GD.Map H G f) where
  J : Space k
  proj : J ⟶ Y
  act : H.Action proj
  hi : J ⟶ W
  lo : J ⟶ Z
  hi_equivariant : act.Equivariant Q H.refl hi
  lo_equivariant : act.Equivariant P m lo

namespace Span

variable {P : G.Action p} {Q : H.Action q} {m : GD.Map H G f}
variable (s : Span P Q m)

lemma hi_proj : s.hi ≫ q = s.proj := hom_ext fun _ => s.hi_equivariant.over

lemma lo_proj : s.lo ≫ p = s.proj ≫ f := hom_ext fun _ => s.lo_equivariant.over

def rel : s.J ⟶ pb p f :=
  pb.lift s.lo s.proj s.lo_proj

lemma rel_proj : s.rel ≫ pb.snd p f = s.proj := rfl

structure Valid : Prop where
  closedImm : ClosedImm s.hi
  etale : Etale s.rel

variable [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Transport of an operation at older precision. -/
def op (α : Op p) : Op q :=
  ((α.base (pb.isPullback p f)).thenAs (flatOp s.rel) s.rel_proj).post s.hi s.hi_proj

end Span

/-- Simple case: every sheet upstairs is transported down (no subpiece). -/
def Equivariant.span {P : G.Action p} {Q : H.Action q} {m : GD.Map H G f} {v : W ⟶ Z}
    (h : Q.Equivariant P m v) : Span P Q m where
  J := W
  proj := q
  act := Q
  hi := 𝟙 _
  lo := v
  hi_equivariant := Q.equivariant_id
  lo_equivariant := h

end OAI.NumberTheory.Langlands.AG.GD.Action
