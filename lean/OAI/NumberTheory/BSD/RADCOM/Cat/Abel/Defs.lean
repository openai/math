module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D E : Sheet}

/-- Every target object is a subquotient of some `j.ob X` on the domain. -/
class Spans (j : C.Map D) : Prop where
  presents (A : D.Ob) : ∃ X, j.Dom X ∧ ∃ P i p,
    (i :ₒ P ⟶ j.ob X) ∧ i.Mono ∧ (p :ₒ P ⟶ A) ∧ p.Epi

theorem presents (j : C.Map D) [j.Spans] (A : D.Ob) : ∃ X, j.Dom X ∧ ∃ P i p,
    (i :ₒ P ⟶ j.ob X) ∧ i.Mono ∧ (p :ₒ P ⟶ A) ∧ p.Epi :=
  Spans.presents A

/-- All images and their subobjects are flat. -/
class FlatImage [D.Tensor] (j : C.Map D) : Prop where
  flat_sub {X : C.Ob} {P : D.Ob} {i : D.Arr} :
    j.Dom X → (i :ₒ P ⟶ j.ob X) → i.Mono → P.Flat

instance [D.Tensor] [D.Biexact] (j : C.Map D) : j.FlatImage where
  flat_sub _ _ _ := Biexact.flat _

/-- Literal extension: `H` extends `F` along `j`, agreeing on `j.Dom`.

For use with `[H.Total]`. -/
structure ExtendsAlong (H : D.Map E) (j : C.Map D) (F : C.Map E)
    [H.PP] [j.PP] [F.PP] : Prop where
  dom {X} : j.Dom X → F.Dom X
  ob (X) : j.Dom X → H.ob (j.ob X) = F.ob X
  arr (f : C.Arr) : j.Dom f.src → j.Dom f.tgt → H.arr (j.arr f) = F.arr f
  cut (X) : j.Dom X → ∀ U, U ≤ X.full → H.cut (j.cut U) = F.cut U

/-- Tensor compatibility for an extension. -/
structure ExtendsSymAlong [C.Tensor] [D.Tensor] [E.Tensor]
    (H : D.Map E) (j : C.Map D) (F : C.Map E) [H.Sym] [j.Sym] [F.Sym] : Prop where
  unit : H.unit ⊚ H.arr j.unit = F.unit
  split (X Y) : j.Dom X → j.Dom Y →
    H.split (j.ob X) (j.ob Y) ⊚ H.arr (j.split X Y) = F.split X Y

/-- Data for constructing a natural isomorphism on generators.

For use with `[H.Total] [K.Total]`. -/
structure GeneratorIso (j : C.Map D) (H K : D.Map E) [H.PP] [K.PP]
    (a : C.Ob → E.Arr) : Prop where
  on (X) : j.Dom X → (a X :ₒ H.ob (j.ob X) ⟶ K.ob (j.ob X))
  iso (X) : j.Dom X → (a X).Iso
  natural (f : C.Arr) : j.Dom f.src → j.Dom f.tgt →
    K.arr (j.arr f) ⊚ a f.src = a f.tgt ⊚ H.arr (j.arr f)
  cuts (X) : j.Dom X → ∀ U, U ≤ (j.ob X).full →
    (a X).map (H.cut U) = K.cut U

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
