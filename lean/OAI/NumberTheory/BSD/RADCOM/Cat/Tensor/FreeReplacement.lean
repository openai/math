module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Shape
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.IsoFib

/-!
# Free replacements and aliases (service signature)

`exists_free`: free sheet replacement by (weak) equivalence.

`aliasing`: given a (weak) functor F from C to D (both tagged, etc.),
a free sheet equivalent to C, with a pair of strict functors to C and D
related by a comparison iso via F. It realizes all object aliases related
by F; both legs allow lifting isos. And it lifts comparison squares with
a free source, on the nose.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

namespace Map

variable {C D A : Sheet}
variable [C.Ab] [C.Tensor] [C.Tag]
variable [D.Ab] [D.Tensor] [D.Tag]
variable [A.Ab] [A.Tensor] [A.Tag]
variable {F : C.Map D} [F.Sym]
variable {P : A.Map C} [P.Sym]
variable {F' : A.Map D} [F'.Sym]

/-- Property of strict functors P and F' with comparison α above F. -/
structure IsAliasing (α : (F.comp P).Trans F') : Prop where
  isIso : α.IsIso
  monoidal : α.Monoidal
  /-- Every F-link occurs. -/
  realize {X : C.Ob} {Y : D.Ob} {h : D.Arr} :
    (h :ₒ F.ob X ⟶ Y) → h.Iso →
    ∃ Z, P.ob Z = X ∧ F'.ob Z = Y ∧ α.app Z = h

  /-- Lift a comparison square from a free sheet. -/
  lift {E : Sheet} [E.Ab] [E.Tensor] [E.Tag] [E.StrictZero] [E.FreeShape]
    {G : E.Map C} [G.Total] [G.PP] [G.Sym] [G.Strict]
    {H : E.Map D} [H.Total] [H.PP] [H.Sym] [H.Strict]
    (η : (F.comp G).Trans H) : η.IsIso → η.Monoidal →
    ∃ (J : E.Map A) (_ : J.Total) (_ : J.PP) (_ : J.Sym) (_ : J.Strict),
      P.comp J = G ∧ F'.comp J = H ∧ ∀ X, α.app (J.ob X) = η.app X

end Map

class FreeReplacement : Prop where
  exists_free (C : Sheet) [C.Ab] [C.Tensor] :
    ∃ (A : Sheet) (_ : A.Ab) (_ : A.Tensor) (_ : A.Tag)
      (_ : A.StrictZero) (_ : A.FreeShape)
      (P : A.Map C) (_ : P.Total) (_ : P.PP) (_ : P.Sym),
      P.IsEquiv

  aliasing {C D : Sheet}
    [C.Ab] [C.Tensor] [C.Tag] [C.StrictZero]
    [D.Ab] [D.Tensor] [D.Tag] [D.StrictZero]
    (F : C.Map D) [F.Total] [F.PP] [F.Sym] :
    ∃ (A : Sheet) (_ : A.Ab) (_ : A.Tensor) (_ : A.Tag)
      (_ : A.StrictZero) (_ : A.FreeShape)
      (P : A.Map C) (_ : P.Total) (_ : P.PP) (_ : P.Sym)
      (_ : P.Strict) (_ : P.IsEquiv) (_ : P.IsoFib)
      (F' : A.Map D) (_ : F'.Total) (_ : F'.PP) (_ : F'.Sym)
      (_ : F'.Strict) (_ : F'.IsoFib)
      (α : (F.comp P).Trans F'),
      Map.IsAliasing α

end OAI.NumberTheory.BSD.RADCOM.Sheet
