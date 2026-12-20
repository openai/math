module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Defs

/-!
# Generic part of ComparisonTheory

Service split: first obtain strict generic functor and linking iso
at each expression, then lift to a coherent-category morphism.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.BSD.RADCOM.Log

variable {I : Type 1} {W V : Coh} {A : W.Anchors I} {B : V.Anchors I}

structure Comparison.GenericVia (P : Comparison A B) (g : W.G.Map V.G) [g.PP] where
  iso : Expr I → V.G.Arr
  on (x) : iso x :ₒ g.ob (A.host x) ⟶ B.host x
  isIso (x) : (iso x).Iso
  one : iso 1 = 1
  plus (x y) : iso (x ⊞ y) = iso x ⊞ iso y
  mul (x y) : iso (x * y) = iso x * iso y
  cut {x U} : U ≤ A.top x → (iso x).map (g.cut U) = P.cut x U

class GenericViaTheory : Prop where
  generic {I : Type 1} {W V : Coh} [W.Strict] [W.Metric] [W.Trimmed] [W.G.FreeShape]
      [V.Strict] [V.Metric]
      {A : W.Anchors I} {B : V.Anchors I}
      (P : Comparison A B) :
    A.Covers →
    ∃ (g : W.G.Map V.G) (_ : g.Total) (_ : g.PP) (_ : g.Sym) (_ : g.Strict),
      (∀ X, (g.ob X).rk = X.rk) ∧ Nonempty (P.GenericVia g)

end OAI.NumberTheory.BSD.RADCOM.Coh
