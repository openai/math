module

public import OAI.NumberTheory.Langlands.ETFun
public import OAI.NumberTheory.Langlands.AbelLength
public import Mathlib.Order.Filter.CountableInter

/-!
# Measured germ retraction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac


open Filter

variable {I : Type} {A B : Ac.{0}} [Tensor A] [Tensor B]

/-- Return component of a germ functor, on a chosen subdomain. -/
structure ETFun.Retracts {l : Filter I} (G : ETFun l B A) (F : TFun A B) where
  back (X : A) (i) : Mor (G (F X) i) X
  iso (X) : ∀ᶠ i in l, (back X i).IsIso
  natural {X Y} (f : Mor X Y) :
    ∀ᶠ i in l, G.map (F.map f) i ≫ₐ back Y i = back X i ≫ₐ f
  mul (X Y) :
    ∀ᶠ i in l, G.mul (F X) (F Y) i ≫ₐ G.map (F.mul X Y).hom i ≫ₐ back (X ⊗ₒ Y) i =
      back X i ⊗ₐ back Y i
  unit : ∀ᶠ i in l, G.unit i ≫ₐ G.map F.unit.hom i ≫ₐ back _ i = aid _

variable [Abel A] [Abel B] [Measured A] [Measured B]

/-- Germ retraction, exact length-preserving. -/
structure EMeasuredRetract (l : Filter I) (F : TFun A B) where
  g : ETFun l B A
  exact : g.Exact
  length (X : B) : ∀ᶠ i in l, len A (g X i) = len B X
  ret : g.Retracts F

/-- Possibility of returning countable diagrams. -/
def TFun.HasEMeasuredRetract (F : TFun A B) : Prop :=
  ∃ (I : Type) (l : Filter I), l.NeBot ∧ CountableInterFilter l ∧
    Nonempty (EMeasuredRetract l F)

end OAI.NumberTheory.Langlands
