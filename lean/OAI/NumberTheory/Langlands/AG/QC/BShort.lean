module

public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.QC.Linear
public import OAI.NumberTheory.Langlands.AG.ExactBasic

/-!
# Short exact sequences of bundles

Pointwise SES makes sense on arbitrary spaces, even when QC need not be abelian.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.QC

open CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k}
  {M N P : QC X} {i : M ⟶ N} {p : N ⟶ P}

/-- A short exact sequence of bundles on X. -/
structure BShort (i : M ⟶ N) (p : N ⟶ P) : Prop where
  left : M.IsBundle
  mid : N.IsBundle
  right : P.IsBundle
  ev {A} (x : X A) : SEPair ((QC.ev x).map i) ((QC.ev x).map p)

namespace BShort

lemma pull (h : BShort i p) (f : Y ⟶ X) :
    BShort ((pull f).map i) ((pull f).map p) :=
  ⟨h.left.pull f, h.mid.pull f, h.right.pull f, fun x => h.ev (f.app x)⟩

lemma zero (h : BShort i p) : i ≫ p = 0 :=
  hom_ext fun _ x m => ConcreteCategory.congr_hom (h.ev x).zero m

end BShort

end OAI.NumberTheory.Langlands.AG.QC
