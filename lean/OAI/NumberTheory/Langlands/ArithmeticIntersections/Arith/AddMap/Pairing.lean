module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedMover
public import OAI.CategoryTheory.Langlands.SwapRight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms

/-!
# Comparing transport of a tensor with separate transport

Three additive maps `m n k : R → S`: paddable observations if
`k(X ⊗ Y) = m(X) ⊗ n(Y)`, including forms and consistency for
constant spectators. For the spectator condition, use movers `M,K`
for the first and third map. Check at generic level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap

open CategoryTheory.Langlands

open scoped Ac

variable {R S : Arith} {W : Ac} [Tensor W]
    {F : TFun W R.B} {G : TFun W S.B}
    {m k : AddMap R S}

/-- Expression for a mover generically, natural on generic objects. -/
structure Mover.Peel (M : m.Mover F G) where
  map (X : R.G) (P : W) :
    Mor (m.g (X ⊗ₒ (F.bundle P).gen)) (m.g X ⊗ₒ (G.bundle P).gen)
  nat {X X' : R.G} (f : Mor X X') (P : W) :
    m.g.map (f ▷ₐ _) ≫ₐ map X' P = map X P ≫ₐ m.g.map f ▷ₐ _
  gen (A : R.Bundle) (P : W) : map A.gen P = M.gen A P

structure Pairing (M : m.Mover F G) (n : AddMap R S) (K : k.Mover F G) where
  split (X Y : R.G) : IsoA (k.g (X ⊗ₒ Y)) (m.g X ⊗ₒ n.g Y)
  nat {X X' : R.G} (f : Mor X X') (Y : R.G) :
    k.g.map (f ▷ₐ Y) ≫ₐ (split X' Y).hom =
      (split X Y).hom ≫ₐ m.g.map f ▷ₐ n.g Y
  form {X Y : R.G} (A : Form X) (B : Form Y) :
    (k.form (A.tensor B)).reframe (split X Y) = (m.form A).tensor (n.form B)
  left : M.Peel
  total : K.Peel
  swap (X Y : R.G) (P : W) :
    total.map (X ⊗ₒ Y) P ≫ₐ (split X Y).hom ▷ₐ _ ≫ₐ (tSwapRight ..).hom =
      k.g.map (tSwapRight ..).hom ≫ₐ (split _ Y).hom ≫ₐ left.map X P ▷ₐ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap
