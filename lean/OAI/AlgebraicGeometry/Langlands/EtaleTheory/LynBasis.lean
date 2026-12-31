module

public import OAI.NumberTheory.Langlands.AG.Lyn
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Chern

/-!
# μ cohomology on a geometric projective line
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open NumberTheory.Langlands.AG Space

class LynBasis : Prop where
  vanish {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (inv : InvertibleOn (spec K) ℓ) (n : ℕ) {i : ℕ} (h : i ≠ 0) (h' : i ≠ 2) :
    Subsingleton ((Mu (Lyn (spec K)) (ℓ^(n+1))).H i)
  basis [Concrete] {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (inv : InvertibleOn (spec K) ℓ) (n : ℕ) :
    Function.Bijective (fun a : Fin (ℓ^(n+1)) =>
      a.val • Mu.c ((inv.pull (Lyn.π _)).pow (n+1)) (Lyn.O1 _).cls)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
