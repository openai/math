module

public import OAI.NumberTheory.Langlands.AG.Gr.Basic
public import OAI.NumberTheory.Langlands.AG.SmoothDefs

/-!
# Lang theorem for affine groups: interface

The Lang morphism for a contracting endomorphism of a smooth connected
affine group over a field is finite étale surjective. Also a variant for
invertible matrices over any prime-characteristic ring.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

variable {k : Type} [Field k] {G : Space k} [Gr G]

/-- Our convention for the Lang morphism. -/
def Gr.lang (f : G ⟶ G) : G ⟶ G where
  app x := (f.app x)⁻¹ * x
  naturality φ x := by rw [base_mul, base_inv, f.naturality]

/-- Constant along square-zero infinitesimals. -/
def Gr.Rounds (f : G ⟶ G) : Prop :=
  ∀ ⦃A B : CommAlgCat.{0} k⦄ (φ : A ⟶ B),
    Function.Surjective φ.hom → RingHom.ker φ.hom ^ 2 = ⊥ →
    ∀ x y, G.map φ x = G.map φ y → f.app x = f.app y

variable (k) in
/-- Lang theorem. -/
class LangAPI : Prop where
  lang {G : Space k} [Gr G] (f : G ⟶ G) (ha : IsAffine G)
      (hs : Smooth (toPt G)) (hc : PreconnectedSpace G.Pt)
      (hf : Gr.IsHom f) (hr : Gr.Rounds f) :
    FiniteMap (Gr.lang f) ∧ Etale (Gr.lang f) ∧ Function.Surjective (ptMap (Gr.lang f))

/-- Trivializing a Frobenius matrix over a finite étale cover of an affine. -/
class LangMatrixAPI : Prop where
  trivialize {k : Type} [CommRing k] {R : CommAlgCat.{0} k}
      {ι : Type} [DecidableEq ι] [Fintype ι]
      (p d : ℕ) [Fact p.Prime] (hp : (p : R) = 0) (hd : 0 < d)
      (g : (Matrix ι ι R)ˣ) :
    ∃ (S : CommAlgCat.{0} k) (φ : R ⟶ S) (x : (Matrix ι ι S)ˣ),
      FiniteMap (Spec.map φ) ∧ Etale (Spec.map φ) ∧
      Function.Surjective (ptMap (Spec.map φ)) ∧
      g.val.map φ.hom * x.val.map (· ^ p ^ d) = x.val

end OAI.NumberTheory.Langlands.AG
