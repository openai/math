module

public import OAI.NumberTheory.BSD.AG.VB.More
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Interface for Künneth on sections

This small file lets consumers of the binary Künneth theorem proceed
without depending on the implementation of cohomology.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.AG
open TensorProduct

class GammaKunneth : Prop where
  vb (K : Type) [Field K] {X Y T : Space} [QCS X] [QCS Y]
      [Over K X] [Over K Y] [Over K T] {p : Hom T X} {q : Hom T Y}
      (hp : p.IsOver K) (hq : q.IsOver K)
      (hc : Cart p q (base K X) (base K Y))
      (E : VB X) (F : VB Y) :
    ∃ e : E.Γ ⊗[K] F.Γ ≃ₗ[K] ((E.pull p).tensor (F.pull q)).Γ,
      ∀ u v i j, (e (u ⊗ₜ[K] v)).val (i,j) = p.val (u.val i) * q.val (v.val j)
  line (K : Type) [Field K] {X Y T : Space} [QCS X] [QCS Y]
      [Over K X] [Over K Y] [Over K T] {p : Hom T X} {q : Hom T Y}
      (hp : p.IsOver K) (hq : q.IsOver K)
      (hc : Cart p q (base K X) (base K Y))
      (E : Line X) (F : Line Y) :
    ∃ e : E.Γ ⊗[K] F.Γ ≃ₗ[K] (E.pull p + F.pull q).Γ,
      ∀ u v, (e (u ⊗ₜ[K] v)).val = p.val u.val * q.val v.val

end OAI.NumberTheory.BSD.AG
