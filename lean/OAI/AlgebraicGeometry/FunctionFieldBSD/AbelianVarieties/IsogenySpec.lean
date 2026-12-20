module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Isogeny
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lie

/-!
# Image and degree theorems for abelian varieties

See also DualSpec (isogeny theorem for multiplication).
-/

public section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

class IsogenyTheory : Prop where
  /-- Image factorization. -/
  image {k : Type} [Field k] {A B : AGp (Sp k)} (hA : A.AbVar) (f : A ⟶ B) :
    ∃ (C : AGp (Sp k)) (q : A ⟶ C) (i : C ⟶ B),
      q ≫ i = f ∧ C.AbVar ∧ Surjective q.alg.hom ∧ Flat q.alg.hom ∧
        IsClosedImmersion i.alg.hom

  flat {k : Type} [Field k] {A B : AGp (Sp k)}
    (hA : A.AbVar) (hB : B.AbVar) (f : A ⟶ B) (hf : Surjective f.alg.hom) :
    Flat f.alg.hom

  finite {k : Type} [Field k] {A B : AGp (Sp k)}
    (hA : A.AbVar) (f : A ⟶ B) (hf : IsFinite (kernel f).alg.π) :
    IsFinite f.alg.hom

  of_finite {k : Type} [Field k] {A B : AGp (Sp k)}
    (hA : A.AbVar) (hB : B.AbVar) (f : A ⟶ B) (hf : IsFinite f.alg.hom)
    (hd : B.dim ≤ A.dim) : Isogeny f

  of_surjective {k : Type} [Field k] {A B : AGp (Sp k)}
    (hA : A.AbVar) (hB : B.AbVar) (f : A ⟶ B) (hf : Surjective f.alg.hom)
    (hd : A.dim ≤ B.dim) : Isogeny f

  dim {k : Type} [Field k] {A B : AGp (Sp k)}
    (hA : A.AbVar) (hB : B.AbVar) {f : A ⟶ B} (hf : Isogeny f) :
    A.dim = B.dim

  killed {k : Type} [Field k] {G : AGp (Sp k)} (hG : IsFinite G.alg.π) :
    ∃ n : ℕ, n ≠ 0 ∧ n • 𝟙 G = 0

  quasiInv {k : Type} [Field k] {G H : AGp (Sp k)} {f : G ⟶ H} (hf : Isogeny f) :
    ∃ (n : ℕ) (g : H ⟶ G), n ≠ 0 ∧ f ≫ g = n • 𝟙 G ∧ g ≫ f = n • 𝟙 H

  degree_pos {k : Type} [Field k] {G H : AGp (Sp k)} {f : G ⟶ H} (hf : Isogeny f) :
    0 < f.degree

  finrank {k : Type} [Field k] {G B : AGp (Sp k)} (hB : B.AbVar) {f : G ⟶ B}
    (hf : Isogeny f) (y : B.alg.X) : f.alg.hom.finrank y = f.degree

  residueDegree {k : Type} [Field k] {A B : AGp (Sp k)}
    (hA : A.AbVar) (hB : B.AbVar) {f : A ⟶ B} (hf : Isogeny f)
    (x : A.alg.X) (hx : IsGenericPoint x Set.univ) :
    f.alg.hom.residueDegree x = f.degree

  degree_comp {k : Type} [Field k] {A B C : AGp (Sp k)}
    (hA : A.AbVar) (hB : B.AbVar) (hC : C.AbVar)
    {f : A ⟶ B} {g : B ⟶ C} (hf : Isogeny f) (hg : Isogeny g) :
    (f ≫ g).degree = f.degree * g.degree

  /-- Étaleness of multiplication away from the characteristic. -/
  etale_mul {S : Scheme.{0}} [IsLocallyNoetherian S] {G : AGp S}
    (h : Smooth G.alg.π) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) :
    Etale (n • 𝟙 G).alg.hom

  of_fibers {S : Scheme.{0}} [IsLocallyNoetherian S] {A B : AGp S}
    (hA : A.AbVar) (hB : B.AbVar) (f : A ⟶ B)
    (hf : ∀ {k : Type} [Field k] (u : Sp k ⟶ S), Isogeny (f.baseChange u)) :
    Isogeny f

end OAI.NumberTheory.Transcendence.AGp
