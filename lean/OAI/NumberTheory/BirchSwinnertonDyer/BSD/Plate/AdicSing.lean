module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP

/-!
Adic propagation and compatibility for singletons.
See the [adic cohomology API](Dia/Adic.lean) for usage.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Sing

lemma Sing.adic_eq₁ {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (h : FiniteType S) (k : FiniteType T)
    {f g : ∀ (A : Type) [CommRing A] [GalTag A], Betti S A → Betti T A}
    (fin : ∀ (A : Type) [CommRing A] [Finite A] x, f A x = g A x)
    (coeff : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [GalTag A]
      (u : ℤ_[p] →+* A) x,
      bCoeff T u.toAddMonoidHom (f ℤ_[p] x) = bCoeff T u.toAddMonoidHom (g ℤ_[p] x) ↔
        f A (bCoeff S u.toAddMonoidHom x) = g A (bCoeff S u.toAddMonoidHom x))
    (scale : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) x,
      m • f ℚ_[p] x = m • g ℚ_[p] x ↔ f ℚ_[p] (m • x) = g ℚ_[p] (m • x)) :
    ∀ (A : Type) [CommRing A] [GalTag A] x, f A x = g A x :=
  Dia.adic_eq₁ (S := .of (.of S)) (T := .of (.of T)) (fun _ => h) (fun _ => k) fin coeff scale

lemma QP.bCoeff_gact {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar)
    {A B : Type} [CommRing A] [GalTag A] [CommRing B] [GalTag B]
    (u : A →+* B) (g : GalAbs ℚ) (x) :
    bCoeff _ u.toAddMonoidHom (X.gact b A g x) =
      X.gact b B g (bCoeff _ u.toAddMonoidHom x) :=
  Dia.extB_gact (.of X) b u g x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
