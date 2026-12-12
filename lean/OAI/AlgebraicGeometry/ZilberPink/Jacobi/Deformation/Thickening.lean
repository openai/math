module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Chart
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Substitution

/-!
# Clustering two branches: setup for the thickening
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence AG PeriodBounds.MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} (W : AffineChart E) (z : ι → W.A) (b : Finset ι) (rate : ι → ℕ)

open Transport

open MvPolynomial

structure DeltaPool (S : AffineChart E) (κ : Type) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra E A]
  x : S.A →ₐ[E] A
  t : A
  ξ : κ → A
  chart : Charted E (splice ξ t)
  reach : ∀ f : MvPolynomial κ E, f ≠ 0 →
    ∃ j : A →ₐ[E] S.A, (∀ s, j (x s) = s) ∧ j t = 0 ∧ j (aeval ξ f) ≠ 0

attribute [instance] DeltaPool.ring DeltaPool.alg

variable {S : AffineChart E} {κ : Type}

private lemma inj {R T : Type} [CommRing R] [IsDomain R] [CommRing T] [Nontrivial T]
    {f : R →+* T} (h : f.Etale) : Function.Injective f := by
  let := f.toAlgebra
  have : Algebra.Etale R T := h
  exact FaithfulSMul.algebraMap_injective R T

lemma Charted.injective {y : κ → S.A} (h : Charted E y) :
    Function.Injective (aeval (R := E) y) := by
  exact inj h

private lemma specialize {y : κ → S.A} (h : Charted E y)
    (f : MvPolynomial (κ ⊕ ι) E) (ne : f ≠ 0) :
    ∃ z : κ ⊕ ι → S.A, (∀ i, z (.inl i) = y i) ∧ aeval z f ≠ 0 := by
  obtain ⟨c,hc⟩ := not_forall.mp (mt MvPolynomial.funext ne)
  let w := Sum.elim (X (σ := κ) (R := E)) (fun i => C (c (.inr i)))
  let z := fun i => aeval y (w i)
  refine ⟨z,by simp [z,w],fun e => hc ?_⟩
  have q : aeval w f = 0 := h.injective (by rw [map_zero,comp_aeval_apply]; exact e)
  have v : (fun i => aeval (c ∘ Sum.inl) (w i)) = c := by
    funext i; cases i <;> simp [w]
  have m := congrArg (aeval (c ∘ Sum.inl)) q
  rw [comp_aeval_apply,v] at m
  simpa using m

abbrev DeltaPool.Pt (P : DeltaPool S κ) := P.A →ₐ[E] ℂ

structure DeltaPool.Same (P : DeltaPool S κ) (p q : P.Pt) : Prop where
  base (s) : p (P.x s) = q (P.x s)
  time : p P.t = q P.t
  ne : p P.t ≠ 0

lemma Charted.pool {y : κ → S.A} (h : Charted E y) (ι : Type) :
    ∃ P : DeltaPool S (κ ⊕ ι), ∀ p q, P.Same p q →
      (∀ i, p (P.ξ (.inr i)) = q (P.ξ (.inr i))) → p = q := by
  obtain ⟨r,l⟩ := h.fork (fun i => X (R := E) (σ := Option (κ ⊕ ι)) (some (.inl i)))
  let z := r.a ∘ X
  refine ⟨⟨r.C,r.s,z none,z ∘ some,?_,?_⟩,?_⟩
  · rw [show splice (z ∘ some) (z none) = z from funext (by rintro (_|_) <;> rfl)]
    exact (charted_X _).map r.a r.et
  · intro f ne
    obtain ⟨w,e,n⟩ := specialize h f ne
    obtain ⟨j,a,s⟩ := l (aeval (splice w 0)) (.id _ _) (by simp [splice,e])
    exact ⟨j,s,by simp [z,a,splice],by rw [comp_aeval_apply]; simpa [z,a,splice]⟩
  · intro p q k e
    refine r.uniq p q (DFunLike.congr_fun (show p.comp r.a = q.comp r.a from
      algHom_ext ?_)) k.base
    rintro (_|i)
    · exact k.time
    · cases i
      · rename_i i
        exact ((congrArg p (r.eqn i).symm).trans (k.base (y i))).trans (congrArg q (r.eqn i))
      · exact e _

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
