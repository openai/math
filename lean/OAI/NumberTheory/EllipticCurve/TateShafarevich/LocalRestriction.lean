module

public import OAI.NumberTheory.ShaFiniteness.Descent.Local
import OAI.FieldTheory.IsAlgClosed.TranscendenceBasis
import OAI.NumberTheory.EllipticCurve.TateShafarevich.LocalAlgebraic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Local vanishing with global coefficients

For a locally trivial class, restriction to the absolute Galois group of
a completion is already a coboundary with values in the global geometric
points. We allow any compatible embedding of the algebraic closures.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.LocalWitness

open OAI.NumberTheory.RankCircuits EC Galois Descent Descent.Frame
open IsDedekindDomain _root_.NumberField
open scoped Classical

variable {W : WeierstrassCurve ℚ} {E : Geo}

private lemma change_embedding (i j : Qbar →ₐ[ℚ] ℂ) :
    ∃ τ : Gal(Qbar/ℚ), ∀ x, i (τ x) = j x := by
  let := i.toRingHom.toAlgebra
  exact ⟨j.restrictNormal' Qbar, j.restrictNormal_commutes Qbar⟩

private lemma alg_le_range (j : Qbar →ₐ[ℚ] ℂ) : alg ≤ j.fieldRange := by
  let e := IsAlgClosure.equiv ℚ Qbar (algebraicClosure ℚ ℂ)
  obtain ⟨τ, hτ⟩ := change_embedding j (alg.val.comp e.toAlgHom)
  intro x hx
  refine ⟨τ (e.symm ⟨x, hx⟩), ?_⟩
  exact (hτ _).trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))

private lemma coboundary (F : Frame W E.toModel) (a : cocycles W ℚ Qbar)
    {P : Pt} (hp : P ∈ Algebraic E) :
    ∃ Q : Points W Qbar, ∀ g : AutC, E.auto g P + F.liftZ base a g = P →
      a.val (restrict base g) = act W (restrict base g) Q - Q := by
  obtain ⟨Q, hQ⟩ := F.exists_inclPt base (-P)
    (Defined.mono (alg_le_range base) ((Algebraic E).neg_mem hp))
  refine ⟨Q, fun g hg => ?_⟩
  rw [← act_eq_galois]
  apply F.inclPt_injective base.toRingHom
  change F.inclPt _ (evalZ (restrict base g) a) = _
  erw [← liftZ_apply, map_sub, inclPt_cov _ _ _ g (restrict_spec base g),
    hQ, map_neg, sub_neg_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq, add_comm]
  exact hg

variable {L : Type} [Field L]

/-- Lift each local automorphism to the ambient field. The choice of embedding
of the global algebraic closure changes the coboundary witness by a cocycle value. -/
private lemma transfer (a : cocycles W ℚ Qbar) (u : L →+* ℂ)
    (b : Qbar →+* AlgebraicClosure L) (r : Gal(AlgebraicClosure L/L) → Gal(Qbar/ℚ))
    (hr : ∀ σ x, b (r σ x) = σ (b x))
    (Q : Points W Qbar) (hQ : ∀ g : AutC, (∀ x, g (u x) = u x) →
      a.val (restrict base g) = act W (restrict base g) Q - Q) :
    ∃ R : Points W Qbar, ∀ σ, a.val (r σ) = act W (r σ) R - R := by
  let := u.toAlgebra
  let i : AlgebraicClosure L →ₐ[L] ℂ := IsAlgClosed.lift
  obtain ⟨τ, hτ⟩ := change_embedding (i.toRingHom.comp b).toRatAlgHom base
  change ∀ x, i (b (τ x)) = base x at hτ
  refine ⟨act W τ Q - a.val τ, fun σ => ?_⟩
  obtain ⟨g, hg⟩ := OAI.FieldTheory.IsAlgClosed.exists_algEquiv_of_isAlgebraic i
    (i.comp σ.toAlgHom)
  let s := restrict base g.toRingEquiv
  have he : r σ * τ = τ * s := by
    apply AlgEquiv.ext
    intro x
    apply b.injective
    apply i.injective
    change i (b (r σ (τ x))) = i (b (τ (s x)))
    rw [hr, hτ, show i (σ (b (τ x))) = g (i (b (τ x))) from (hg _).symm, hτ]
    exact (restrict_spec base g.toRingEquiv x).symm
  have hs : a.val s = act W s Q - Q := hQ g.toRingEquiv g.commutes
  have hc := congrArg a.val he
  rw [a.property.2, a.property.2, hs, map_sub] at hc
  rw [map_sub, ← act_mul, he, act_mul]
  exact (eq_sub_of_add_eq hc).trans (by abel)

variable [W.IsElliptic] (a : cocycles W ℚ Qbar) (ha : mkH a ∈ Sha W)
include ha

/-- The restricted cocycle is a coboundary in the original coefficients at infinity. -/
public theorem atInfinity (v : InfinitePlace ℚ) (b : Qbar →+* AlgebraicClosure v.Completion)
    (r : Gal(AlgebraicClosure v.Completion/v.Completion) → Gal(Qbar/ℚ))
    (hr : ∀ σ x, b (r σ x) = σ (b x)) :
    ∃ R : Points W Qbar, ∀ σ, a.val (r σ) = act W (r σ) R - R := by
  obtain ⟨E, ⟨F⟩⟩ := exists_frame W
  obtain ⟨T, hT⟩ := F.liftZ_twist a ha
  obtain ⟨P, hp, hP⟩ := realPlace T
  obtain ⟨Q, hQ⟩ := coboundary F a hp
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal v)
  refine transfer a (Complex.ofRealHom.comp e.toRingHom) b r hr Q fun g hg => hQ g ?_
  rw [← hT]
  apply hP
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact hg y

/-- The restricted cocycle is a coboundary in the original coefficients at every finite place. -/
public theorem atFinite (v : HeightOneSpectrum (𝓞 ℚ))
    (b : Qbar →+* AlgebraicClosure (v.adicCompletion ℚ))
    (r : Gal(AlgebraicClosure (v.adicCompletion ℚ)/v.adicCompletion ℚ) → Gal(Qbar/ℚ))
    (hr : ∀ σ x, b (r σ x) = σ (b x)) :
    ∃ R : Points W Qbar, ∀ σ, a.val (r σ) = act W (r σ) R - R := by
  obtain ⟨p, rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.surjective v
  obtain ⟨E, ⟨F⟩⟩ := exists_frame W
  obtain ⟨T, hT⟩ := F.liftZ_twist a ha
  obtain ⟨e⟩ : Nonempty (Pad p) := inferInstance
  obtain ⟨P, hp, hP⟩ := finitePlace T e
  obtain ⟨Q, hQ⟩ := coboundary F a hp
  let d := (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toAlgEquiv.toRingEquiv
  refine transfer a ((padMap e).toRingHom.comp d.toRingHom) b r hr Q fun g hg => hQ g ?_
  rw [← hT]
  apply hP
  apply fixes_padQ.mpr
  intro x
  obtain ⟨y, rfl⟩ := d.surjective x
  exact hg y

end OAI.NumberTheory.ShaFiniteness.LocalWitness
