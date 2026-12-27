module

public import OAI.NumberTheory.EllipticCurve.TateShafarevich.LocallyTrivialClasses
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

noncomputable section

namespace OAI.NumberTheory.EllipticCurve.TateShafarevich

open WeierstrassCurve.Affine IsDedekindDomain NumberField
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic
open scoped Classical NumberField

variable {E : WeierstrassCurve ℚ} {z : Cochain E}

/-- Local triviality is unchanged if we identify two models of a completion. -/
private lemma transport {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (e : K ≃+* L) (h : IsCoboundaryOver E z K) : IsCoboundaryOver E z L := by
  let t := IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure L) e
  let u : AlgebraicClosure K ≃ₐ[ℚ] AlgebraicClosure L :=
    { t with
      commutes' := fun x => DFunLike.congr_fun (Subsingleton.elim
        (t.toRingHom.comp (algebraMap ℚ _)) (algebraMap ℚ _)) x }
  intro j
  obtain ⟨P, hP⟩ := h (u.symm.toAlgHom.comp j)
  refine ⟨Point.map u.toAlgHom P, fun σ τ hστ => ?_⟩
  let σ' : Gal(AlgebraicClosure K/K) :=
    { (t.trans σ.toRingEquiv).trans t.symm with
      commutes' := fun x => by
        change t.symm (σ (t (algebraMap K _ x))) = _
        apply t.injective
        rw [RingEquiv.apply_symm_apply]
        simp only [t, IsAlgClosure.equivOfEquiv_algebraMap, AlgEquiv.commutes] }
  have c : ∀ x, (u.symm.toAlgHom.comp j) (τ x) = σ' ((u.symm.toAlgHom.comp j) x) := by
    intro x
    change u.symm (j (τ x)) = u.symm (σ (u (u.symm (j x))))
    rw [hστ, AlgEquiv.apply_symm_apply]
  have h' := congrArg (Point.map (W' := E.toAffine) u.toAlgHom) (hP σ' τ c)
  have h1 : u.toAlgHom.comp (u.symm.toAlgHom.comp j) = j :=
    AlgHom.ext fun x => u.apply_symm_apply (j x)
  have h2 : u.toAlgHom.comp (σ'.toAlgHom.restrictScalars ℚ) =
      (σ.toAlgHom.restrictScalars ℚ).comp u.toAlgHom :=
    AlgHom.ext fun x => u.apply_symm_apply (σ (u x))
  erw [map_sub (Point.map (W' := E.toAffine) u.toAlgHom), Point.map_map, Point.map_map, h1, h2, ← Point.map_map] at h'
  exact h'

private lemma split_iff (K : Type) [Field K] [CharZero K] :
    Split E z K ↔ IsCoboundaryOver E z K := by
  refine forall_congr' fun j => exists_congr fun P => forall_congr' fun σ =>
    forall_congr' fun τ => ?_
  exact imp_congr (forall_congr' fun _ => eq_comm) Iff.rfl

private lemma local_iff :
    IsLocallyTrivialCocycle E z ↔ IsSha E z := by
  constructor
  · rintro ⟨hc, hz, hi, hf⟩
    refine ⟨hc, hz, (split_iff _).mpr ?_, fun p => (split_iff _).mpr ?_⟩
    · let v : InfinitePlace ℚ := default
      exact transport (InfinitePlace.Completion.ringEquivRealOfIsReal
        (IsTotallyReal.isReal v)) (hi v)
    · exact transport (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toAlgEquiv.toRingEquiv (hf _)
  · intro h
    refine ⟨h.continuous, h.cocycle, fun v => ?_, fun v => ?_⟩
    · exact transport (InfinitePlace.Completion.ringEquivRealOfIsReal
        (IsTotallyReal.isReal v)).symm ((split_iff _).mp h.real)
    · obtain ⟨p, rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.surjective v
      exact transport (Padic.adicCompletionEquiv (𝓞 ℚ) p).toAlgEquiv.toRingEquiv
        ((split_iff _).mp (h.padic p))

/-- The two quotients use identical cocycles and global coboundaries. -/
public def allPlacesEquiv (E : WeierstrassCurve ℚ) : LocallyTrivialClasses E ≃ Sha E :=
  Quot.congr ((Equiv.refl (Cochain E)).subtypeEquiv (fun _ => local_iff)) (fun _ _ => Iff.rfl)

end OAI.NumberTheory.EllipticCurve.TateShafarevich
