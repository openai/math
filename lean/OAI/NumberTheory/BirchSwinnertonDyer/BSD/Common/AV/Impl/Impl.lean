module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Projection
public import Mathlib.RepresentationTheory.Character
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Character

/-!
# Further properties of twists

Unit projector; invariance under conjugacy of projector or change of finite-level
inflation map; reality.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct RepNotation

namespace BSD.Common.AV.Impl

variable {K : Type} [Field K] [NumberField K] [Places K]
variable (A : AV K) {e : ℂ ⊗[ℤ] End A.toGS}
variable {T : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]

section

variable {τ : Representation ℂ (GalAbs K) T}

public theorem twistEuler_one_eq_frobPoly (hτ : IsOpen (τ.ker : Set (GalAbs K)))
    (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (h : ℓ ≠ v.p) :
    A.twistEuler 1 τ v = frobPoly true ((A.dual.ρVC ℓ).tprod τ) v := by
  rw [twistEuler_eq_frobPoly A IsIdempotentElem.one hτ v ℓ h, A.dualCoeff_one]
  refine frobPoly_equiv true ?_ v
  exact Representation.Equiv.tensorEquiv (rangeRep.equivFull (map_one _)) (.refl _)

public theorem twistEuler_one_trivial :
    A.twistEuler 1 (Representation.trivial ℂ _ ℂ) = A.euler := by
  suffices h : A.twistEuler 1 (Representation.trivial ℂ _ ℂ) = A.dual.euler from
    h.trans A.isogenous_dual.euler_eq.symm
  funext v
  let := padicComplex (auxPrime v)
  unfold twistEuler
  rw [dualCoeff_one]
  change _ = frobPoly true (A.dual.ρVC (auxPrime v)) v
  refine frobPoly_equiv true ?_ v
  exact (Representation.TensorProduct.rid ℂ _).trans (rangeRep.equivFull (map_one _))

variable (e) in
public theorem twistEuler_equiv {T' : Type*} [AddCommGroup T'] [Module ℂ T'] [FiniteDimensional ℂ T']
    {τ' : Representation ℂ (GalAbs K) T'} (h : τ ≃ᵣ τ') :
    A.twistEuler e τ = A.twistEuler e τ' := by
  funext v
  let := padicComplex (auxPrime v)
  refine frobPoly_equiv true ?_ v
  exact Representation.Equiv.tensorEquiv (.refl _) h

private def ofEnd {V : Type*} [AddCommGroup V] [Module ℂ V] (f g : Module.End ℂ V)
    (hf : f * g = 1) (hg : g * f = 1) : V ≃ₗ[ℂ] V :=
  _root_.LinearEquiv.ofLinearMap f g hf hg

private def conjugateEquiv {e' : ℂ ⊗[ℤ] End A.toGS}
    (u : (ℂ ⊗[ℤ] End A.toGS)ˣ) (h : ↑u * e = e' * ↑u)
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    A.dual.projρVC ℓ (A.dualCoeff e') ≃ᵣ A.dual.projρVC ℓ (A.dualCoeff e) := by
  let r := A.dual.actVpC ℓ
  let j : A.dual.ρVC ℓ ≃ᵣ A.dual.ρVC ℓ :=
    .ofLinearEquiv (ofEnd (r (A.dualCoeff ↑u)) (r (A.dualCoeff ↑u⁻¹))
      (by rw [← map_mul, ← dualCoeff_mul, Units.inv_mul, dualCoeff_one, map_one])
      (by rw [← map_mul, ← dualCoeff_mul, Units.mul_inv, dualCoeff_one, map_one]))
      (GS.actVpC_comm ℓ _)
  refine rangeRep.congr j ?_
  intro x
  change (r (A.dualCoeff ↑u) * r (A.dualCoeff e')) x =
    (r (A.dualCoeff e) * r (A.dualCoeff ↑u)) x
  rw [← map_mul, ← map_mul r, ← dualCoeff_mul, ← dualCoeff_mul, h]

variable (τ) in
public theorem twistEuler_conj {e' : ℂ ⊗[ℤ] End A.toGS}
    (u : (ℂ ⊗[ℤ] End A.toGS)ˣ) (h : ↑u * e = e' * ↑u) :
    A.twistEuler e τ = A.twistEuler e' τ := by
  funext v
  let := padicComplex (auxPrime v)
  refine frobPoly_equiv true ?_ v
  exact (conjugateEquiv A u h _).symm.tensorEquiv (.refl _)

end

section

variable {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
variable (τ : Representation ℂ Gal(F/K) T)

omit [Places K] [FiniteDimensional ℂ T] in
public theorem openKer_pull_quotient (i : F →ₐ[K] AlgebraicClosure K) :
    IsOpen ((τ.pull (GalAbs.quotient i).toMonoidHom).ker : Set (GalAbs K)) := by
  refine Subgroup.isOpen_mono ?_ (GalAbs.quotient_openKer i)
  intro g hg
  change GalAbs.quotient i g = 1 at hg
  change τ (GalAbs.quotient i g) = 1
  rw [hg, map_one]

omit [NumberField F] in
variable (e) in
public theorem twistEuler_pull_indep (i j : F →ₐ[K] AlgebraicClosure K) :
    A.twistEuler e (τ.pull (GalAbs.quotient i).toMonoidHom) =
      A.twistEuler e (τ.pull (GalAbs.quotient j).toMonoidHom) := by
  obtain ⟨σ,hσ⟩ := GalAbs.quotient_conj j i
  refine twistEuler_equiv A e (.ofLinearEquiv
    (ofEnd (τ σ) (τ σ⁻¹) (by rw [← map_mul]; simp) (by rw [← map_mul]; simp)) ?_)
  intro g x
  change (τ σ * τ (GalAbs.quotient i g)) x = (τ (GalAbs.quotient j g) * τ σ) x
  rw [hσ, ← map_mul, ← map_mul, inv_mul_cancel_right]

end

section

variable {R k k' : Type} [Field R] [Field k] [Field k'] [CharZero k']
variable [a : Algebra R k] [b : Algebra R k'] [c : Algebra k k']
variable {X : Type} [AddCommGroup X] [Module R X] [FiniteDimensional R X]
variable {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable {V' : Type} [AddCommGroup V'] [Module k' V'] [FiniteDimensional k' V']
variable {G : Type} [Group G] [Finite G]

/-- Base-change covariance in a tower, for a tensor representation. -/
theorem map_tensor_frobPoly
    (ρ : Representation R (GalAbs K) X)
    (res : GalAbs K →* G)
    (τ : Representation k G V) (τ' : Representation k' G V')
    (hab : ∀ x : R, algebraMap R k' x = algebraMap k k' (algebraMap R k x))
    (h : ∀ g, algebraMap k k' (τ.character g) = τ'.character g)
    (v : FPlace K) :
    (frobPoly (V := (k ⊗[R] X) ⊗[k] V) true ((ρ.baseChange k).tprod (τ.pull res)) v).map (algebraMap k k') =
      frobPoly (V := (k' ⊗[R] X) ⊗[k'] V') true ((ρ.baseChange k').tprod (τ'.pull res)) v := by
  let := IsScalarTower.of_algebraMap_eq hab
  have ht : (τ.baseChange k').character = τ'.character := by
    funext g
    rw [Representation.character_baseChange, h]
  obtain ⟨eτ⟩ := Representation.equiv_of_character_eq ht
  rw [← frobPoly_baseChange]
  refine frobPoly_equiv true ?_ v
  exact (Representation.baseChangeTprod k' _ _).trans
    ((ρ.baseChangeBaseChange k k').tensorEquiv (eτ.pullEquiv res))

end

public theorem twistEuler_one_map
    {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    {V V' : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
    (τ : Representation ℂ Gal(F/K) V)
    (σ : Representation ℂ Gal(F/K) V')
    (i : F →ₐ[K] AlgebraicClosure K)
    (f : ℂ →+* ℂ) (h : ∀ g, f (τ.character g) = σ.character g)
    (v : FPlace K) :
    (A.twistEuler 1 (τ.pull (GalAbs.quotient i).toMonoidHom) v).map f =
      A.twistEuler 1 (σ.pull (GalAbs.quotient i).toMonoidHom) v := by
  let ℓ := auxPrime v
  let a := padicComplex ℓ
  let b := (f.comp (algebraMap ℚ_[ℓ] ℂ)).toAlgebra
  let t := @twistEuler_one_eq_frobPoly _ _ _ _ A _ _ _ _ _ (openKer_pull_quotient τ i)
    v ℓ a (auxPrime_ne v)
  let s := @twistEuler_one_eq_frobPoly _ _ _ _ A _ _ _ _ _ (openKer_pull_quotient σ i)
    v ℓ b (auxPrime_ne v)
  refine (congrArg (Polynomial.map _) t).trans (Eq.trans ?_ s.symm)
  exact map_tensor_frobPoly (a := a) (b := b) (c := f.toAlgebra)
    (A.dual.ρV ℓ) (GalAbs.quotient i).toMonoidHom τ σ (fun _ => rfl) h v

public theorem twistEuler_one_isReal {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : Representation ℂ (GalAbs K) V} (hτ : IsOpen (τ.ker : Set (GalAbs K)))
    (h : ∀ g, starRingEnd ℂ (τ.character g) = τ.character g) :
    (A.twistEuler 1 τ).IsReal := by
  revert h
  refine via_finite hτ ?_
  intro F _ _ _ _ σ i h
  have h' (g) : starRingEnd ℂ (σ.character g) = σ.character g := by
    obtain ⟨x,rfl⟩ := GalAbs.quotient_surjective i g
    exact h x
  exact fun v => twistEuler_one_map A σ σ i _ h' v

end BSD.Common.AV.Impl

end OAI.NumberTheory.BirchSwinnertonDyer
