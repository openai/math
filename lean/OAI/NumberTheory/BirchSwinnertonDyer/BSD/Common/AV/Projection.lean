module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Reduction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Induce
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor

/-!
# Euler product compatibility; reduction to ℚ

The twisted Euler product agrees prime-by-prime with that of the projector over K, with
full ℓ/embedding flexibility and including bad primes. The further reduction to ℚ is by
a restriction-of-scalars induction formula.

Combined reduction: `AV.Reduction.matching`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct

namespace BSD.Common.AV

variable {K : Type} [Field K] [NumberField K] [Places K]
variable (A : AV K) {e : ℂ ⊗[ℤ] End A.toGS}

section

variable (k : Type) [Field k] [NumberField k] [Places k] [Algebra k K]

/-- Restriction of scalars on projected Euler products. -/
theorem projEuler_res (he : IsIdempotentElem e) :
    (A.res k).projEuler (A.resCoeff k e) = (A.projEuler e).induce k := by
  funext v
  let := padicComplex (auxPrime v)
  let i : AlgebraicClosure k →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨h⟩ := A.projρVC_resCoeff (auxPrime v) i he
  have hf := frobPoly_equiv
    (V := LinearMap.range ((A.res k).actVpC (auxPrime v) (A.resCoeff k e)))
    (W := Representation.coindV (GalAbs.restrict i).toMonoidHom (A.projρVC (auxPrime v) e))
    true h v
  refine hf.trans ?_
  rw [frobPoly_coind]
  refine Finset.prod_congr rfl fun w _ => congrArg _ ?_
  symm
  apply A.eulerCompatible.proj_eq_frobPoly he
  rw [← w.val.p_below k, w.property]
  exact auxPrime_ne v

end

variable {T : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]

namespace Reduction

variable {A}
variable {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
variable {τ : Representation ℂ Gal(F/K) T} (R : Reduction A τ)
variable (he : IsIdempotentElem e)
variable (i : F →ₐ[K] AlgebraicClosure K)

local notation "σ" => τ.pull (ContinuousMonoidHom.toMonoidHom (GalAbs.quotient i))
local notation "B" => AV.dual (Reduction.X R)
local notation "b" => Reduction.coeff R e
local notation "Y" => AV.res ℚ B
local notation "c" => GS.resCoeff ℚ (AV.toGS B) b

include he

theorem frob
    (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (h : ℓ ≠ v.p) :
    (B).projEuler b v =
      frobPoly (V := LinearMap.range (A.dual.actVpC ℓ (A.dualCoeff e)) ⊗[ℂ] T)
        true ((A.dual.projρVC ℓ (A.dualCoeff e)).tprod σ) v := by
  rw [(B).eulerCompatible.proj_eq_frobPoly (R.coeff_idem he) v ℓ h]
  obtain ⟨j⟩ := R.tate i ℓ he
  exact frobPoly_equiv true j.symm v

/-- Local factors agree. -/
theorem euler :
    A.twistEuler e σ = (B).projEuler b := by
  funext v
  let := padicComplex (auxPrime v)
  exact (R.frob he i v (auxPrime v) (auxPrime_ne v)).symm

/-- Simultaneous reduction of Euler product and point rank to ℚ by a specified projector. -/
theorem matching :
    IsIdempotentElem c ∧
      (A.twistEuler e σ).induce ℚ = (Y).projEuler c ∧
      (∀ z : ℂ, 1/2 < z.re → (A.twistEuler e σ).L z = ((Y).projEuler c).L z) ∧
      A.twistMultiplicity e τ = (Y).projRank c := by
  have hb := R.coeff_idem he
  rw [R.euler he i, (B).projEuler_res ℚ hb]
  refine ⟨hb.map _, rfl, fun z hz => ?_, ?_⟩
  · exact (((B).eulerCompatible.proj_good hb).L_induce ℚ (by linarith)).symm
  · exact (R.point he).trans ((B).projRank_res b).symm

end Reduction

namespace Impl

section

variable {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
variable (τ : Representation ℂ Gal(F/K) T)

theorem exists_proj_twistEuler_multiplicity (he : IsIdempotentElem e)
    (i : F →ₐ[K] AlgebraicClosure K) :
    ∃ (Y : AV ℚ) (b : ℂ ⊗[ℤ] End Y.toGS), IsIdempotentElem b ∧
      (∀ z : ℂ, 1/2 < z.re →
        (A.twistEuler e (τ.pull (GalAbs.quotient i).toMonoidHom)).L z = (Y.projEuler b).L z) ∧
      A.twistMultiplicity e τ = Y.projRank b :=
  let h := (Reduction.choose A τ).matching he i
  ⟨_, _, h.1, h.2.2⟩

end

variable {τ : Representation ℂ (GalAbs K) T}

omit [Places K] [FiniteDimensional ℂ T] in
@[elab_as_elim] theorem via_finite {P : Representation ℂ (GalAbs K) T → Prop}
    (hτ : IsOpen (τ.ker : Set (GalAbs K)))
    (h : ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
      (τ' : Representation ℂ Gal(F/K) T) (i : F →ₐ[K] AlgebraicClosure K),
      P (τ'.pull (GalAbs.quotient i).toMonoidHom)) : P τ := by
  obtain ⟨F, σ, hσ⟩ := GalAbs.exists_factor τ hτ
  have : NumberField F := NumberField.of_module_finite K F
  rw [hσ]
  exact h F σ F.val

theorem twistEuler_good (he : IsIdempotentElem e) (hτ : IsOpen (τ.ker : Set (GalAbs K))) :
    (A.twistEuler e τ).Good (-1/2) := by
  refine via_finite hτ ?_
  intro F _ _ _ _ σ i
  let R := Reduction.choose A σ
  rw [R.euler he i]
  exact R.X.dual.eulerCompatible.proj_good (R.coeff_idem he)

theorem exists_proj_twistEuler (he : IsIdempotentElem e) (hτ : IsOpen (τ.ker : Set (GalAbs K))) :
    ∃ (Y : AV ℚ) (b : ℂ ⊗[ℤ] End Y.toGS), IsIdempotentElem b ∧
      ∀ z : ℂ, 1/2 < z.re → (A.twistEuler e τ).L z = (Y.projEuler b).L z := by
  refine via_finite hτ ?_
  intro F _ _ _ _ σ i
  obtain ⟨Y,b,hb,h,-⟩ := exists_proj_twistEuler_multiplicity A σ he i
  exact ⟨Y,b,hb,h⟩

theorem twistEuler_eq_frobPoly (he : IsIdempotentElem e) (hτ : IsOpen (τ.ker : Set (GalAbs K)))
    (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (h : ℓ ≠ v.p) :
    A.twistEuler e τ v =
      frobPoly (V := LinearMap.range (A.dual.actVpC ℓ (A.dualCoeff e)) ⊗[ℂ] T)
        true ((A.dual.projρVC ℓ (A.dualCoeff e)).tprod τ) v := by
  refine via_finite hτ ?_
  intro F _ _ _ _ σ i
  let R := Reduction.choose A σ
  rw [R.euler he i]
  exact R.frob he i v ℓ h

theorem twistEuler_algebraic (he : IsIdempotentElem e) (hτ : IsOpen (τ.ker : Set (GalAbs K)))
    (v : FPlace K) (i : ℕ) :
    IsAlgebraic ℚ ((A.twistEuler e τ v).coeff i) := by
  refine via_finite hτ ?_
  intro F _ _ _ _ σ j
  let R := Reduction.choose A σ
  rw [R.euler he j]
  exact R.X.dual.eulerCompatible.proj_algebraic (R.coeff_idem he) v i

end Impl

end BSD.Common.AV

end OAI.NumberTheory.BirchSwinnertonDyer
