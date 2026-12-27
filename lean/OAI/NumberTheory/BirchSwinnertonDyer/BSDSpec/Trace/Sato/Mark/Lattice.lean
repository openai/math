module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiCoord.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ArchVolume.ArchVolume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Weil

/-!
# Comparison with the specified marking
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark
open BSD Common CategoryTheory Abelian _root_.Matrix Matrix

open Module BettiCoord

variable {K : Type} [Field K] [Algebra K ℂ]
variable (A : AV K) {d : ℕ} (b : A.spec.LieBasis d) (D : InfData ℂ b)

def chart : A.LieOver ℂ ≃ₗ[ℂ] (Fin d → ℂ) := Lie.chart A.toGS b

def bettiBasis : Basis (Fin D.n) ℤ A.betti :=
  ((ArchVolume.basis A b ℂ D).restrictScalars ℤ).map
    (LinearEquiv.ofEq _ _ (ArchVolume.span_basis A b ℂ D))

lemma chart_bettiBasis (j) :
    chart A b ((bettiBasis A b D j).val) = D.P j := by
  rw [bettiBasis, Basis.map_apply]
  change chart A b ((ArchVolume.basis A b ℂ D).restrictScalars ℤ j).val = _
  rw [Basis.restrictScalars_apply, ArchVolume.basis, Basis.map_apply]
  exact (chart A b).apply_symm_apply _

lemma period_eq (x) :
    chart A b (period _ (bettiBasis A b D) x) =
      (Matrix.of fun i j => D.P j i) *ᵥ x := by
  rw [period_apply, map_sum]
  simp only [map_smul, chart_bettiBasis]
  funext i; simp [mulVec, dotProduct, mul_comm]

variable (η : AlgebraicClosure K →ₐ[K] ℂ) (ℓ : Nat.Primes)

lemma bettiT_endpoint [CharZero K] (i) (n) :
    A.mapPts η (A.bettiT η ℓ (bettiBasis A b D i) n) =
      D.exp (((ℓ.val : ℂ)^n)⁻¹ • D.P i) := by
  rw [A.bettiT_apply, ← chart_bettiBasis, ← map_smul]
  exact (ArchVolume.exp_eq A b ℂ D _).symm

variable {η} (M : Mark A.spec η) (ℓ : Nat.Primes)

def eT : (Fin M.n → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] A.Tp ℓ where
  __ := (M.t ℓ).trans (Weil.iT A.toGS ℓ)
  map_smul' a x := Tate.ext (M.linear ℓ a x)

lemma eT_action (g x) :
    eT A M ℓ ((M.rhoZ ℓ g).val *ᵥ x) = A.ρT ℓ g (eT A M ℓ x) :=
  congrArg (Weil.iT _ _) (M.action ℓ g x)

lemma rhoZ_eq [CharZero K] (g) :
    (BettiCoord.rhoZ _ (bettiBasis A M.b M.periods) η ℓ g).val =
      (M.rhoZ ℓ g).val := by
  refine rhoZ_val_eq _ _ _ _ _ _ (eT A M ℓ) (fun i => ?_) (eT_action A M ℓ g)
  refine Tate.ext fun n => A.mapPts_injective η ?_
  rw [bettiT_endpoint]; exact M.endpoint ℓ i n

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark
