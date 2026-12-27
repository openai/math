module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiCoord.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny

/-!
# Existence of marking from any polarization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open BSD Common CategoryTheory Abelian _root_.Matrix Matrix

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]

namespace Mark
open BettiCoord

variable (A : AV K) {d : ℕ} (b : A.spec.LieBasis d) (D : InfData ℂ b)
variable (η : AlgebraicClosure K →ₐ[K] ℂ)
variable (u : A.Hom A.dual)

def ofPolarization (h : AV.IsPolarization u) : Mark A.spec η where
  d := d
  b := b
  periods := D
  t ℓ := (BettiCoord.t _ (bettiBasis A b D) η ℓ).toAddEquiv.trans (Weil.iT _ ℓ).symm
  linear ℓ a x r :=
    congrArg (fun y : A.Tp ℓ => y r) (map_smul (BettiCoord.t _ (bettiBasis A b D) η ℓ) a x)
  endpoint ℓ j r := by
    change A.mapPts η (BettiCoord.t _ (bettiBasis A b D) η ℓ (Pi.single j 1) r) = _
    rw [t_single, bettiT_endpoint]
  rhoZ := BettiCoord.rhoZ _ (bettiBasis A b D) η
  action ℓ g x := congrArg (Weil.iT _ ℓ).symm (t_action _ (bettiBasis A b D) η ℓ g x)
  form := tensor A A u (bettiBasis A b D) (bettiBasis A b D)
  skew := tensor_skew _ _ η default _ h
  nondeg := tensor_det _ _ _ _ η default _ h.isIsogeny
  simil ℓ g := tensor_simil _ _ _ _ _ η ℓ g

end Mark

lemma mark_exists (A : Points K) (h : A.IsAV) (η : AlgebraicClosure K →ₐ[K] ℂ) :
    Nonempty (Mark A η) := by
  let b := Lie.ofBasis h.av.toGS (Module.finBasis K _)
  obtain ⟨D⟩ := ArchVolume.ex h.av b ℂ
  obtain ⟨u,hu⟩ := h.av.exists_isPolarization
  exact ⟨Mark.ofPolarization h.av b D η u hu⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
