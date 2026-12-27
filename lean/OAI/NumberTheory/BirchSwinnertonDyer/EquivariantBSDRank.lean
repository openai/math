module

public import Mathlib
public import OAI.AlgebraicGeometry.AbelianVariety.TateDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7.P7
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorArtin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.TwistSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7

open Abelian
open scoped TensorProduct

variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module ℂ V]

/-- Euler product of a twist: tensor with the representation
**before** taking inertia invariants. -/
def IsArtinTwist (A : Points K) (τ : Representation ℂ (Galois K) V) (D : EulerProduct K) : Prop :=
  ∀ (v : FinitePrime K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
    ¬ ℓ.val ∣ q v → ∀ H : TateDual A ℓ, IsFactor v (H.ρ.tprod τ) (D v)

private theorem isArtinTwist_iff {A : Points K} {τ : Representation ℂ (Galois K) V}
    {D : EulerProduct K} : IsArtinTwist A τ D ↔ IsTwist A τ D :=
  ⟨fun h v ℓ _ hv H => h v ℓ hv (.ofH1 H), fun h v ℓ _ hv H => h v ℓ hv H.toH1⟩

open BSD BSD.Common

/-- Equivariant BSD rank formula for the Artin twist by τ. The representation ρ is
the natural action on the complexified Mordell–Weil group. -/
theorem equivariant_bsd_rank {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : Points K) (hA : A.IsAV) [FiniteDimensional ℂ V] (τ : Representation ℂ Gal(F/K) V) :
    ∃ ρ : Representation ℂ Gal(F/K) (ℂ ⊗[ℤ] A.pts F),
      (∀ g, ρ g = (A.map g.toAlgHom.toRingHom g.toAlgHom.comp_algebraMap).toIntLinearMap.baseChange ℂ) ∧
      ∀ π : Galois K →* Gal(F/K), (∃ i : F →ₐ[K] AlgebraicClosure K, ∀ σ x, σ (i x) = i (π σ x)) →
        (∃! D, IsArtinTwist A (τ.comp π) D) ∧
        ∀ D, IsArtinTwist A (τ.comp π) D →
          ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s | 1 < s.re ∨ s = 1} ∧
            (∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v => D.factor v s) (L s)) ∧
            analyticOrderAt L 1 = Module.finrank ℂ (τ.IntertwiningMap ρ) := by
  let := Places.canonical K
  let X := hA.av
  refine ⟨X.ptsRep ℂ F, fun _ => rfl, ?_⟩
  intro π hπ
  obtain ⟨i, rfl⟩ := (P8.restriction_iff π).mp hπ
  have h := P8.artin X.spec 1 τ hA (by simp [IsIdempotentElem])
  have twist (D : EulerProduct K) :
      IsArtinTwist A (τ.comp (GalAbs.quotient i).toMonoidHom) D ↔ P8.IsArtin X.spec 1 τ D := by
    rw [isArtinTwist_iff]
    refine (BSD.P7.isTwist_iff X _ (openKer_pull_quotient τ i) D).trans ?_
    rw [P8.isArtin_iff X 1 τ i (by simp [IsIdempotentElem]), map_one]
  refine ⟨(existsUnique_congr twist).mpr h.existsUnique, ?_⟩
  intro D hD
  have hd := (twist D).mp hD
  obtain ⟨_, ⟨L, ha, he, _, hr, _⟩, _⟩ := h.leading D hd
  refine ⟨L, ha, fun s hs => ?_, hr.trans ?_⟩
  · rw [he s hs]
    exact (h.converges D hd s hs).2.2
  · rw [P8.multiplicity_eq X 1 τ, map_one, X.twistMultiplicity_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7

end
