module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Word
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.H1.TateH1
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Weil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny

/-!
First cohomology versus the dual of the Tate representation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
open Abelian
open BSD BSD.Common

variable {ι K : Type} [Field K] [CharZero K]
    (A : ι → GS K) [∀ i, (A i).IsAV] (r : Recipe ι) (d : ℕ)
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

lemma realizes_iff (W : Rho (Galois K)) :
    Realizes (fun i => (A i).spec) r d ℓ W ↔
      Model (fun i => ((A i).tateRep ℓ).dual) r d W := by
  constructor
  · rintro ⟨H,w,c⟩
    have m : Model (fun i => Rho.of (H i).ρ) r d W := ⟨w,c⟩
    exact m.replace (fun i => (H i).iso_dual_tateRep _ ℓ)
  · intro m
    let H i := Classical.choice (H1.nonempty (A i).asAVBundle ℓ)
    have m' : Model (fun i => Rho.of (H i).ρ) r d W :=
      m.replace (fun i => ((H i).iso_dual_tateRep _ ℓ).symm)
    exact ⟨H,m'.word,m'.character⟩

lemma realizes_dual (W : Rho (Galois K))
    (h : Word (fun i => (A i).tateRep ℓ) d W)
    (ht : ∀ g, W.char g = r.trace (fun i n => ((A i).tateRep ℓ).char (g ^ n))) :
    Realizes (fun i => (A i).spec) r d ℓ W.dual := by
  have m : Model (fun i => (A i).tateRep ℓ) r d W := ⟨h,ht⟩
  exact (realizes_iff A r d ℓ _).mpr m.to_dual

lemma polar (B : AV K) :
    ((B.tateRep ℓ).twist (invMonoidHom.comp (cyclo K ℓ))).Iso (B.tateRep ℓ).dual := by
  obtain ⟨H⟩ := H1.nonempty B ℓ
  obtain ⟨e, -⟩ := H.exists_iso B ℓ
  obtain ⟨f,hf⟩ := B.exists_isPolarization
  have t : (B.tateRep ℓ).Iso (B.dual.tateRep ℓ) := ⟨hf.isIsogeny.equivVpC ℓ⟩
  have u : (Rho.of H.ρ).Iso ((B.dual.tateRep ℓ).twist (invCyc K ℓ)) := ⟨e⟩
  have hc : invCyc K ℓ = invMonoidHom.comp (cyclo K ℓ) := by
    ext σ; exact map_inv (cyclo K ℓ) σ
  rw [← hc]
  exact ((t.twist _).trans u.symm).trans (H.iso_dual_tateRep B.toGS ℓ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
