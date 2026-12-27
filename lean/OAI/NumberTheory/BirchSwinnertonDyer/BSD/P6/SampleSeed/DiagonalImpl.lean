module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Offdiag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Signs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Choice

/-!
# Local compatibility for the sample seeds (proofs)

-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Common Common.Hodge

namespace P6.SampleSeed

variable (Y : SampleSeed) (p : Nat.Primes)

open CategoryTheory Function Module Filter

/-- Both in the line and the potentially toric case compare via the
signed cyclotomic subrepresentations. -/
private lemma diagonal_sign (χ : Gp p →ₜ* ℤ)
    (hd : finrank (Snow p) (Air p (Y.coeff.atPrime p p).V) = 1)
    (h : ∀ ℓ, ∃ i : (signLine p χ ℓ).tateTwist ℓ 1 ⟶ (Y.coeff.atPrime p ℓ).V,
      Injective i.hom ∧
      (ℓ ≠ p → ∀ x, (∀ g : localInertia ℚ_[p], (Y.coeff.atPrime p ℓ).V.ρ g x = x) →
        x ∈ LinearMap.range i.hom)) :
    (Cris.phi (base p) (Y.coeff.atPrime p p).V).charpoly =
    (Y.eulerQ p).map (algebraMap ℚ ℚ_[p]) := by
  obtain ⟨ℓ,hne⟩ := exists_ne p
  obtain ⟨i,hi,hr⟩ := h ℓ
  refine Air.compare p _ i hi (hr hne) (signLine_twist_smooth χ hne 1) ?_ _ (Y.offdiag hne)
  obtain ⟨j,hj,_⟩ := h p
  have hs : Surjective (Air.map p j) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (Air.map_injective hj)
    rw [hd, signLine_twist_dim]
  intro w
  refine ⟨(p : ℚ) ^ (1*w.deg) * (χ w.gal : ℚ), ?_, ?_⟩
  · have he : Air.weil p (Y.coeff.atPrime p p).V w =
        ((p : Snow p) ^ (1*w.deg) * (χ w.gal : Snow p)) • 1 := by
      ext x : 1
      obtain ⟨y,rfl⟩ := hs x
      rw [Air.weil_map, Air.weil_signTwist, map_smul]
      rfl
    rw [he, map_smul, LinearMap.trace_one, hd]
    simp
  · have he : ((signLine p χ ℓ).tateTwist ℓ 1).ρ w.gal =
        ((p : ℚ_[ℓ]) ^ (1*w.deg) * (χ w.gal : ℚ_[ℓ])) • 1 :=
      LinearMap.ext (signLine_twist_ρ χ hne 1 w)
    have hd' : finrank ℚ_[ℓ] ((signLine p χ ℓ).tateTwist ℓ 1) = 1 :=
      finrank_self _
    rw [he, map_smul, LinearMap.trace_one, hd']
    simp

/-- Local compatibility on the diagonal. -/
theorem diagonalProof :
    (Cris.phi (base p) (Y.coeff.atPrime p p).V).charpoly =
    (Y.eulerQ p).map (algebraMap ℚ ℚ_[p]) := by
  rcases Y.signed_or_ell p with ⟨χ,H⟩ | ⟨E,rfl⟩
  · let e := H.iso
    refine diagonal_sign Y p χ ?_ fun ℓ =>
      ⟨(e ℓ).inv, (CRep.repEquivOfIso (e ℓ).symm).injective, fun _ x _ =>
        (CRep.repEquivOfIso (e ℓ).symm).surjective x⟩
    rw [(Air.mapIso p (e p)).finrank_eq, signLine_twist_dim]
  · have K : EllKit p (fun ℓ => ((ell E).coeff.atPrime p ℓ).V) := E.ellKitProof p
    rcases K.cases with H | ⟨χ,H⟩
    · obtain ⟨ℓ,hne⟩ := exists_ne p
      refine Air.compare p _ (𝟙 _) injective_id (fun x _ => ⟨x,rfl⟩)
        (H.smooth ℓ hne) (fun w => ?_) _ ((ell E).offdiag hne)
      obtain ⟨a,h1,h2,_⟩ := H.trace w
      exact ⟨a,h1,h2 ℓ hne⟩
    · refine diagonal_sign (ell E) p χ H.dim fun ℓ => ?_
      obtain ⟨i,f,hi,hx,_,h⟩ := H.seq ℓ
      exact ⟨i,hi,fun hne x h0 => (hx x).mp (h hne x (Eventually.of_forall h0))⟩

end P6.SampleSeed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
