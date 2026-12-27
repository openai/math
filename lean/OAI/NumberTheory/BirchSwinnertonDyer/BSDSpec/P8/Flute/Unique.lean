module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Summand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dense
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.All
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# A model and uniqueness for the Galois representation
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Abelian Trace BSD BSD.Common
open scoped TensorProduct RepNotation

variable {a b : ℕ → ℂ} {V W : Rho (Galois ℚ)}
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]

public lemma Good.congr {v} (h : Good a b V v) (i : V.Iso W) : Good a b W v := by
  intro w
  constructor
  · intro g hg
    rw [← MonoidHom.mem_ker, ← i.ker_eq]
    exact (h w).1 g hg
  · intro g hg
    rw [← (h w).2 g hg]
    obtain ⟨e⟩ := i
    rw [← e.toLinearEquiv.charpoly_conj (V.ρ _)]
    congr 1
    ext x
    obtain ⟨x,rfl⟩ := e.surjective x
    change _ = e.toLinearEquiv (V.ρ _ (e.toLinearEquiv.symm _))
    rw [LinearEquiv.symm_apply_apply]
    exact (e.comm _ x).symm

lemma Rep.soft (h : Rep a b ℓ V) : Soft ℓ V := h.entries

public lemma Rep.congr (h : Rep a b ℓ V) (i : V.Iso W) : Rep a b ℓ W :=
  ⟨h.semisimple.congr i, h.soft.congr i, h.good.mono fun _ hv => hv.congr i⟩

public lemma Rep.unique (h : Rep a b ℓ V) (h' : Rep a b ℓ W) : V.Iso W := by
  refine h.semisimple.iso_of_char_eq h'.semisimple ?_
  let : Places ℚ := .canonical ℚ
  have ev : ∀ᶠ v : FPlace ℚ in cofinite,
      Good a b V v.toPrime ∧ Good a b W v.toPrime :=
    FPlace.equivPrime.injective.tendsto_cofinite.eventually (h.good.and h'.good)
  suffices k : ∀ g, V.char g⁻¹ = W.char g⁻¹ by
    funext g
    simpa using k g⁻¹
  refine (dense_arithFrob ev).induction ?_ ((h.soft.char.comp continuous_inv).isClosed_eq
    (h'.soft.char.comp continuous_inv))
  rintro _ ⟨v,⟨hv,hv'⟩,σ,rfl⟩
  rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc,V.char_conj,W.char_conj,
    ← V.sum_roots, ← W.sum_roots]
  let F := Prolong.canon_arithmetic v
  rw [Rho.roots,Rho.roots,(hv _).2 _ F,(hv' _).2 _ F]

variable (A : AV ℚ) (e : A.spec.Coeff)

public lemma rep_model
    (h : ∀ᶠ v in cofinite, Good a b (model A e ℓ) v) : Rep a b ℓ (model A e ℓ) where
  semisimple := by
    let f := coeffEquiv A.toGS e
    let j : (A.projRep ℓ f).ρ →ᵣ (A.tateRep ℓ).ρ :=
      .ofLinearMap (LinearMap.range (A.actVpC ℓ f)).subtype fun _ _ => rfl
    have ss : (A.tateRep ℓ).Semisimple := A.ρVC_isSemisimple ℓ
    exact (ss.of_injective j Subtype.val_injective).dual
  entries := Soft.dual (A.soft_projRep ℓ _)
  good := h

public lemma Attached.rep_model (he : IsIdempotentElem e)
    (ha : Attached a b A.spec e) : Rep a b ℓ (model A e ℓ) := by
  obtain ⟨V,hV,h⟩ := ha ℓ
  exact Flute.rep_model A e (h.mono fun _ hv => hv.congr ((summand_iff A e ℓ he V).mp hV))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute
