module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Ray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8

open BSD BSD.Common Abelian
open scoped TensorProduct RepNotation

variable {K F T : Type} [Field K] [Field F] [Algebra K F]
variable [AddCommGroup T] [Module ℂ T]
variable (A : AV K) (e : A.spec.Coeff)
variable (τ : Representation ℂ Gal(F/K) T)
variable [FiniteDimensional ℂ T] [NumberField K] [NumberField F] [IsGalois K F]
variable [Places K]

/-! ## Theorem -/

lemma solution (he : IsIdempotentElem e) : Solution A.spec e τ := by
  let j : F →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have he' := he.map (coeffEquiv _)
  have hd := isArtin_iff A e τ j he
  obtain ⟨hL,q,hq,hlog⟩ := BSD.P8.artin A _ he' τ j
  constructor
  · exact A.spec_isAV.eulerOk
  · exact ⟨_, (restriction_iff _).mpr ⟨j,rfl⟩⟩
  · have : Module.Finite ℤ (A.spec.pts F) := A.fg (algebraMap K F)
    infer_instance
  · simp only [hd]; exact existsUnique_eq
  · intro D hD; rw [(hd D).mp hD]
    exact converges_ofCovariant _ (A.twistEuler_good he' (openKer_pull_quotient τ j))
  · intro D hD; rw [(hd D).mp hD, multiplicity_eq]
    exact leading_unique _ _ hL
  · intro D c hD
    rw [(hd D).mp hD, multiplicity_eq, leading_iff]
    rintro ⟨u,hu,hf,rfl⟩
    simp only [zpow_natCast] at hf
    refine ⟨_, fun z hz => (analyticAt_id.pow _).mul (hu z (.inl hz)).1,
      fun z hz => ?_, BSD.P8.artin_phase A _ he' τ j u hu hf⟩
    rw [L_ofCovariant, add_sub_cancel_right]
    exact hf _ hz
  · intro D hD; rw [(hd D).mp hD]
    refine ⟨fun s => q (s-1), fun s _ => (hq _ (Set.mem_univ _)).comp_analyticAt
      (analyticAt_id.fun_sub analyticAt_const), ?_⟩
    intro s hs
    have hs' : 1/2 < (s-1).re := by simp; change 3/2 < s.re at hs; linarith
    dsimp only
    rw [hlog hs', funext (L_ofCovariant _)]
    simp [logDeriv, sub_eq_add_neg, deriv_comp_add_const]
  · intro D hD; rw [(hd D).mp hD, multiplicity_eq]
    obtain ⟨Y,b,hb,h,hr⟩ := A.exists_proj_twistEuler_multiplicity τ he' j
    have hb' := hb.map (coeffEquiv Y.toGS).symm
    refine ⟨Y.spec, _, _, Y.spec_isAV, hb', projectionOk Y _ hb',
      (isProj_iff Y _ hb' _).mpr rfl, ?_, fun s hs => ?_⟩
    · rw [hr, projRank_eq, AlgEquiv.apply_symm_apply]
    · rw [AlgEquiv.apply_symm_apply, L_ofCovariant, L_ofCovariant, h _ (by simp; linarith)]

public theorem artin : Artin := by
  intro K F _ _ _ _ _ _ X b T _ _ _ τ hX hb
  let := Places.canonical K
  exact solution hX.av b τ hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8
