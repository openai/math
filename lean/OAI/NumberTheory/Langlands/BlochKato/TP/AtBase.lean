module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spots
public import OAI.NumberTheory.Langlands.SelmerGlobal
public import OAI.NumberTheory.Langlands.PeriodOps
import OAI.NumberTheory.Langlands.ConditionMap

/-!
# Comparison at a p-adic base
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticGeometry.Langlands

open FRep

private theorem galMap_surjective {K L : Type} [Field K] [Field L]
    (b : ClosureHom K L) (h : Function.Surjective b.base) :
    Function.Surjective b.galMap := by
  let e : K ≃+* L := RingEquiv.ofBijective _ ⟨b.base.injective, h⟩
  let c := ClosureHom.of e.symm.toRingHom
  have hb : (ClosureHom.id K).base = (c.comp b).base :=
    RingHom.ext fun x => (e.symm_apply_apply x).symm
  obtain ⟨σ,hσ⟩ := ClosureHom.exists_auto _ _ hb
  rw [ClosureHom.id_comp] at hσ
  intro τ
  refine ⟨c.galMap (σ * τ * σ⁻¹), ?_⟩
  rw [← ClosureHom.comp_galMap_apply, ← hσ, ClosureHom.auto_galMap_apply]
  group

variable {p : ℕ} [Fact p.Prime]

lemma pSpot_resChar : (resChar (pSpot p).Comp).val = p := by
  erw [FinPlace.resChar_comp, pSpot, FinPlace.p_ratEquiv_symm]

abbrev pointGal (p : ℕ) [Fact p.Prime] := pGal _ p pSpot_resChar

theorem pointGal_surjective : Function.Surjective (pointGal p) := by
  let b := pClosure _ p pSpot_resChar
  apply galMap_surjective b
  intro x
  refine (pSpot p).toPlace.denseRange.induction_on x
    (p := fun x => x ∈ Set.range b.base) ?_ ?_
  · exact (isometry_pClosure _ _ _).isClosedEmbedding.isClosed_range
  · exact fun q => ⟨algebraMap ℚ _ q,
      DFunLike.congr_fun (Subsingleton.elim (b.base.comp (algebraMap ℚ _))
        (algebraMap ℚ _)) q⟩

/-- Matching the choice at the p-adic place. -/
def AtBase (b : ClosureHom ℚ ℚ_[p]) : Prop :=
  ∀ g, (pSpot p).loc.galMap g = b.galMap (pointGal p g)

namespace AtBase

variable {b : ClosureHom ℚ ℚ_[p]} (hb : AtBase b)
variable (X : FRep ℚ_[p] (AbsGal ℚ))

include hb

private lemma periods {A : Type} [AddCommGroup A] [Module ℚ_[p] A]
    (σ : Representation ℚ_[p] (Gp p) A) :
    (X.galRes b).periods σ = (X.loc (pSpot p)).periods (σ.comp (pointGal p)) := by
  ext x
  rw [mem_periods, mem_periods, (pointGal_surjective (p := p)).forall]
  simp_rw [diag_apply, ρ_loc, hb _]
  rfl

variable [PeriodRings]

lemma dRadm (h : (X.loc (pSpot p)).DRAdmissible (pointGal p)) :
    (X.galRes b).DRAdmissible (.id _) := by
  rw [DRAdmissible, Admissible, hb.periods]
  exact h

lemma fixed (h : (X.loc (pSpot p)).DCrisFixed (pointGal p) = ⊥) :
    (X.galRes b).DCrisFixed (.id _) = ⊥ := by
  rw [DCrisFixed, DCris, hb.periods]
  exact h

lemma column (z : (X.galRes b).Z1)
    (hz : (X.galRes b).mkH1 z ∈ (X.galRes b).pCondition (.id _) .e) :
    let P := X.loc (pSpot p)
    ∃ y : P.Z1, (∀ g, y g = z (pointGal p g)) ∧
      P.mkH1 y ∈ P.localCondition p .f ∧
      (P.mkH1 y = 0 → (X.galRes b).mkH1 z = 0) := by
  change ∃ y : (X.loc (pSpot p)).Z1, _
  have hm g k : z (pointGal p (g*k)) =
      z (pointGal p g) + (X.loc (pSpot p)).ρ g (z (pointGal p k)) := by
    rw [map_mul, z.map_mul, ρ_loc, hb]
    rfl
  let y : (X.loc (pSpot p)).Z1 := .mk _ hm
    (fun f => (z.continuous f).comp (pClosure _ p pSpot_resChar).galMap.continuous)
  refine ⟨y,fun _ => rfl, ?_, ?_⟩
  · rw [localCondition_at _ pSpot_resChar]
    apply pCondition_e_le_f
    rw [mkH1_mem_pCondition_e] at hz ⊢
    obtain ⟨x,hx⟩ := hz
    refine ⟨x, fun g => ?_⟩
    rw [diag_apply, ρ_loc, hb]
    exact hx (pointGal p g)
  · rw [mkH1_eq_zero, mkH1_eq_zero]
    rintro ⟨x,hx⟩
    simp_rw [ρ_loc, hb _] at hx
    exact ⟨x, fun g => by obtain ⟨k,rfl⟩ := pointGal_surjective g; exact hx k⟩

end AtBase
end OAI.NumberTheory.Langlands.BlochKato.TP
