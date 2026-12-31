module

public import OAI.NumberTheory.Langlands.PlacesFrobenius

/-!
# Images of decomposition and inertia groups under restriction
-/

public noncomputable section

open NumberField
namespace OAI.NumberTheory.Langlands.FinPlace

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field M] [NumberField M] [Algebra K L] [Algebra K M]

section

variable (w : FinPlace M) {σ : Gal(M/K)} {τ : Gal(L/K)}
  (f : L →+* M) (hf : ∀ x, f (τ x) = σ (f x))
include hf
omit [NumberField K]

lemma restrict_smul_of_commutes :
    (σ • w).restrict f = τ • w.restrict f := by
  rw [smul_def, smul_def, ← restrict_comp, ← restrict_comp]
  congr 1
  apply DFunLike.ext
  intro x
  apply σ.injective
  change σ (σ.symm (f x)) = σ (f (τ.symm x))
  rw [σ.apply_symm_apply, ← hf, τ.apply_symm_apply]

lemma decomp_of_commutes (h : σ ∈ w.decomp K) :
    τ ∈ (w.restrict f).decomp K := by
  rw [mem_decomp, ← w.restrict_smul_of_commutes f hf, (w.mem_decomp ..).mp h]

lemma inertia_of_commutes (h : σ ∈ w.inertia K) :
    τ ∈ (w.restrict f).inertia K := by
  intro x
  change τ • x - x ∈ (w.restrict f).asIdeal
  rw [mem_restrict, map_sub]
  let F := RingOfIntegers.mapRingHom f
  have e : F (τ • x) = σ • F x := Subtype.ext (hf _)
  rw [e]
  exact h _

end

variable [Algebra L M] [IsScalarTower K L M] [IsGalois K L]
variable (K) {v : FinPlace L} {w : FinPlace M}

private lemma map_restrict_eq (U : Subgroup Gal(M/K)) (V : Subgroup Gal(L/K))
    (R : Subgroup Gal(M/L))
    (le : U.map (AlgEquiv.restrictNormalHom L) ≤ V)
    (hr : U.comap (AlgEquiv.restrictScalarsHom K) = R)
    (hcard : Nat.card U = Nat.card V * Nat.card R) :
    U.map (AlgEquiv.restrictNormalHom L) = V := by
  let f : U →* V := ((AlgEquiv.restrictNormalHom L).comp U.subtype).codRestrict V
    (fun x => le ⟨_, x.property, rfl⟩)
  have ker : Nat.card f.ker ≤ Nat.card R := by
    have hf (x : f.ker) (y : L) : x.val.val (algebraMap L M y) = algebraMap L M y := by
      have e : x.val.val.restrictNormal L = 1 :=
        congrArg Subtype.val (MonoidHom.mem_ker.mp x.property)
      rw [← x.val.val.restrictNormal_commutes, e]
      rfl
    let g (x : f.ker) := AlgEquiv.ofRingEquiv (f := x.val.val.toRingEquiv) (hf x)
    have hg (x : f.ker) : g x ∈ R := by
      rw [← hr]; exact x.val.property
    refine Nat.card_le_card_of_injective (fun x => (⟨g x, hg x⟩ : R)) (fun x y e => ?_)
    have h : g x = g y := congrArg Subtype.val e
    have he := DFunLike.congr_fun h
    exact Subtype.ext (Subtype.ext (DFunLike.ext _ _ he))
  have surj : Function.Surjective f := by
    apply f.surjective_of_card_ker_le_div
    rwa [hcard, Nat.mul_div_cancel_left _ Nat.card_pos]
  refine le.antisymm (fun x hx => ?_)
  obtain ⟨y, hy⟩ := surj ⟨x, hx⟩
  exact ⟨_, y.property, congrArg Subtype.val hy⟩

variable [IsGalois K M] (h : w.restrict (algebraMap L M) = v)

include h

theorem map_decomp :
    (w.decomp K).map (AlgEquiv.restrictNormalHom L) = v.decomp K := by
  have := IsGalois.tower_top_of_isGalois K L M
  refine map_restrict_eq K _ _ (w.decomp L) ?_ rfl ?_
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [← h]
    exact w.decomp_of_commutes _ (σ.restrictNormal_commutes L) hσ
  · rw [card_decomp, card_decomp, card_decomp, ramIdx_tower K h, inertiaDeg_tower K h]
    ac_rfl

theorem map_inertia :
    (w.inertia K).map (AlgEquiv.restrictNormalHom L) = v.inertia K := by
  have := IsGalois.tower_top_of_isGalois K L M
  refine map_restrict_eq K _ _ (w.inertia L) ?_ rfl ?_
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [← h]
    exact w.inertia_of_commutes _ (σ.restrictNormal_commutes L) hσ
  · rw [card_inertia, card_inertia, card_inertia, ramIdx_tower K h]

end OAI.NumberTheory.Langlands.FinPlace
