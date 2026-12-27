module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ArtinTwists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianProjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Comparison for Artin twists
-/
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.Common Abelian
open scoped TensorProduct RepNotation

variable {K F T : Type} [Field K] [Field F] [Algebra K F]
variable [AddCommGroup T] [Module ℂ T]
variable (A : AV K) (e : A.spec.Coeff)
variable (τ : Representation ℂ Gal(F/K) T)

/-! ## Points -/

public lemma multiplicity_eq :
    multiplicity A.spec e τ = A.twistMultiplicity (coeffEquiv _ e) τ := by
  let j := LinearEquiv.ofEq _ _ (congrArg LinearMap.range (action_eq _ (algebraMap K F) e))
  unfold multiplicity AV.twistMultiplicity
  exact LinearEquiv.finrank_eq {
    toFun f := ⟨j.toLinearMap ∘ₗ f.val, fun g => LinearMap.ext fun x => Subtype.ext (f.2 g x)⟩
    invFun f := ⟨j.symm.toLinearMap ∘ₗ f.toLinearMap, fun g x =>
      congrArg Subtype.val (DFunLike.congr_fun (f.isIntertwining' g) x)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-! ## Euler comparison -/

-- As for 07.
def tprod_twist
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {G : Type} [Group G]
    (ρ : Representation ℂ G U) (σ : Representation ℂ G W) (χ : G →* ℂ) :
    (ρ.twist χ).tprod σ ≃ᵣ (ρ.tprod σ).twist χ := by
  suffices e : (ρ.twist χ).tprod σ = (ρ.tprod σ).twist χ by
    rw [e]
    exact .refl _
  ext g
  simp [TensorProduct.smul_tmul']

variable [FiniteDimensional ℂ T] [NumberField K] [NumberField F] [IsGalois K F]
variable (i : F →ₐ[K] AlgebraicClosure K)

omit [NumberField K] [NumberField F] in
public lemma restriction_iff (π : Galois K →* Gal(F/K)) :
    Restriction π ↔ ∃ i : F →ₐ[K] AlgebraicClosure K,
      π = (GalAbs.quotient i).toMonoidHom := by
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j, MonoidHom.ext fun σ => AlgEquiv.ext fun x => j.injective <|
      (h σ x).symm.trans (GalAbs.quotient_apply ..).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j, fun _ _ => (GalAbs.quotient_apply ..).symm⟩

variable [Places K]

lemma local_iff (he : IsIdempotentElem e)
    (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (h : ℓ ≠ v.p)
    (H : H1 A.spec ℓ) (f : Polynomial ℂ) :
    let σ := τ.pull (GalAbs.quotient i).toMonoidHom
    (∃ p, H.Pullback p ∧
      ∃ r : Representation ℂ (Galois K) (LinearMap.range (p e)),
        Restricted H.ρ r ∧ IsFactor v.toPrime (r.tprod σ) f) ↔
      f = ofCovariant (A.twistEuler (coeffEquiv _ e) σ) v.toPrime := by
  intro σ
  obtain ⟨p,hp,r,hr,⟨j⟩⟩ := H.exists_range A e
  refine Iff.trans ?_ (isFactor_iff_ofCovariant v ℓ _ h _
    (A.twistEuler_eq_frobPoly (he.map _) (openKer_pull_quotient τ i) v ℓ h)
    ((j.tensorEquiv (.refl σ)).trans (tprod_twist ..)) _)
  constructor
  · rintro ⟨p',hp',r',hr',h'⟩
    obtain rfl := hp.unique hp'
    obtain rfl := hr.unique hr'
    exact h'
  · exact fun h' => ⟨p,hp,r,hr,h'⟩

public lemma isArtin_iff (he : IsIdempotentElem e) (D : EulerProduct K) :
    IsArtin A.spec e τ D ↔
      D = ofCovariant (A.twistEuler (coeffEquiv _ e)
        (τ.pull (GalAbs.quotient i).toMonoidHom)) := by
  constructor
  · intro h
    funext v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    obtain ⟨ℓ,hℓ⟩ := exists_ne v.p
    let := padicComplex ℓ
    obtain ⟨H⟩ := H1.nonempty A ℓ
    exact (local_iff A e τ i he v ℓ hℓ H _).mp
      (h _ ((restriction_iff _).mpr ⟨i,rfl⟩) _ _ (mt (dvd_q_iff v ℓ).mp hℓ) H)
  · rintro rfl π hπ v
    obtain ⟨j,rfl⟩ := (restriction_iff _).mp hπ
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    intro ℓ _ hℓ H
    rw [A.twistEuler_pull_indep _ τ i j]
    exact (local_iff A e τ j he v ℓ (mt (dvd_q_iff v ℓ).mpr hℓ) H _).mpr rfl

/-! ## Leading terms -/

public lemma leading_iff (E : Euler (FPlace K)) (r : ℕ) (c : ℂ) :
    (ofCovariant E).HasLeading r c ↔ HasLead E.L r c := by
  refine ⟨?_, hasLeading_ofCovariant E⟩
  rintro ⟨f,hf,he,hn,ho,rfl⟩
  have hg : AnalyticOnNhd ℂ (fun z => f (z+1)) {z : ℂ | 0 < z.re ∨ z = 0} :=
    fun z hz => (hf _ (by simpa using hz)).comp (analyticAt_id.fun_add analyticAt_const)
  refine HasLead.nat_iff.mpr ⟨_,hg,fun z hz => ?_,fun z hz => hn _ (by simpa),?_,?_⟩
  · rw [he _ (by simp; linarith), L_ofCovariant, add_sub_cancel_right]
  · rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf 1 (.inr rfl))] at ho
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hg 0 (.inr rfl))]
    simpa [iteratedDeriv_comp_add_const]
  · simp [iteratedDeriv_comp_add_const]

public lemma leading_unique (E : Euler (FPlace K)) (r : ℕ) (h : ∃ c, HasLead E.L r c) :
    ∃! c, (ofCovariant E).HasLeading r c := by
  obtain ⟨c,hc⟩ := h
  simp only [leading_iff]
  exact ⟨c, hc, fun _ hd => (hd.unique hc).2⟩

public lemma truncated_eq (S : Finset (FinitePrime K)) (E : Euler (FPlace K)) :
    truncated (ofCovariant E) S = ofCovariant
      (E.without (S.map FPlace.equivPrime.symm.toEmbedding)) := by
  classical
  funext v
  simp only [truncated, ofCovariant, Euler.without_apply, Finset.mem_coe,
    Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  split
  · rw [Euler.reverse_one, Polynomial.one_comp]
  · rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8
