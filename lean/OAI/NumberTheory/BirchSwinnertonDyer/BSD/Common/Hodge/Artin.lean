module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Functor

/-!
# Smooth representations

Their potential crystalline module is just extension of scalars to Snow,
with tautological Weil action.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Function Module Filter Topology TensorProduct

variable (p : Nat.Primes) (V : CRep ℚ_[p] (Gp p))
  (hV : ∀ᶠ g in 𝓝 1, V.ρ g = 1)

variable {p V} in
lemma IsPCris.artin [Module.Finite ℚ_[p] V] (hv : ∀ᶠ g in 𝓝 1, V.ρ g = 1) :
    IsPCris p V := by
  obtain ⟨K,_,e⟩ := (base p).exists_range_res _ (V.ρ.ker.isOpen_of_mem_nhds hv)
  rw [Base.res_base] at e
  refine ⟨K, inferInstanceAs (Module.Finite ℚ_[p] V), fun v => ?_⟩
  rw [← one_smul (BDR p) (Periods.pure p _ v)]
  refine D.smul_mem_span _ _ _ ⟨fun g => ?_, fun _ => (BDR.cris p).algebraMap_mem _⟩
    (BDR.cris p).one_mem
  have hg : (V.res K.iota).ρ g = 1 :=
    show K.iota g ∈ V.ρ.ker by rw [← e]; exact ⟨g,rfl⟩
  rw [Periods.gal_pure, hg, End.one_apply]

namespace Air

include hV in
/-- Pure vectors are smooth on a smooth representation. -/
def artin : V →ₗ[ℚ_[p]] Air p V where
  toFun x :=
    ⟨Periods.pure p _ x,
      hV.mono fun g h => by rw [Periods.gal_pure, h, End.one_apply],
      fun _ => (BDR.cris p).algebraMap_mem _⟩
  map_add' _ _ := ext (map_add _ _ _)
  map_smul' _ _ := ext (map_smul _ _ _)

lemma val_artin (x : V) : (artin p V hV x).val = Periods.pure p V x := rfl

lemma gal_artin (g : Gp p) (x : V) :
    gal p V g (artin p V hV x) = artin p V hV (V.ρ g x) :=
  ext (Periods.gal_pure _ _ _ _)

variable [Module.Finite ℚ_[p] V]

lemma phi_artin (x : V) : phi p V (artin p V hV x) = artin p V hV x :=
  ext (Periods.ext fun _ => BDR.phi_padic _)

lemma zpow_phi_artin (i : ℤ) (x : V) :
    (phi p V ^ i) (artin p V hV x) = artin p V hV x := by
  induction i using int_induction with
  | h => rw [zpow_zero]; rfl
  | hs i =>
    rw [add_comm, zpow_add, zpow_one, LinearEquiv.mul_apply]
    nth_rw 4 [← phi_artin]
    rw [(phi p V).injective.eq_iff]

lemma weil_artin (w : WeilP p) (x : V) :
    weil p V w (artin p V hV x) = artin p V hV (V.ρ w.gal x) := by
  rw [weil_apply, zpow_phi_artin, gal_artin]

lemma injective_artinBaseChange :
    Injective ((artin p V hV).liftBaseChange (Snow p)) := by
  let b := finBasis ℚ_[p] V
  apply LinearMap.injective_of_linearIndependent (b.baseChange (Snow p)).span_eq
  rw [← linearIndependent_val_iff]
  convert (Periods.pureBasis b).linearIndependent using 1
  funext i
  rw [comp_apply, Basis.baseChange_apply, LinearMap.liftBaseChange_tmul, one_smul,
    val_artin, Periods.pureBasis_apply]

lemma bijective_artinBaseChange :
    Bijective ((artin p V hV).liftBaseChange (Snow p)) := by
  have hz : finrank (Snow p) (Snow p ⊗[ℚ_[p]] V) = finrank (Snow p) (Air p V) := by
    rw [finrank_baseChange, (IsPCris.artin hV).finrank_eq]
  refine ⟨injective_artinBaseChange p V hV, ?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hz).mp
  exact injective_artinBaseChange p V hV

/-- Potential crystalline periods of smooth reps. -/
def artinEquiv : Snow p ⊗[ℚ_[p]] V ≃ₗ[Snow p] Air p V :=
  LinearEquiv.ofBijective _ (bijective_artinBaseChange p V hV)

lemma artinEquiv_tmul (a : Snow p) (x : V) :
    artinEquiv p V hV (a ⊗ₜ x) = a • artin p V hV x :=
  LinearMap.liftBaseChange_tmul _ _ _ _

lemma weil_artinEquiv (w : WeilP p) (x : Snow p ⊗[ℚ_[p]] V) :
    weil p V w (artinEquiv p V hV x) =
      artinEquiv p V hV ((V.ρ w.gal).baseChange _ x) := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a x =>
    rw [artinEquiv_tmul, map_smul, weil_artin, LinearMap.baseChange_tmul, artinEquiv_tmul]

end Air
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
