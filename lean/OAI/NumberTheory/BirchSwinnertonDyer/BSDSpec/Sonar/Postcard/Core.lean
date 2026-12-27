module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Common
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import Mathlib.FieldTheory.Galois.Profinite

/-!
# Finite extensions: local constancy and descent
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace BSD BSD.Common

variable {K : Type} [Field K]

theorem restr_surjective (L : Ext K) : Function.Surjective (restr L) :=
  AlgEquiv.restrictNormalHom_surjective _

theorem restr_lc (L : Ext K) : IsLocallyConstant (restr L) := by
  intro s
  exact (isOpen_discrete _).preimage (InfiniteGalois.restrictNormalHom_continuous L.1)

theorem restr_ker (L : Ext K) : (restr L).ker = L.1.fixingSubgroup :=
  L.1.restrictNormalHom_ker

theorem restr_ker_le {L N : Ext K} (h : L ≤ N) : (restr N).ker ≤ (restr L).ker := by
  rw [restr_ker, restr_ker]
  exact IntermediateField.fixingSubgroup_antitone h

variable {M : Type*} [Monoid M]

theorem restr_lift (L : Ext K) (ρ : Galois K →* M) (h : (restr L).ker ≤ ρ.ker) :
    ∃ t : Gal(L/K) →* M, ∀ σ, t (restr L σ) = ρ σ := by
  obtain ⟨t, ht⟩ := exists_factor_of_surjective (restr L) (restr_surjective L) ρ h
  exact ⟨t, fun σ ↦ by rw [ht]; rfl⟩

variable [NumberField K]

theorem restr_of_lc (ρ : Galois K →* M) (h : IsLocallyConstant ρ) :
    ∃ L : Ext K, (restr L).ker = ρ.ker ∧ Nat.card Gal(L/K) = Nat.card (Set.range ρ) := by
  let k := IntermediateField.fixedField ρ.ker
  have hk : k.fixingSubgroup = ρ.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨ρ.ker, h.isClosed_fiber 1⟩
  obtain ⟨_, _⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois k).mp
    (by rw [hk]; exact ⟨h.isOpen_fiber 1, inferInstance⟩)
  let L : Ext K := ⟨k⟩
  have e : (restr L).ker = ρ.ker := (restr_ker L).trans hk
  refine ⟨L, e, ?_⟩
  obtain ⟨t, ht⟩ := restr_lift L ρ e.le
  have hi : Function.Injective t := by
    apply (injective_iff_map_eq_one t).mpr
    rintro g
    obtain ⟨σ, rfl⟩ := restr_surjective L g
    rw [ht, ← MonoidHom.mem_ker, ← MonoidHom.mem_ker, e]; exact id
  have : Set.range ρ = Set.range t := by
    rw [← (restr_surjective L).range_comp t,
      show (ρ : Galois K → M) = t ∘ restr L from (funext ht).symm]
  rw [this]
  exact Nat.card_congr (Equiv.ofInjective _ hi)

variable [Places K] {S : Finset (FPlace K)} {d : ℕ}

theorem factor_ker (ρ : Galois K →* M) (loc : IsLocallyConstant ρ)
    (unram : ∀ v ∉ S, ∀ σ ∈ v.inertia, ρ σ = 1) (bound : Nat.card (Set.range ρ) ≤ d) :
    ∃ L, Family (standard K) S d L ∧ (restr L).ker = ρ.ker := by
  obtain ⟨L, e, card⟩ := restr_of_lc ρ loc
  refine ⟨L, ⟨fun v hv σ h ↦ ?_, card.trans_le bound⟩, e⟩
  rw [← MonoidHom.mem_ker, e]
  exact unram v hv σ h

theorem factor (ρ : Galois K →* M) (loc : IsLocallyConstant ρ)
    (unram : ∀ v ∉ S, ∀ σ ∈ v.inertia, ρ σ = 1) (bound : Nat.card (Set.range ρ) ≤ d) :
    ∃ L, Family (standard K) S d L ∧ ∃ t : Gal(L/K) →* M, ∀ σ, t (restr L σ) = ρ σ := by
  obtain ⟨L, h, e⟩ := factor_ker ρ loc unram bound
  exact ⟨L, h, restr_lift L ρ e.le⟩

theorem above_exists (S : Finset (FPlace K)) (p : Nat.Primes) :
    ∃ S', S ⊆ S' ∧ Above (standard K) S' p := by
  classical
  have hf : {v : FPlace K | v.below ℚ = ratPlace p}.Finite :=
    Set.finite_coe_iff.mp (inferInstance : Finite {v : FPlace K // v.below ℚ = ratPlace p})
  refine ⟨S ∪ hf.toFinset, Finset.subset_union_left, ?_⟩
  intro (v : FPlace K) hv
  refine Finset.mem_union_right _ (hf.mem_toFinset.mpr ?_)
  change v.below ℚ = ratPlace p
  exact v.below_rat.trans (congrArg ratPlace (Subtype.ext hv))

theorem factor_cover (ρ : Galois K →* M) (loc : IsLocallyConstant ρ)
    (unram : ∀ v ∉ S, ∀ σ ∈ v.inertia, ρ σ = 1) (bound : Nat.card (Set.range ρ) ≤ d)
    {L} (hc : Cover (standard K) S d L) :
    ∃ t : Gal(L/K) →* M, ∀ σ, t (restr L σ) = ρ σ := by
  obtain ⟨R, h, e⟩ := factor_ker ρ loc unram bound
  exact restr_lift L ρ ((restr_ker_le (hc.2 R h)).trans_eq e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
