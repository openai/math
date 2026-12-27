module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalRam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import Mathlib.FieldTheory.Galois.Infinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RamImpl.RamImpl

/-!
# Varying the field with restricted ramification
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common
open Function Topology

variable (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Places K] [Places L] [Algebra K L]

/-- The extension is unramified outside the set. -/
def FieldUnram (s : Set Nat.Primes) : Prop :=
  ∀ w : FPlace L, w.p ∉ s → w.ramificationIdx K = 1

theorem FieldUnram.self (s) : FieldUnram K K s :=
  fun w _ => w.ramificationIdx_self

variable {K L} (s : Set Nat.Primes)
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

omit [NumberField K] [Places K] in
theorem FieldUnram.mono {s t : Set Nat.Primes} (h : FieldUnram K L s) (hst : s ⊆ t) :
    FieldUnram K L t :=
  fun w hw => h w (mt (@hst _) hw)

variable (K L) in
theorem exists_fieldUnram : ∃ S : Finset Nat.Primes, FieldUnram K L S := by
  exact RamImpl.finite

theorem fieldUnram_iff_inertia :
    FieldUnram K L s ↔ ∀ v : FPlace K, v.p ∉ s →
      ∀ i : L →ₐ[K] AlgebraicClosure K, ∀ g ∈ v.inertia, ∀ x, g (i x) = i x := by
  exact RamImpl.inertia s

namespace GalRam

theorem map_subgroup_le :
    (subgroup L s).map (GalAbs.restrict i).toMonoidHom ≤ subgroup K s := by
  exact RamImpl.map_le s i

theorem map_subgroup_eq (h : FieldUnram K L s) :
    (subgroup L s).map (GalAbs.restrict i).toMonoidHom = subgroup K s := by
  exact RamImpl.map_eq s i h

def restrict : GalRam L s →ₜ* GalRam K s :=
  lift ((proj K s).comp (GalAbs.restrict i)) fun w hw σ hσ => by
    change GalAbs.restrict i σ ∈ (proj K s).ker
    rw [proj_ker]
    exact map_subgroup_le s i ⟨σ, inertia_le_subgroup w hw hσ, rfl⟩

@[simp]
theorem restrict_proj (τ) : restrict s i (proj L s τ) = proj K s (GalAbs.restrict i τ) :=
  rfl

theorem restrict_isOpenMap : IsOpenMap (restrict s i) := by
  intro U hU
  have e : restrict s i '' U =
      ((proj K s) ∘ GalAbs.restrict i) '' (proj L s ⁻¹' U) := by
    change _ = (restrict s i ∘ proj L s) '' _
    rw [Set.image_comp, Set.image_preimage_eq _ (proj_surjective L s)]
  rw [e]
  exact ((isOpenMap_proj K s).comp (GalAbs.restrict_isOpenEmbedding i).isOpenMap)
    _ (hU.preimage (proj L s).continuous)

variable {s}

/-- The square is Cartesian on group elements. -/
theorem restrict_lift (h : FieldUnram K L s) (σ : GalAbs K) (τ : GalRam L s)
    (he : proj K s σ = restrict s i τ) :
    ∃ g, GalAbs.restrict i g = σ ∧ proj L s g = τ := by
  obtain ⟨τ, rfl⟩ := proj_surjective L s τ
  rw [restrict_proj] at he
  have he' : σ * (GalAbs.restrict i τ)⁻¹ ∈ (proj K s).ker := by
    change proj K s _ = 1
    rw [map_mul, map_inv, ← he, mul_inv_cancel]
  rw [proj_ker, ← map_subgroup_eq s i h, ← proj_ker] at he'
  obtain ⟨g, hg, hg'⟩ := he'
  change GalAbs.restrict i g = _ at hg'
  exact ⟨g * τ, by rw [map_mul, hg', inv_mul_cancel_right],
    by rw [map_mul, show proj L s g = 1 from hg, one_mul]⟩

theorem restrict_injective (h : FieldUnram K L s) : Injective (restrict s i) := by
  intro g g' he
  obtain ⟨g, rfl⟩ := proj_surjective L s g
  rw [restrict_proj] at he
  obtain ⟨g', he', rfl⟩ := restrict_lift i h _ _ he
  rw [GalAbs.restrict_injective i he']

theorem restrict_isOpenEmbedding (h : FieldUnram K L s) :
    IsOpenEmbedding (restrict s i) :=
  .of_continuous_injective_isOpenMap (restrict s i).continuous
    (restrict_injective i h) (restrict_isOpenMap s i)

theorem transition_restrict {t : Set Nat.Primes} (h : s ⊆ t) (τ) :
    transition K h (restrict t i τ) = restrict s i (transition L h τ) := by
  obtain ⟨τ, rfl⟩ := proj_surjective L t τ
  simp

theorem transition_restrict_lift {t : Set Nat.Primes} (h : FieldUnram K L s) (hst : s ⊆ t)
    (σ) (τ) (he : transition K hst σ = restrict s i τ) :
    ∃ g, restrict t i g = σ ∧ transition L hst g = τ := by
  obtain ⟨σ, rfl⟩ := proj_surjective K t σ
  rw [transition_proj] at he
  obtain ⟨g, rfl, rfl⟩ := restrict_lift i h _ _ he
  exact ⟨proj L t g, restrict_proj t i g, transition_proj L hst g⟩

end GalRam

namespace GalS

/-- Restriction for an extension (finite set version). -/
abbrev restrict (S : Finset Nat.Primes)
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    GalS L S →ₜ* GalS K S :=
  GalRam.restrict S i

end GalS

/-- An extension is allowed iff its image (for one, equivalently every,
embedding) is fixed by the kernel. -/
theorem fieldUnram_iff_subgroup (a : L →ₐ[K] AlgebraicClosure K) :
    FieldUnram K L s ↔ ∀ g ∈ GalRam.subgroup K s, ∀ x, g (a x) = a x := by
  constructor
  · intro h g hg
    obtain ⟨j,rfl⟩ := GalAbs.embedding_surjective a
    apply (GalAbs.mem_range_restrict j g).mp
    rw [← GalRam.map_subgroup_eq s j h] at hg
    obtain ⟨y, -, rfl⟩ := hg
    exact ⟨y,rfl⟩
  · intro h
    refine (fieldUnram_iff_inertia s).mpr fun v hv b g hg x => ?_
    obtain ⟨σ,e⟩ := exists_gal_postcomp a b
    have hx := h _ ((inferInstance : (GalRam.subgroup K s).Normal).conj_mem' _
      (GalRam.inertia_le_subgroup v hv hg) σ) x
    rw [← e]
    simpa using congrArg σ hx

end BSD.Common

namespace BSD.GalAbs

variable {K : Type} [Field K] [PerfectField K]

theorem exists_intermediate (U : Subgroup (GalAbs K))
    (h : IsOpen (U : Set (GalAbs K))) :
    ∃ L : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K L ∧
      (U.Normal ↔ IsGalois K L) ∧
      ∃ i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L,
        (restrict i).range = U ∧ ∀ x : L, i x.val = algebraMap L _ x := by
  let L := IntermediateField.fixedField U
  have e : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  obtain ⟨i, hi⟩ := embedding_surjective L.val
  refine ⟨L, (InfiniteGalois.isOpen_iff_finite L).mp (by rw [e]; exact h),
    e ▸ InfiniteGalois.normal_iff_isGalois L, i,
    by rw [range_restrict, hi, L.fieldRange_val, e], fun x => ?_⟩
  change i (L.val x) = _
  rw [← hi, embedding_commutes]

theorem exists_extension (U : Subgroup (GalAbs K))
    (h : IsOpen (U : Set (GalAbs K))) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L),
      (restrict i).range = U ∧ (U.Normal ↔ IsGalois K L) := by
  obtain ⟨L, hL, e, i, hi, -⟩ := exists_intermediate U h
  exact ⟨L, _, _, hL, i, hi, e⟩

end BSD.GalAbs

namespace BSD.Common.GalRam

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Places K] [Places L] [Algebra K L]
    {s : Set Nat.Primes} (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

theorem fieldUnram_iff_range :
    FieldUnram K L s ↔ subgroup K s ≤ (GalAbs.restrict i).range := by
  rw [fieldUnram_iff_subgroup s (GalAbs.embedding i)]
  simp only [← GalAbs.mem_range_restrict]
  rfl

theorem comap_range_restrict (h : FieldUnram K L s) :
    (restrict s i).range.comap (proj K s).toMonoidHom = (GalAbs.restrict i).range := by
  apply le_antisymm
  · rintro σ ⟨τ,e⟩
    obtain ⟨g,hg,-⟩ := restrict_lift i h _ _ e.symm
    exact ⟨g,hg⟩
  · rintro _ ⟨g,rfl⟩
    exact ⟨proj L s g, restrict_proj s i g⟩

theorem index_range_restrict (h : FieldUnram K L s) :
    (restrict s i).range.index = Module.finrank K L := by
  rw [← Subgroup.index_comap_of_surjective (f := (proj K s).toMonoidHom) _
    (proj_surjective K s), comap_range_restrict i h, GalAbs.index_range_restrict]

theorem exists_extension (U : Subgroup (GalRam K s))
    (h : IsOpen (U : Set (GalRam K s))) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Places L) (_ : Algebra K L)
      (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L),
      FieldUnram K L s ∧ (restrict s i).range = U ∧ (U.Normal → IsGalois K L) := by
  obtain ⟨L, _, _, _, i, hi, hn⟩ := GalAbs.exists_extension
    (U.comap (proj K s).toMonoidHom) (h.preimage (proj K s).continuous)
  let := NumberField.of_module_finite K L
  let := Places.canonical L
  have hu : FieldUnram K L s := by
    rw [fieldUnram_iff_range i, hi, ← proj_ker]
    exact Subgroup.ker_le_comap (proj K s).toMonoidHom _
  refine ⟨L, _, _, _, _, i, hu, ?_, fun hh => hn.mp (hh.comap _)⟩
  apply Subgroup.comap_injective (f := (proj K s).toMonoidHom) (proj_surjective K s)
  rw [comap_range_restrict i hu, hi]

end BSD.Common.GalRam

end OAI.NumberTheory.BirchSwinnertonDyer
