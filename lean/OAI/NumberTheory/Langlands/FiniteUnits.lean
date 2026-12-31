module

public import OAI.NumberTheory.Langlands.AdeleLevel
public import OAI.NumberTheory.Langlands.AdeleModulus

/-!
# Finite integral unit subgroups
-/

@[expose] public section

noncomputable section

open Filter Set Topology NumberField
open scoped NNReal

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

theorem FinPlace.isCompact_ringUnits (v : FinPlace K) :
    IsCompact (v.toPlace.ringUnits : Set v.Compˣ) := by
  rw [Units.isEmbedding_val₀.isCompact_iff]
  have : Units.val '' (v.toPlace.ringUnits : Set v.Compˣ) = Metric.sphere (0 : v.Comp) 1 := by
    ext x
    simp only [Metric.mem_sphere, dist_zero_right, mem_image, SetLike.mem_coe, v.mem_ringUnits]
    constructor
    · rintro ⟨u, h, rfl⟩
      exact h
    · intro h
      exact ⟨Units.mk0 x (norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)), h, rfl⟩
  rw [this]
  exact isCompact_sphere ..

namespace Idele

open Langlands

/-- Compactness of idelic boxes. -/
theorem isCompact_box {V : (v : Place K) → Set v.Compˣ} (hc : ∀ v, IsCompact (V v))
    (h : ∀ᶠ v in cofinite, V v ⊆ v.ringUnits) :
    IsCompact {x : Idele K | ∀ v, x v ∈ V v} :=
  (equiv K).toHomeomorph.isCompact_preimage.mpr (RestrictedProduct.isCompact_box hc h)

/-- Box subgroup. -/
def box (V : (v : Place K) → Subgroup v.Compˣ) : Subgroup (Idele K) where
  carrier := {x | ∀ v, x v ∈ V v}
  one_mem' _ := one_mem _
  mul_mem' h k v := mul_mem (h v) (k v)
  inv_mem' h v := inv_mem (h v)

variable (K)

/-- Product of integral units at finite places (trivial at infinity). -/
def finiteUnits : Subgroup (Idele K) :=
  box fun
    | .finite v => v.toPlace.ringUnits
    | .infinite _ => ⊥

variable {K} in
theorem mem_finiteUnits {x : Idele K} :
    x ∈ finiteUnits K ↔
      (∀ v : FinPlace K, x v.toPlace ∈ v.toPlace.ringUnits) ∧
      ∀ v : InfinitePlace K, x v.toPlace = 1 := by
  constructor
  · exact fun h => ⟨fun v => h v, fun v => h v⟩
  · rintro ⟨hf, hi⟩ (v|v)
    · exact hf v
    · exact hi v

theorem isCompact_finiteUnits : IsCompact (finiteUnits K : Set (Idele K)) := by
  apply isCompact_box
  · rintro (v|v)
    · exact v.isCompact_ringUnits
    · exact isCompact_singleton
  · exact Place.eventually_iff_finite.mpr (Eventually.of_forall (fun _ => Subset.rfl))

theorem finiteUnits_le_modOne : finiteUnits K ≤ modOne K := by
  intro x hx
  rw [mem_finiteUnits] at hx
  rw [mem_modOne, modulus_apply]
  suffices ∀ v, modulusUnits _ (x v) = 1 by simp [this]
  rintro (v|v)
  · exact (v.mem_ringUnits_iff_modulusUnits _).mp (hx.1 _)
  · rw [hx.2, map_one]

theorem finiteUnits_le_level (s : Set (Place K)) : finiteUnits K ≤ level s := by
  intro x hx
  rw [mem_finiteUnits] at hx
  rintro (v|v) -
  · exact hx.1 v
  · rw [hx.2]; exact one_mem _

variable {K}

/-- Ideles supported in the given set of places. -/
def supported (s : Set (Place K)) : Subgroup (Idele K) where
  carrier := {x | ∀ v ∉ s, x v = 1}
  one_mem' _ _ := rfl
  mul_mem' h k v hv := by simp [h v hv, k v hv]
  inv_mem' h v hv := by simp [h v hv]

theorem mem_supported {x : Idele K} {s : Set (Place K)} :
    x ∈ supported s ↔ ∀ v ∉ s, x v = 1 :=
  Iff.rfl

theorem supported_mono : Monotone (supported (K := K)) :=
  fun _ _ h _ hx v hv => hx v (mt (@h v) hv)

theorem isClosed_supported (s : Set (Place K)) :
    IsClosed (supported s : Set (Idele K)) := by
  change IsClosed {x : Idele K | ∀ v ∉ s, x v = 1}
  simp only [ofPred_forall]
  exact isClosed_iInter (fun v => isClosed_iInter (fun _ =>
    isClosed_eq (eval v).continuous continuous_const))

/-- Product of integral units at finite places outside `s`. -/
def finiteUnitsOutside (s : Set (Place K)) : Subgroup (Idele K) :=
  finiteUnits K ⊓ supported sᶜ

theorem isCompact_finiteUnitsOutside (s : Set (Place K)) :
    IsCompact (finiteUnitsOutside s : Set (Idele K)) :=
  (isCompact_finiteUnits K).inter_right (isClosed_supported _)

end Idele

namespace IdeleClass

variable (K)

/-- Image of finite integral units. -/
def finiteUnits : Subgroup (IdeleClass K) :=
  (Idele.finiteUnits K).map (mk K)

theorem isCompact_finiteUnits : IsCompact (finiteUnits K : Set (IdeleClass K)) :=
  (Idele.isCompact_finiteUnits K).image (mk K).continuous

end IdeleClass

end OAI.NumberTheory.Langlands
