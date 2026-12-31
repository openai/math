module

public import OAI.NumberTheory.Langlands.FieldMotionGroups
import Mathlib.Topology.Order.IntermediateValue

/-! Component property over a field. -/

public section

open Topology

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

namespace KF

theorem gal_quotient : IsQuotientMap (gal K ι) :=
  (gal K ι).continuous.isClosedMap.isQuotientMap (gal K ι).continuous (gal_surjective K ι)

variable [ComponentArtin K]

theorem gal_ker_connected :
    IsConnected ((gal K ι).toMonoidHom.ker : Set (KF K ι)) := by
  have e : Subtype.val '' ((gal K ι).toMonoidHom.ker : Set (KF K ι)) =
      ((GalCompact.gal K).toMonoidHom.ker : Set K) := by
    ext k
    constructor
    · rintro ⟨x, hx, rfl⟩
      change gal K ι x = 1 at hx
      change GalCompact.gal K x = 1
      rw [← galMap_gal, hx, map_one]
    · intro h
      change GalCompact.gal K k = 1 at h
      have hk : k ∈ KF K ι := (mem_KF ..).mpr ⟨1, by rw [map_one, h]⟩
      refine ⟨⟨k,hk⟩, ?_, rfl⟩
      change gal K ι _ = 1
      apply ι.injective_galMap ι.finite
      rw [galMap_gal, map_one]
      exact h
  refine ⟨⟨1, Subgroup.one_mem _⟩, ?_⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  erw [e, ComponentArtin.ker_eq]
  exact isPreconnected_connectedComponent

end KF

namespace ZF

theorem gal_quotient : IsQuotientMap (gal K ι) :=
  (KF.gal_quotient K ι).comp isQuotientMap_snd

theorem gal_ker_connected [ComponentArtin K] :
    IsConnected ((gal K ι).toMonoidHom.ker : Set (ZF K ι)) := by
  have e : ((gal K ι).toMonoidHom.ker : Set (ZF K ι)) =
      Set.univ ×ˢ ((KF.gal K ι).toMonoidHom.ker : Set (KF K ι)) :=
    Set.ext fun _ ↦ (and_iff_right (Set.mem_univ _)).symm
  rw [e]
  have ht : IsConnected (Set.univ : Set (Multiplicative ℝ)) :=
    ⟨Set.univ_nonempty, (isPreconnected_univ (α := ℝ))⟩
  exact ht.prod (KF.gal_ker_connected K ι)

end ZF

end OAI.NumberTheory.Langlands
