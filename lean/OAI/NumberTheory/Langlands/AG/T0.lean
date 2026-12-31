module

public import OAI.NumberTheory.Langlands.AG.SchemeDefs
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# The scheme point space is T0
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X : Space k}

instance [IsScheme X] : T0Space X.Pt := by
  rw [t0Space_iff_inseparable]
  intro x y h
  obtain ⟨A, s, hs, hy⟩ := IsScheme.exists_chart y
  rw [← range_ptMap_ofPoint] at hy
  obtain ⟨p, rfl⟩ := h.specializes.mem_open hs.isOpen hy
  obtain ⟨q, rfl⟩ := hy
  rw [hs.pt.isInducing.inseparable_iff, ← (ptSpec A).isInducing.inseparable_iff] at h
  rw [(ptSpec A).injective h.eq]

end OAI.NumberTheory.Langlands.AG
