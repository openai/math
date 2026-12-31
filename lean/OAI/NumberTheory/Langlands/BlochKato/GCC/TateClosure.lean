module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Seed
public import OAI.NumberTheory.Langlands.GaloisBasic
import OAI.GroupTheory.Langlands.GC.Tate.Closure
import OAI.GroupTheory.Langlands.GC.Tate.Vanishes.Circle

/-!
# Tate splitting input for GCC

Via Tate vanishing for divisible coefficients.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open GroupTheory.Langlands

theorem tate_open (U : Subgroup (AbsGal ℚ)) (h : IsOpen (U : Set (AbsGal ℚ))) :
    Tate U := by
  intro V hV c lc hc
  obtain ⟨b, hb, hb'⟩ := (GC.Tate.absolute.openEmbedding (U.subtype.comp V.subtype)
    (h.isOpenEmbedding_subtypeVal.comp hV.isOpenEmbedding_subtypeVal)).circle c lc hc
  exact ⟨b, hb.continuous, hb'⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC
