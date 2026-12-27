module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.WeakMW
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationExists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import Mathlib.GroupTheory.Descent

/-!
# Mordell–Weil descent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoreB.Descent

theorem mordellWeil (K : Type) [Field K] [NumberField K] (A : AV K) :
    Module.Finite ℤ (A.pts K) := by
  let := Places.canonical K
  obtain ⟨f,hf⟩ := A.exists_isPolarization
  let ht (x : A.pts K) :=
    A.height (algebraMap K K) x (f.app (algebraMap K K) x)
  have hn : Northcott ht := ⟨hf.finite_height_le _⟩
  obtain ⟨z,-,hz⟩ := Northcott.exists_min_image ht Set.univ Set.univ_nonempty
  rw [Module.Finite.iff_addGroup_fg]
  apply AddCommGroup.fg_of_descent' (h := ht) (C := 0)
  · exact A.weakMW _ (by decide)
  · intro x
    refine le_trans ?_ (hz x trivial)
    have h := hz (z + z) trivial
    simp only [ht, map_add, AV.height_add_left, AV.height_add_right] at h ⊢
    linarith only [h]
  · intro x y
    simp only [ht, map_add, map_sub, AV.height_add_left, AV.height_add_right,
      AV.height_sub_left, AV.height_sub_right, abs_nonpos_iff]
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoreB.Descent
