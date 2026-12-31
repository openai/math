module

public import OAI.NumberTheory.Langlands.FieldMotionGroups
public import OAI.NumberTheory.Langlands.MotionArtin

/-! KF as Artin subgroup. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open GalCompact

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

theorem kf_LField (F : LField) (g : K) : g ∈ KF K F.base ↔ gal K g ∈ F.U :=
  mem_KF ..

theorem kf_GField (E : GField) :
    (KF K E.base).toSubgroup = (artin K E).toMonoidHom.ker :=
  Subgroup.ext fun g => (kf_LField K E g).trans (E.proj_eq_one).symm

theorem kf_comap (F : LField) (E : GField) (h : F ≤ E.toLField) :
    (KF K F.base).toSubgroup =
      (F.U.toSubgroup.map E.proj).comap (artin K E) := by
  have le : E.proj.ker ≤ F.U.toSubgroup := by
    rw [E.ker_proj]
    exact LField.U_le.mpr h
  refine Subgroup.ext fun g => (kf_LField K F g).trans ?_
  change gal K g ∈ F.U.toSubgroup ↔ gal K g ∈ (F.U.toSubgroup.map E.proj).comap E.proj
  rw [Subgroup.comap_map_eq_self le]

end OAI.NumberTheory.Langlands.FundamentalCurve
