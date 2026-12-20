module
public import OAI.NumberTheory.BSD.Central.Nearest.Def

/-!
# Defect estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
open Obj HeckeWeil.AR

variable {C D : Stage} [D.Strict] {F : AddFun C D}
variable {X : C.Obj} {x : D.Obj} (l : F.Link X x)

theorem le_defect {u : x.Cut} {a : ℝ} (h : ∀ U, a ≤ dist (l.cut U) u) :
    a ≤ l.defect u := le_ciInf h

theorem defect_le (U : X.Cut) (u : x.Cut) :
    l.defect u ≤ dist (l.cut U) u :=
  ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ U

theorem defect_nonneg (u : x.Cut) : 0 ≤ l.defect u :=
  l.le_defect fun _ => dist_nonneg

@[simp] theorem defect_cut (U : X.Cut) : l.defect (l.cut U) = 0 := by
  exact le_antisymm ((l.defect_le U _).trans (dist_self _).le) (l.defect_nonneg _)

theorem relCut.defect {l : F.Link X x} {U : X.Cut} {u : x.Cut} (h : l.relCut U u) :
    l.defect u = 0 := h ▸ l.defect_cut U

theorem exists_defect_lt (u : x.Cut) {ε : ℝ} (hε : 0 < ε) :
    ∃ U, dist (l.cut U) u < l.defect u + ε :=
  exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)

theorem defect_le_vol (u : x.Cut) : l.defect u ≤ x.vol := by
  apply (l.defect_le ⊥ u).trans
  change d1 _ _ ≤ _
  rw [d1_eq_sub]
  exact (sub_le_self _ (Cut.len_nonneg _)).trans (Cut.len_le_vol _)

theorem le_defect_add_dist (u v : x.Cut) :
    l.defect u ≤ l.defect v + dist v u := by
  rw [← sub_le_iff_le_add]
  exact l.le_defect fun U =>
    sub_le_iff_le_add.mpr ((l.defect_le U u).trans (dist_triangle _ _ _))

theorem abs_defect_sub (u v : x.Cut) :
    |l.defect u - l.defect v| ≤ dist u v := by
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨(dist_comm v u ▸ l.le_defect_add_dist u v), l.le_defect_add_dist v u⟩

theorem lipschitz_defect : LipschitzWith 1 l.defect :=
  LipschitzWith.of_dist_le_mul fun u v => by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using l.abs_defect_sub u v

theorem continuous_defect : Continuous l.defect :=
  l.lipschitz_defect.continuous

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
