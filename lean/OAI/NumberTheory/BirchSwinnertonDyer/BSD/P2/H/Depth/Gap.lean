module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Loss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.P2.H

universe u

variable {A : Arith.{u}}

namespace Depth

variable {X Y Z : A.C}

open BSD.SharedCat Subobject
variable (d e : Depth A)

theorem dgap_down (S : Subobject X) :
    dgap S (d.down X) = size (S.push (d.π X)) := by
  rw [size_push_π, dgap_eq]

theorem dgap_sup_down (S T : Subobject X) :
    dgap S (T ⊔ d.down X) = d.gap S T := by
  rw [dgap_eq, gap_eq, sup_comm]

theorem gapLE_sup_down (S T : Subobject X) (r : ℝ) :
    GapLE S (T ⊔ d.down X) r ↔ d.gap S T ≤ r := by
  rw [gapLE_def, dgap_sup_down, liftCut_sup, liftCut_down]
  simp

theorem dgap_down_le [Bundle X] (S : Subobject X) :
    dgap S (d.down X) ≤ mass (S : A.C) * d.cost := by
  rw [dgap_eq]
  have h : d.onSub S ≤ S ⊓ d.down X := le_inf (onSub_le _ _) (onSub_le_down _ _)
  have := subdeg_le h (by simp [liftCut_inf])
  rw [subdeg_onSub] at this
  linarith

theorem dgap_onSub [Bundle X] {S T : Subobject X} (h : liftCut S ≤ liftCut T) :
    dgap (d.onSub S) (d.onSub T) = dgap S T := by
  unfold dgap
  rw [← onSub_sup, subdeg_onSub, subdeg_onSub,
    ← size_liftCut, liftCut_sup, sup_eq_right.mpr h, size_liftCut]
  ring

theorem gapLE_onSub_iff [Bundle X] {S T : Subobject X} {r : ℝ} :
    GapLE (d.onSub S) (d.onSub T) r ↔ GapLE S T r := by
  rw [gapLE_def, gapLE_def, liftCut_onSub, liftCut_onSub]
  exact and_congr_right fun h => by rw [d.dgap_onSub h]

theorem dgap_sub_self [Bundle X] (S : Subobject X) :
    dgap S (d.onSub S) = mass (S : A.C) * d.cost := by
  rw [dgap_of_le (onSub_le _ _), subdeg_onSub]
  ring

theorem dNear_sub_self [Bundle X] (S : Subobject X) :
    DNear S (d.onSub S) (mass (S : A.C) * d.cost) :=
  have h : GapLE S (d.onSub S) (mass (S : A.C) * d.cost) :=
    ⟨by simp, (d.dgap_sub_self S).le⟩
  ⟨h, (.of_le (onSub_le _ _) : GapLE ..).weaken h.nonneg⟩

theorem gap_triangle (S T U : Subobject X) :
    d.gap S U ≤ d.gap S T + d.gap T U :=
  dirDist_triangle ..

theorem gap_push_le (f : X ⟶ Y) (S T : Subobject X) :
    d.gap (S.push f) (T.push f) ≤ d.gap S T := by
  rw [gap, ← π_push_redMap, ← π_push_redMap]
  exact Torsion.dirDist_push_le ..

theorem gap_pull_epi (f : X ⟶ Y) [Epi f] (S T : Subobject Y) :
    d.gap (S.pull f) (T.pull f) = d.gap S T := by
  rw [gap, ← π_pull_redMap, ← π_pull_redMap]
  exact Torsion.dirDist_pull_epi ..

end Depth

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
