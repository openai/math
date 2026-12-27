module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.DryDock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Ch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Weight

/-!
# Backlot definition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter _root_.Topology Topology


namespace Waterline
variable (E : EC ℚ) (m : ℕ)

abbrev plot :
    VB.K E.sap.obj (2*m-2) →ₗ[ℚ]
      (Cord.unit meshQ).Ext ((oneD E.sap.obj).twist m) :=
  M.sparkL _ 1 m ∘ₗ M.wtL m ∘ₗ VB.ch

def backyard : Submodule ℚ
    ((Cord.unit meshQ).Ext (E.qp.cordOne.twist m)) :=
  (plot E m).range.comap ((sapOver E).twist m).push

variable {E m}

theorem mem_backyard {x} : x ∈ backyard E m ↔
    ∃ y : VB.K E.sap.obj (2*m-2),
      ((sapOver E).twist m).push x = ((VB.ch y).wt m).spark 1 m :=
  exists_congr fun _ => eq_comm

theorem mem_backyard_succ {n : ℕ} {x} :
    x ∈ backyard E (n+1) ↔
      ∃ y : VB.K E.sap.obj ((2*n:ℕ):ℤ),
        ((sapOver E).twist (n+1:ℕ)).push x =
          ((VB.ch y).wt (n+1:ℕ)).spark 1 (n+1:ℕ) := by
  rw [mem_backyard, show 2*((n+1:ℕ):ℤ)-2 = ((2*n:ℕ):ℤ) by omega]

theorem yard_pure (y : VB.K E.sap.obj (2*m-2)) :
    ((VB.ch y).wt m).Pure 2 m := by
  have h := (VB.ch_kDeg y).wt_pure m
  rw [show 2*(m:ℤ)-(2*m-2)=2 by omega] at h
  exact h

theorem yard_ghost (y : VB.K E.sap.obj (2*m-2)) :
    ((VB.ch y).wt m).Ghost :=
  (yard_pure y).ghost (sap_le E (by omega))

end Waterline


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
