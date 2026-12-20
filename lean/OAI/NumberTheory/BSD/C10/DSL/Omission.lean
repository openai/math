module
public import OAI.NumberTheory.BSD.C10.DSL.Residual
public import OAI.NumberTheory.BSD.C10.DSL.Tilt
import OAI.NumberTheory.BSD.C10.DSL.Floor
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Face
open QHerm

variable {C D C' D' : Cfg} {r : Pack palette}

/-- Covariance before the groups are installed. -/
def down (f : Face C D r) (Y : QHerm D.A) : QHerm C.A :=
  f.auxList.down (Y.submatrix f.anc)

theorem Sq.down {f : Face C D r} {f' : Face C' D' r} {i j}
    (s : f.Sq f' i j) (Y : QHerm D'.A) :
    (f'.down Y).submatrix i.anc = f.down (Y.submatrix j.anc) := by
  unfold Face.down
  rw [s.auxList, AuxList.down_push]
  congr 1
  exact congrArg (fun g => Y.submatrix g.anc) s.comm.symm

theorem up_down (f : Face C D r) {Y : QHerm D.A} (hY : Y.PD) :
    f.auxList.up (f.down Y) = Y.submatrix f.anc :=
  f.auxList.up_down (hY.submatrix f.anc.injective)

theorem pd_res_down (f : Face C D r) {Y : QHerm D.A} (hY : Y.PD) :
    (f.auxList.res (f.down Y)).PD :=
  f.auxList.pd_res_down (hY.submatrix f.anc.injective)

variable (p q : PConfig)

theorem down_floor (f : Face p.cfg q.cfg r) : f.down q.floor = p.floor := by
  have h := q.floor_pd.submatrix f.anc.injective
  rw [down, f.auxList.down_eq_inv h,
    ← submatrix_inv_bijective _ ⟨f.anc.injective, f.surj⟩,
    PConfig.floor, q.good.inv_inv, f.precision_submatrix, sub_add_cancel]
  rfl

theorem ok_down (f : Face p.cfg q.cfg r) {Y : QHerm q.A} (hY : q.OK Y) :
    p.OK (f.down Y) := by
  rw [PConfig.OK, ← f.down_floor p q]
  exact f.auxList.pd_down_sub (q.floor_pd.submatrix f.anc.injective).nonneg
    (PD.submatrix hY f.anc.injective)

/-- Change of floor in commuting squares. -/
theorem Sq.down_floor {f : Face C D r} {f' : Face p.cfg q.cfg r} {i j}
    (s : f.Sq f' i j) :
    p.floor.submatrix i.anc = f.down (q.floor.submatrix j.anc) := by
  rw [← s.down, f'.down_floor p q]

end OAI.NumberTheory.BSD.C10.Face
