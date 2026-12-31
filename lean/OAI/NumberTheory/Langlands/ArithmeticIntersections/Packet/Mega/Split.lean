module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Nominal
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Addressing cells with a split
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

namespace Split

variable {R : Arith} {W : Wires R} {M : Mega W}
variable {z : Set Wire} (j : M.Split z)

open scoped Ac

private theorem braid_twice {X Y Z : M.S.B} (e : IsoA (X ⊗ₒ Y) Z) :
    (tBraid X Y).trans ((tBraid Y X).trans e) = e := by
  apply IsoA.ext
  change (tBraid ..).hom ≫ₐ (tBraid ..).hom ≫ₐ e.hom = _
  rw [← Mor.seq_assoc, tSymmetry, Mor.aid_seq]

def swapZone : M.Split zᶜ where
  left := j.right
  right := j.left
  iso := (tBraid ..).trans j.iso
  sideL := j.sideR
  sideR := by
    rw [braid_twice, compl_compl]
    exact j.sideL

theorem inr_swapZone : j.swapZone.inr = j.inl := by
  simp [inr,inl,swapZone,braid_twice]

abbrev A : Row M.S.B := j.left.row (j.sideL.rank.trans_gt zero_lt_one)
abbrev B : Row M.S.B := j.right.row (j.sideR.rank.trans_gt zero_lt_one)

variable [M.Quality]

def rowIso : (j.A * j.B).Iso M.hubRow := ⟨j.iso,rfl⟩

variable [LMS.CompletionTheory.{0}] (v : M.S.Place)

abbrev sendL : v.system j.A → v.system M.hubRow := j.inl.sys v
abbrev sendR : v.system j.B → v.system M.hubRow := j.inr.sys v

theorem isoL : Isometry (j.sendL v) := j.inl.isometry_sys (A := j.A) (B := M.hubRow) v
theorem isoR : Isometry (j.sendR v) := j.inr.isometry_sys (A := j.B) (B := M.hubRow) v

def combine (x : v.system j.A) (y : v.system j.B) : v.system M.hubRow :=
  v.system.act j.rowIso (v.system.mul x y)

theorem combine_swap (x : v.system j.A) (y : v.system j.B) :
    j.swapZone.combine v y x = j.combine v x y := by
  exact (v.system.act_trans (.mulComm j.B j.A) j.rowIso _).trans
    (congrArg (v.system.act j.rowIso) (v.system.act_mulComm y x))

@[simp] theorem combine_zero_right (x : v.system j.A) :
    j.combine v x 0 = j.sendL v x :=
  (Port.sys_mk v j.rowIso x).symm

@[simp] theorem combine_zero_left (y : v.system j.B) :
    j.combine v 0 y = j.sendR v y :=
  (j.combine_swap ..).symm.trans (j.swapZone.combine_zero_right ..)

@[simp] theorem rk_combine (x : v.system j.A) (y : v.system j.B) :
    rk (j.combine v x y) = rk x + rk y := by
  simp [combine, LMS.rk_mul]

theorem similarity_combine_left (y : v.system j.B) :
    BT.Similarity (fun x => j.combine v x y) 1 :=
  .of_sup zero_le_one (by simp [combine, LMS.shift_mul, LMS.act_shift])
    (by simp [combine, LMS.mul_sup_left, LMS.act_sup]) (by simp)

theorem similarity_combine_right (x : v.system j.A) :
    BT.Similarity (fun y => j.combine v x y) 1 := by
  have e : (fun y => j.combine v x y) = fun y => j.swapZone.combine v y x :=
    funext fun y => (j.combine_swap ..).symm
  rw [e]
  exact j.swapZone.similarity_combine_left ..

def getL : v.system M.hubRow → v.system j.A :=
  Function.invFun (j.sendL v)

def getR : v.system M.hubRow → v.system j.B :=
  Function.invFun (j.sendR v)

@[simp] theorem getL_sendL (x) : j.getL v (j.sendL v x) = x :=
  Function.leftInverse_invFun (j.isoL v).injective _

@[simp] theorem getR_sendR (x) : j.getR v (j.sendR v x) = x :=
  Function.leftInverse_invFun (j.isoR v).injective _

variable {v} {s : Specialization v} [s.Good]

theorem rangeL (x : M.Cell s z) : x.pt ∈ Set.range (j.sendL v) := by
  refine Cell.maps_range Cell.similarity_pt (Port.sim_sys ..) ?_ ?_ ?_ x
  · exact ⟨0,Port.sys_zero ..⟩
  · rintro p ⟨t,h,lt,hp⟩ r
    obtain ⟨q,hq⟩ := j.sideL.rep p lt h hp
    have e : j.inl.cut q = M.repCut p := (Port.arrayPP_cut _ _).symm.trans hq
    refine ⟨_,(Port.sys_strip (A := j.A) (B := M.hubRow) v j.inl s 0 (max r 0) q).trans ?_⟩
    erw [e]; rfl
  · intro a e he u
    obtain ⟨k,hk⟩ := j.sideL.land e he
    exact ⟨k.sys v u,(Port.sys_trans (B := j.A) (C := M.hubRow) k j.inl v u).symm.trans
      (congrArg (fun p => Port.sys (B := M.hubRow) p v u) hk)⟩

theorem rangeR (x : M.Cell s zᶜ) : x.pt ∈ Set.range (j.sendR v) :=
  j.swapZone.rangeL x

theorem sendL_getL {x} (hx : M.Reach s z x) : j.sendL v (j.getL v x) = x :=
  Function.invFun_eq (j.rangeL (s := s) ⟨_,hx⟩)

theorem sendR_getR {x} (hx : M.Reach s zᶜ x) : j.sendR v (j.getR v x) = x :=
  Function.invFun_eq (j.rangeR (s := s) ⟨_,hx⟩)

theorem exists_sendL (hz : Zone z) {x : M.Ref s} (hx : Lives z x) :
    ∃ u, j.sendL v u = x.pt :=
  ⟨_,j.sendL_getL (reach_of_lives hz hx)⟩

theorem exists_sendR (hz : Zone zᶜ) {x : M.Ref s} (hx : Lives zᶜ x) :
    ∃ u, j.sendR v u = x.pt :=
  ⟨_,j.sendR_getR (reach_of_lives hz hx)⟩

theorem sim_getL {a} (ha : a ⊆ z) :
    BT.Similarity (fun x : M.Cell s a => j.getL v x.pt) 1 := by
  apply (Port.sim_sys (A := j.A) (B := M.hubRow) v j.inl).cancel_one
  have e : (fun x : M.Cell s a => j.sendL v (j.getL v x.pt)) = Cell.pt :=
    funext fun x => j.sendL_getL (x.reached.mono ha)
  exact (congrArg (fun f => BT.Similarity f 1) e).mpr Cell.similarity_pt

theorem sim_getR {a} (ha : a ⊆ zᶜ) :
    BT.Similarity (fun x : M.Cell s a => j.getR v x.pt) 1 :=
  j.swapZone.sim_getL ha

end Split

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
