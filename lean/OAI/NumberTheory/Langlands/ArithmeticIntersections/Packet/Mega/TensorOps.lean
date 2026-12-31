module

import OAI.NumberTheory.Langlands.CAT0Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.TensorNominal
import OAI.NumberTheory.Langlands.LMS.Cross

/-!
# Lattice and metric operations with tensor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

open scoped Pointwise

/-- Split a general apart pair. -/
theorem lives_apart {R : Arith} {W : Wires R} (M : Mega W) [M.Quality] {X Y : Type*} [SMul Sym X] [SMul Sym Y]
    {x : X} {y : Y} (h : Apart x y) :
    ∃ z, Nonempty (M.Split z) ∧ Zone z ∧ Zone zᶜ ∧ Lives z x ∧ Lives zᶜ y := by
  obtain ⟨a,b,la,lb,h,k,d⟩ := h
  obtain ⟨z,hz,hz',ha,hb⟩ := exists_zone la lb d
  exact ⟨_,M.quality.split hz hz',hz,hz',⟨_,ha,la,h⟩,⟨_,hb,lb,k⟩⟩

theorem lives_prod {X Y : Type*} [SMul Sym X] [SMul Sym Y] {x : X} {y : Y} {z}
    (h : Lives z (x,y)) : Lives z x ∧ Lives z y :=
  let ⟨_,a,b,h⟩ := h
  ⟨⟨_,a,b,(supports_prod.mp h).1⟩, ⟨_,a,b,(supports_prod.mp h).2⟩⟩

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
variable [LMS.CompletionTheory.{0}] {v : M.S.Place} (s : Specialization v)
variable {M s} {z w : Set Wire}

variable [s.Good]

namespace Ref

open Langlands

variable {x y u : M.Ref s}

theorem shift_tensor (d : Apart x y) (r) : (shift x r).tensor y = shift (x.tensor y) r := by
  obtain ⟨a,la,rx,h⟩ := exists_reach_apart d
  exact (similarity_tensor_left la h).shift ⟨_,rx⟩ r

theorem rk_tensor (d : Apart x y) : rk (x.tensor y) = rk x + rk y := by
  obtain ⟨a,la,rx,h⟩ := exists_reach_apart d
  have k := (similarity_tensor_left la h).rk_sub ⟨_,rx⟩ 0
  change rk (x.tensor y) - rk ((0 : M.Ref s).tensor y) =
    1 * (rk x - rk (0 : M.Ref s)) at k
  simpa [sub_eq_iff_eq_add] using k

private theorem exists_pair_reach (d : Apart x u) (e : Apart y u) :
    ∃ a, Local a ∧ M.Reach s a x.pt ∧ M.Reach s a y.pt ∧ Apart a u := by
  obtain ⟨a,la,rx,h⟩ := exists_reach_apart d
  obtain ⟨b,lb,ry,k⟩ := exists_reach_apart e
  exact ⟨_,la.union lb,rx.mono Set.subset_union_left,ry.mono Set.subset_union_right,
    (h.symm.union k.symm).symm⟩

theorem sup_tensor (d : Apart x u) (e : Apart y u) :
    (x ⊔ y).tensor u = x.tensor u ⊔ y.tensor u := by
  obtain ⟨_,la,rx,ry,h⟩ := exists_pair_reach d e
  exact (similarity_tensor_left la h).sup ⟨_,rx⟩ ⟨_,ry⟩

theorem inf_tensor (d : Apart x u) (e : Apart y u) :
    (x ⊓ y).tensor u = x.tensor u ⊓ y.tensor u := by
  obtain ⟨_,la,rx,ry,h⟩ := exists_pair_reach d e
  exact (similarity_tensor_left la h).inf ⟨_,rx⟩ ⟨_,ry⟩

theorem dist_tensor_left (d : Apart x u) (e : Apart y u) :
    dist (x.tensor u) (y.tensor u) = dist x y := by
  obtain ⟨_,la,rx,ry,h⟩ := exists_pair_reach d e
  exact ((similarity_tensor_left la h).isometry rfl).dist_eq ⟨_,rx⟩ ⟨_,ry⟩

theorem tensor_le_tensor_iff (d : Apart x u) (e : Apart y u) :
    x.tensor u ≤ y.tensor u ↔ x ≤ y := by
  obtain ⟨a,la,rx,ry,h⟩ := exists_pair_reach d e
  exact (similarity_tensor_left la h).le_iff_le (x := ⟨_,rx⟩) (y := ⟨_,ry⟩) zero_lt_one

theorem dist_tensor_le {x' y' : M.Ref s} (d : Apart (x,x') (y,y')) :
    dist (x.tensor y) (x'.tensor y') ≤ dist x x' + dist y y' := by
  refine (dist_triangle _ (x'.tensor y) _).trans ?_
  have h := d.fst.symm.fst.symm
  have k := d.fst.symm.snd.symm
  have l := d.snd.symm.snd.symm
  rw [dist_tensor_left h k, tensor_comm x' y, tensor_comm x' y',
    dist_tensor_left k.symm l.symm]

theorem tensor_interp {x' y' : M.Ref s} (d : Apart (x,x') (y,y')) (t) :
    (interp x x' t).tensor (interp y y' t) =
      interp (x.tensor y) (x'.tensor y') t := by
  obtain ⟨z,⟨j⟩,hz,hz',a,b⟩ := lives_apart M d
  have rx := reach_of_lives hz (lives_prod a).1
  have rx' := reach_of_lives hz (lives_prod a).2
  have ry := reach_of_lives hz' (lives_prod b).1
  have ry' := reach_of_lives hz' (lives_prod b).2
  apply Cell.ext
  rw [Cell.pt_interp, j.tensor_reach rx ry, j.tensor_reach rx' ry',
    j.tensor_reach (by rw [Cell.pt_interp]; exact rx.interp rx' _) (by
      rw [Cell.pt_interp]; exact ry.interp ry' _), Cell.pt_interp, Cell.pt_interp]
  rw [← j.sendL_getL rx, ← j.sendL_getL rx', ← j.sendR_getR ry, ← j.sendR_getR ry',
    ← (j.isoL v).interp, ← (j.isoR v).interp]
  simp only [Split.getL_sendL,Split.getR_sendR,Split.combine]
  rw [LMS.mul_interp,LMS.act_interp]


end Ref

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
