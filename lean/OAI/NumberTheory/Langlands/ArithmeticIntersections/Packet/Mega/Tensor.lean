module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.PlacedPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Split
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Split.Fusion

/-!
# Tensor product of references
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
variable [LMS.CompletionTheory.{0}] {v : M.S.Place} (s : Specialization v)
variable {M s} {z w : Set Wire}
variable [s.Good]

theorem split_apart {x y : M.Ref s} (h : Apart x y) :
    ∃ z, Nonempty (M.Split z) ∧ Zone z ∧ Zone zᶜ ∧ Lives z x ∧ Lives zᶜ y := by
  obtain ⟨a,b,la,lb,h,k,d⟩ := h
  obtain ⟨z,hz,hz',ha,hb⟩ := exists_zone la lb d
  exact ⟨_,M.quality.split hz hz',hz,hz',⟨_,ha,la,h⟩,⟨_,hb,lb,k⟩⟩

theorem reach_apart {x y : M.Ref s}
    (hx : M.Reach s z x.pt) (hy : M.Reach s zᶜ y.pt) : Apart x y := by
  obtain ⟨_,ha,la,ra⟩ := hx.exists_small
  obtain ⟨_,hb,lb,rb⟩ := hy.exists_small
  exact ⟨_,_,la,lb,ra.supports,rb.supports,disjoint_compl_right.mono ha hb⟩

private theorem tensor_exists (x y : M.Ref s) :
    ∃ t : M.Ref s, (¬Apart x y → t = 0) ∧
      ∀ {z} (j : M.Split z), M.Reach s z x.pt → M.Reach s zᶜ y.pt →
        t.pt = j.fuse x.pt y.pt := by
  by_cases h : Apart x y
  · obtain ⟨z,⟨j⟩,hz,hz',hx,hy⟩ := split_apart h
    have rx := reach_of_lives hz hx
    have ry := reach_of_lives hz' hy
    have r := j.cell_reach (s := s) .rfl .rfl ⟨_,rx⟩ ⟨_,ry⟩
    exact ⟨⟨_,r.mono (Set.subset_univ _)⟩,fun k => (k h).elim,fun j' => j.fuse_eq j' rx ry⟩
  · exact ⟨0,fun _ => rfl,fun _ hx hy => (h (reach_apart hx hy)).elim⟩

def Ref.tensor (x y : M.Ref s) : M.Ref s := (tensor_exists x y).choose

theorem Ref.tensor_eq_zero {x y : M.Ref s} (h : ¬Apart x y) : x.tensor y = 0 :=
  (tensor_exists x y).choose_spec.1 h

theorem Split.tensor_reach (j : M.Split z) {x y : M.Ref s}
    (hx : M.Reach s z x.pt) (hy : M.Reach s zᶜ y.pt) :
    (x.tensor y).pt = j.combine v (j.getL v x.pt) (j.getR v y.pt) :=
  (tensor_exists x y).choose_spec.2 j hx hy

theorem Split.pt_tensor (j : M.Split z) (hz : Zone z) (hw : Zone zᶜ)
    {x y : M.Ref s} (hx : Lives z x) (hy : Lives zᶜ y)
    {a b} (ex : j.sendL v a = x.pt) (ey : j.sendR v b = y.pt) :
    (x.tensor y).pt = j.combine v a b := by
  rw [j.tensor_reach (reach_of_lives hz hx) (reach_of_lives hw hy), ← ex, ← ey, getL_sendL,
    getR_sendR]

theorem Ref.tensor_comm (x y : M.Ref s) : x.tensor y = y.tensor x := by
  by_cases h : Apart x y
  · obtain ⟨z,⟨j⟩,hz,hz',hx,hy⟩ := split_apart h
    have rx := reach_of_lives hz hx
    have ry := reach_of_lives hz' hy
    apply Cell.ext
    rw [j.tensor_reach rx ry, j.swapZone.tensor_reach ry (by simpa)]
    exact (j.fuse_swap ..).symm
  · rw [Ref.tensor_eq_zero h,Ref.tensor_eq_zero (fun k => h k.symm)]

@[simp] theorem Ref.tensor_zero (x : M.Ref s) : x.tensor 0 = x := by
  have h : Apart x (0 : M.Ref s) :=
    x.supported.apart (fun _ _ => Ref.smul_zero _)
  obtain ⟨z,⟨j⟩,hz,_,hx,_⟩ := split_apart h
  have rx := reach_of_lives hz hx
  apply Cell.ext
  rw [j.tensor_reach rx (by simp; exact .zero)]
  exact j.fuse_zero_right rx

@[simp] theorem Ref.zero_tensor (x : M.Ref s) : (0 : M.Ref s).tensor x = x :=
  (tensor_comm ..).trans (tensor_zero ..)

theorem Ref.reach_tensor {x y : M.Ref s} {a b} (ha : Local a) (hb : Local b)
    (d : Disjoint a b) (hx : M.Reach s a x.pt) (hy : M.Reach s b y.pt) :
    M.Reach s (a ∪ b) (x.tensor y).pt := by
  obtain ⟨z,hz,hz',h,k⟩ := exists_zone ha hb d
  obtain ⟨j⟩ := M.quality.split hz hz'
  rw [j.tensor_reach (hx.mono h) (hy.mono k)]
  exact j.cell_reach h k ⟨_,hx⟩ ⟨_,hy⟩

variable (M s) in
theorem tensor_placed {a b : Word} (e : a.Placement) (f : b.Placement)
    (h : Disjoint e.range f.range) (x y) :
    (M.placed s e x).tensor (M.placed s f y) =
      M.placed s (e.pair f h) (M.pairWord x y) := by
  obtain ⟨z,hz,hz',he,hf⟩ := exists_zone e.local_range f.local_range h
  obtain ⟨j⟩ := M.quality.split hz hz'
  apply Cell.ext
  rw [j.tensor_reach (by simp; exact .placed e he _) (by simp; exact .placed f hf _)]
  exact j.fuse_placed (s := s) e f h he hf x y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
