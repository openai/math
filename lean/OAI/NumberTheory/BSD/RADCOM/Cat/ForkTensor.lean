module
public import OAI.NumberTheory.BSD.RADCOM.Cat.ForkMat
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Tensoring a binary sum presentation

`Ob.twice X` presents `X * (1 ⊞ 1)` as sum of two copies of X.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob Cut

variable {C : Sheet}
namespace Fork

/-- Replace the objects of a fork by equal labels, retaining the same arrows. -/
def relabel (s : C.Fork) (X Y Z : C.Ob)
    (l : s.left = X) (r : s.right = Y) (t : s.total = Z) : C.Fork where
  left := X
  right := Y
  total := Z
  i0 := s.i0
  i1 := s.i1
  p0 := s.p0
  p1 := s.p1
  on_i0 := by wt
  on_i1 := by wt
  on_p0 := by wt
  on_p1 := by wt
  p0_i0 := l ▸ s.p0_i0
  p0_i1 := by subst X Y; exact s.p0_i1
  p1_i0 := by subst X Y; exact s.p1_i0
  p1_i1 := r ▸ s.p1_i1
  sum := t ▸ s.sum

theorem relabel_eq (s : C.Fork) (X Y Z : C.Ob) (l r t) :
    s.relabel X Y Z l r t = s := by
  subst X Y Z
  rfl

variable [C.Tensor]
variable {s t : C.Fork} {a b c d f : C.Arr} {X Y : C.Ob} {U V W : C.Cut}

@[simps]
def mulRight (s : C.Fork) (X : C.Ob) : C.Fork where
  left := s.left * X
  right := s.right * X
  total := s.total * X
  i0 := s.i0 * X.id
  i1 := s.i1 * X.id
  p0 := s.p0 * X.id
  p1 := s.p1 * X.id
  on_i0 := by wt
  on_i1 := by wt
  on_p0 := by wt
  on_p1 := by wt
  p0_i0 := by rwₒ [← comp_mul_id, p0_i0, id_mul]
  p0_i1 := by rwₒ [← comp_mul_id, p0_i1, zero_mul_arr, src_id, tgt_id]
  p1_i0 := by rwₒ [← comp_mul_id, p1_i0, zero_mul_arr, src_id, tgt_id]
  p1_i1 := by rwₒ [← comp_mul_id, p1_i1, id_mul]
  sum := by rwₒ [← comp_mul_id, ← comp_mul_id, ← add_mul_arr, s.sum, id_mul]

attribute [wt] mulRight_left mulRight_right mulRight_total

theorem box_mul [C.Rectangle]
    (hu : U ≤ s.left.full) (hv : V ≤ s.right.full) (hw : W ≤ X.full) :
    s.box U V * W = (s.mulRight X).box (U * W) (V * W) := by
  rwₒ [box_eq, sup_mul_cut, box_eq, mulRight_i0, mulRight_i1, map_mul_id, map_mul_id]

theorem mat_mul (h : s.Fits t a b c d) (hf : f :ₒ X ⟶ Y) :
    s.mat t a b c d * f =
      (s.mulRight X).mat (t.mulRight Y) (a*f) (b*f) (c*f) (d*f) := by
  refine (eq_mat_iff (by wt) (by wt)).mpr ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [mulRight_i0, mulRight_i1, mulRight_p0, mulRight_p1]
    rwₒ [← comp_mul_comp, ← comp_mul_comp, comp_id, id_comp]
  · rw [entry00 h]
  · rw [entry01 h]
  · rw [entry10 h]
  · rw [entry11 h]

theorem diag_mul (ha : a :ₒ s.left ⟶ t.left) (hd : d :ₒ s.right ⟶ t.right) (hf : f :ₒ X ⟶ Y) :
    s.diag t a d * f =
      (s.mulRight X).diag (t.mulRight Y) (a * f) (d * f) := by
  unfold diag
  rwₒ [mat_mul _ hf, zero_mul_arr, zero_mul_arr, hf.src, hf.tgt]
  rfl

@[simps]
def mulLeft (s : C.Fork) (X : C.Ob) : C.Fork where
  left := X * s.left
  right := X * s.right
  total := X * s.total
  i0 := X.id * s.i0
  i1 := X.id * s.i1
  p0 := X.id * s.p0
  p1 := X.id * s.p1
  on_i0 := by wt
  on_i1 := by wt
  on_p0 := by wt
  on_p1 := by wt
  p0_i0 := by rwₒ [← id_mul_comp, p0_i0, id_mul]
  p0_i1 := by rwₒ [← id_mul_comp, p0_i1, mul_zero_arr, src_id, tgt_id]
  p1_i0 := by rwₒ [← id_mul_comp, p1_i0, mul_zero_arr, src_id, tgt_id]
  p1_i1 := by rwₒ [← id_mul_comp, p1_i1, id_mul]
  sum := by rwₒ [← id_mul_comp, ← id_mul_comp, ← mul_add_arr, s.sum, id_mul]

attribute [wt] mulLeft_left mulLeft_right mulLeft_total

theorem mul_box [C.Rectangle]
    (hu : U ≤ s.left.full) (hv : V ≤ s.right.full) (hw : W ≤ X.full) :
    W * s.box U V = (s.mulLeft X).box (W * U) (W * V) := by
  rwₒ [box_eq, mul_sup_cut, box_eq, mulLeft_i0, mulLeft_i1, map_id_mul, map_id_mul]

theorem mul_mat (h : s.Fits t a b c d) (hf : f :ₒ X ⟶ Y) :
    f * s.mat t a b c d =
      (s.mulLeft X).mat (t.mulLeft Y) (f*a) (f*b) (f*c) (f*d) := by
  refine (eq_mat_iff (by wt) (by wt)).mpr ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [mulLeft_i0, mulLeft_i1, mulLeft_p0, mulLeft_p1]
    rwₒ [← comp_mul_comp, ← comp_mul_comp, comp_id, id_comp]
  · rw [entry00 h]
  · rw [entry01 h]
  · rw [entry10 h]
  · rw [entry11 h]

theorem mul_diag (ha : a :ₒ s.left ⟶ t.left) (hd : d :ₒ s.right ⟶ t.right) (hf : f :ₒ X ⟶ Y) :
    f * s.diag t a d =
      (s.mulLeft X).diag (t.mulLeft Y) (f * a) (f * d) := by
  unfold diag
  rwₒ [mul_mat _ hf, mul_zero_arr, mul_zero_arr, hf.src, hf.tgt]
  rfl

end Fork

namespace Ob
variable [C.Tensor]

/-- Doubling by tensoring with the pair of units. -/
def twice (X : C.Ob) : C.Fork :=
  (((1 : C.Ob).fork 1).mulLeft X).relabel X X (X * (1 ⊞ 1)) (by wt) (by wt) (by wt)

variable (X : C.Ob)

theorem twice_eq : X.twice = ((1 : C.Ob).fork 1).mulLeft X := Fork.relabel_eq ..

@[simp, wt] theorem twice_left : X.twice.left = X := rfl
@[simp, wt] theorem twice_right : X.twice.right = X := rfl
@[simp, wt] theorem twice_total : X.twice.total = X * (1 ⊞ 1) := rfl

theorem twice_i0 : X.twice.i0 = X.id * (1 : C.Ob).inl 1 := rfl
theorem twice_i1 : X.twice.i1 = X.id * (1 : C.Ob).inr 1 := rfl
theorem twice_p0 : X.twice.p0 = X.id * (1 : C.Ob).fst 1 := rfl
theorem twice_p1 : X.twice.p1 = X.id * (1 : C.Ob).snd 1 := rfl

variable {X} {Y : C.Ob}

theorem twice_box [C.Rectangle] {U : C.Cut} (h : U ≤ X.full) :
    X.twice.box U U = U * (1 ⊞ 1 : C.Ob).full := by
  let s := (1 : C.Ob).fork 1
  change _ = U * s.total.full
  rw [twice_eq, ← s.box_full, Fork.mul_box le_rfl le_rfl h]
  simp only [s, fork_left, fork_right, full_one, mul_one]

theorem twice_diag {f : C.Arr} (hf : f :ₒ X ⟶ Y) :
    X.twice.diag Y.twice f f = f * (1 ⊞ 1 : C.Ob).id := by
  let s := (1 : C.Ob).fork 1
  change _ = f * s.total.id
  rwₒ [twice_eq, twice_eq, ← s.diag_id, Fork.mul_diag _ _ hf]
  simp only [s, fork_left, fork_right, id_one, mul_one]

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
