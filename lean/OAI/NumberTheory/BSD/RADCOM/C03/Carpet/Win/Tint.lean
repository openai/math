module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Trial
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops

/-!
# Tilts on two references

The conditioning argument needs only tilts on **two** references
(with a common weight). Adding a tilt preserves proper usc
supermodularity. We work on full rank lattices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

namespace Tint

variable {L M : Type*} (t : Tint L)

@[simp] lemma map_u (f : L → M) : (t.map f).u = f t.u := rfl
@[simp] lemma map_v (f : L → M) : (t.map f).v = f t.v := rfl
@[simp] lemma map_w (f : L → M) : (t.map f).w = t.w := rfl
@[simp] lemma zero_w [Bot L] : (0 : Tint L).w = 0 := rfl

variable [RankLat L]

@[simp] lemma add_reg (D : Deg L ℝ) : (t.add D).Reg = D.Reg := rfl
@[simp] lemma add_deg (D : Deg L ℝ) (x) : (t.add D).deg x = D.deg x + t.val x := rfl

lemma val_of_w_zero (h : t.w = 0) (x) : t.val x = 0 := by rw [val, h, zero_mul]

lemma add_of_w_zero (h : t.w = 0) (D : Deg L ℝ) : t.add D = D := by
  ext <;> simp [t.val_of_w_zero h]

@[simp] lemma val_zero (x : L) : (0 : Tint L).val x = 0 := val_of_w_zero _ rfl x

@[simp] lemma add_zero_tint (D : Deg L ℝ) : (0 : Tint L).add D = D :=
  add_of_w_zero _ rfl D

lemma add_commute (s : Tint L) (D : Deg L ℝ) : t.add (s.add D) = s.add (t.add D) := by
  ext
  · rfl
  · simp only [add_deg]
    exact add_right_comm ..

lemma monotone : Monotone t.val := fun _ _ h =>
  mul_le_mul_of_nonneg_left (add_le_add (len_mono (inf_le_inf_right _ h))
    (len_mono (inf_le_inf_right _ h))) t.nonneg

lemma val_nonneg (x) : 0 ≤ t.val x :=
  mul_nonneg t.nonneg (add_nonneg (len_nonneg _) (len_nonneg _))

@[simp] lemma val_bot : t.val ⊥ = 0 := by simp [val, len_bot_eq]

lemma val_top : t.val ⊤ = t.w * (len t.u + len t.v) := by simp [val]

lemma val_le (x) : t.val x ≤ 2 * t.w * len x := by
  calc
    _ ≤ t.w * (len x + len x) := mul_le_mul_of_nonneg_left
      (add_le_add (len_mono inf_le_left) (len_mono inf_le_left)) t.nonneg
    _ = _ := by ring

lemma continuous : Continuous t.val := by unfold val; fun_prop

lemma inf_pair (z x y : L) :
    len (x ⊓ z) + len (y ⊓ z) ≤ len (x ⊓ y ⊓ z) + len ((x ⊔ y) ⊓ z) := by
  rw [← len_val, inf_inf_inf_comm, inf_idem]
  exact add_le_add le_rfl (len_mono (sup_le (inf_le_inf_right _ le_sup_left)
    (inf_le_inf_right _ le_sup_right)))

lemma supermod (x y) : t.val x + t.val y ≤ t.val (x ⊓ y) + t.val (x ⊔ y) := by
  unfold val
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ t.nonneg
  linarith only [inf_pair t.u x y, inf_pair t.v x y]

lemma full {D : Deg L ℝ} (h : D.Full) : (t.add D).Full where
  toGood := h.toGood.plus _ t.val_bot t.supermod t.continuous
    ⟨_, fun _ _ => t.monotone le_top⟩
  top := h.top

lemma abs_val_sub (x y) : |t.val x - t.val y| ≤ 2 * t.w * dist x y := by
  rw [dist_eq_d1]
  unfold val
  rw [← mul_sub, add_sub_add_comm, abs_mul, abs_of_nonneg t.nonneg]
  calc
    _ ≤ t.w * (d1 x y + d1 x y) := mul_le_mul_of_nonneg_left
      ((abs_add_le ..).trans (add_le_add ((abs_sub_le_d1 ..).trans (d1_inf_right_le ..))
        ((abs_sub_le_d1 ..).trans (d1_inf_right_le ..)))) t.nonneg
    _ = _ := by ring

lemma ref_dist {s : Tint L} (h : s.w = t.w) (x) :
    |t.val x - s.val x| ≤ t.w * (dist t.u s.u + dist t.v s.v) := by
  unfold val
  rw [dist_eq_d1, dist_eq_d1, h, ← mul_sub, add_sub_add_comm, abs_mul, abs_of_nonneg t.nonneg]
  exact mul_le_mul_of_nonneg_left
    ((abs_add_le ..).trans (add_le_add ((abs_sub_le_d1 ..).trans (d1_inf_left_le ..))
      ((abs_sub_le_d1 ..).trans (d1_inf_left_le ..)))) t.nonneg

end Tint

variable {S : Studio} (Q : Carpet S) {A B C D : S.Obj}

/-- Degree tilted by a two-reference tint. -/
def dyed (s : Tint (Q.Cut A)) := s.add (Q.D A)

def row (s : Tint (Q.Cut A)) (B : S.Obj) := s.map (Q.right · B)
def col (A : S.Obj) (t : Tint (Q.Cut B)) := t.map (Q.left A)

variable (s : Tint (Q.Cut A)) (t : Tint (Q.Cut B))

lemma full_dyed : (Q.dyed s).Full := s.full (Q.full A)

lemma full_joint : (Q.joint s t).Full :=
  (Q.col A t).full (Q.full_dyed _)

@[simp] lemma dyed_reg (x) : (Q.dyed s).Reg x ↔ Q.Reg x := Iff.rfl
lemma dyed_deg (x) : (Q.dyed s).deg x = Q.deg x + s.val x := rfl

@[simp] lemma joint_reg (x) : (Q.joint s t).Reg x ↔ Q.Reg x := Iff.rfl
lemma joint_deg (x) : (Q.joint s t).deg x =
    Q.deg x + (Q.row s B).val x + (Q.col A t).val x := rfl

lemma row_right (x) (B) : (Q.row s B).val (Q.right x B) = s.val x * Q.rk B := by
  simp only [row, Tint.val, Tint.map_w, Tint.map_u, Tint.map_v, ← Q.right_inf, len_right]
  ring

lemma col_left (y) (A) : (Q.col A t).val (Q.left A y) = t.val y * Q.rk A := by
  simp only [col, Tint.val, Tint.map_w, Tint.map_u, Tint.map_v, ← Q.left_inf, len_left]
  ring

lemma tint_iso {f : S.Hom A B} (hf : S.IsIso f) (x)
    (hw : s.w = t.w) (hu : Q.map f s.u = t.u) (hv : Q.map f s.v = t.v) :
    t.val (Q.map f x) = s.val x := by
  simp only [Tint.val, ← hu, ← hv, ← Q.map_inf hf, Q.len_map_iso hf, hw]

lemma row_whisker {f : S.Hom B C} (hf : S.IsIso f) (x) :
    (Q.row s C).val (Q.map (S.whisker A f) x) = (Q.row s B).val x :=
  Q.tint_iso _ _ (hf.whisker A) _ rfl (Q.map_whisker_right hf _) (Q.map_whisker_right hf _)

lemma row_assoc (x : Q.Cut (A * B * C)) :
    (Q.row s (B * C)).val (Q.map (S.transport (mul_assoc A B C)) x) =
      (Q.row (Q.row s B) C).val x :=
  Q.tint_iso _ _ (S.transport_iso _) _ rfl (Q.right_mul ..) (Q.right_mul ..)

lemma row_braid (x : Q.Cut (B * A)) :
    (Q.row s B).val (Q.map (S.braid B A) x) = (Q.col B s).val x :=
  Q.tint_iso _ _ (S.braid_iso ..) _ rfl (Q.braid_left ..) (Q.braid_left ..)

lemma col_braid (x : Q.Cut (B * A)) :
    (Q.col A t).val (Q.map (S.braid B A) x) = (Q.row t A).val x :=
  Q.tint_iso _ _ (S.braid_iso ..) _ rfl (Q.braid_right ..) (Q.braid_right ..)

lemma row_block {i : S.Hom B D} {j : S.Hom C D} {p q} (d : S.Double i j p q) (x y) :
    (Q.row s D).val (Q.block (S.whisker A i) (S.whisker A j) x y) =
      (Q.row s B).val x + (Q.row s C).val y := by
  simp only [row, Tint.val, Tint.map_w, Tint.map_u, Tint.map_v, ← Q.block_right d,
    ← Q.block_inf (d.whisker A), Q.len_block (d.whisker A)]
  ring

lemma row_strip {x x' : Q.Cut A} (h : x ≤ x') {y : Q.Cut B} (ho : ∀ z : Q.Cut A, Q.Orth z y) :
    (Q.row s B).val (Q.strip x x' y) =
      s.val x * Q.rk B + (s.val x' - s.val x) * len y := by
  simp only [row, Tint.val, Tint.map_w, Tint.map_u, Tint.map_v, Q.len_strip_inf_right h ho]
  ring

lemma row_left (y : Q.Cut B) :
    (Q.row s B).val (Q.left A y) = s.w * (len (Q.box s.u y) + len (Q.box s.v y)) := by
  simp only [row, Tint.val, Tint.map_w, Tint.map_u, Tint.map_v, box, inf_comm]

lemma col_right (x : Q.Cut A) :
    (Q.col A t).val (Q.right x B) = t.w * (len (Q.box x t.u) + len (Q.box x t.v)) := rfl

end OAI.NumberTheory.BSD.RADCOM.Carpet
