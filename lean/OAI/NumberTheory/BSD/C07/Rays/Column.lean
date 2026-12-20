module

public import OAI.NumberTheory.BSD.C07.Rays.Scene
public import OAI.NumberTheory.BSD.C04.Column
public import OAI.NumberTheory.BSD.C07.Pair.Plus.ViewWeight
import OAI.NumberTheory.BSD.C04.Herm.RankOne

/-!
# Full vertical width along the ray

At the path width we will use a vertical slot realization with
a genuine real-width rank-one perturbation. Its span along the combined
column grows with `t`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2

noncomputable section
namespace OAI.NumberTheory.BSD.C07.Rays.Scene
open scoped ComplexOrder

public section

variable {B : Box} {κ η : Type} {Y : Scope} (R : Scene B Y η) (d : View κ Y)

@[expose] def first : SignedAxis κ := ⟨d.e R.y.i, R.s⟩
@[expose] def second : SignedAxis κ := .pos (d.e R.y.j)

lemma idx_ne : (R.first d).idx ≠ (R.second d).idx := d.e.injective.ne R.y.ne

@[expose] def column : Col κ := (R.first d).pair (R.second d)

lemma allowed : (R.column d).Allowed := SignedAxis.allowed_pair ..

lemma column_vec [DecidableEq κ] :
    (R.column d).vec ℚ = Pi.single (d.e R.y.i) ((R.s : ℤ) : ℚ) + Pi.single (d.e R.y.j) 1 := by
  rw [column, SignedAxis.vec_pair (R.idx_ne d), second, SignedAxis.col_pos, Col.vec_axis]
  congr 1
  funext k
  rw [Col.vec_apply, SignedAxis.col_apply, Pi.single_apply, first]
  split <;> simp

lemma full_eq (t) :
    d.full (R.V t) =
      Herm.diag (d.fill (fun _ => R.base)) + t • Herm.outer ((R.column d).vec ℚ) := by
  classical
  rw [R.V_eq, Rat.cast_smul_eq_qsmul, R.column_vec, ← d.full_diagW,
    ← d.full_add_pair]
  rw [Rat.cast_one, Rat.cast_intCast, one_smul]
  rfl

variable [Finite κ] {cv : Color} {d} (hd : d.Valid cv)
include hd

omit [Finite κ] in
private lemma base_pd : (Herm.diag (d.fill (fun _ => R.base))).PD :=
  Herm.pd_diag_iff.mpr (hd.fill_pos fun _ => R.base_pos)

lemma full_pd {t} (ht : 0 ≤ t) : (d.full (R.V t)).PD := by
  rw [R.full_eq]
  exact (R.base_pd hd).mono
    (le_add_of_nonneg_right (smul_nonneg ht ((R.column d).sq_nonneg ℚ)))

lemma span_gt {t} (ht : 0 ≤ t) :
    t < (d.full (R.V t)).span ((R.column d).vec ℚ) := by
  have hv := (R.column d).vec_ne_zero ℚ
  have hp := R.full_pd hd ht
  rw [R.full_eq] at hp ⊢
  rw [(R.base_pd hd).span_add_outer hv hp]
  exact lt_add_of_pos_left _ ((R.base_pd hd).span_pos hv)

end
end OAI.NumberTheory.BSD.C07.Rays.Scene
