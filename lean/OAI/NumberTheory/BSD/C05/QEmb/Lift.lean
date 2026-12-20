module

public import OAI.NumberTheory.BSD.C04.ColRat
public import OAI.NumberTheory.BSD.C04.ColSq
public import OAI.NumberTheory.BSD.C05.QEmb.Width
public import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Columns and walls under rational changes of frame

Labels stay unchanged; thickness must acquire the square of the
normalization factor. This is a formal transport of walls, not claiming
geometric equivariance under arbitrary frame changes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD

open Matrix

variable {ι κ σ : Type*}

namespace Col

lemma exists_image [Fintype ι] [Finite κ] (c : Col ι) (e : QEmb ι κ) :
    ∃ p : ℚ × Col κ, 0 < p.1 ∧ e.mat *ᵥ c.vec ℚ = p.1 • p.2.vec ℚ := by
  have h : e.mat *ᵥ c.vec ℚ ≠ 0 :=
    fun hz => c.vec_ne_zero ℚ (e.mat_injective (hz.trans (mulVec_zero _).symm))
  exact ⟨(content _, ofRat _ h), content_pos h, (smul_ofRat _ h).symm⟩

def lift [Finite ι] [Finite κ] (c : Col ι) (e : QEmb ι κ) : Col κ :=
  letI := Fintype.ofFinite ι
  (c.exists_image e).choose.2

def factor [Finite ι] [Finite κ] (c : Col ι) (e : QEmb ι κ) : ℚ :=
  letI := Fintype.ofFinite ι
  (c.exists_image e).choose.1

lemma factor_pos [Finite ι] [Finite κ] (c : Col ι) (e : QEmb ι κ) :
    0 < c.factor e :=
  letI := Fintype.ofFinite ι
  (c.exists_image e).choose_spec.1

lemma mat_mulVec_vec [inst : Fintype ι] [Finite κ] (c : Col ι) (e : QEmb ι κ) :
    e.mat *ᵥ c.vec ℚ = c.factor e • (c.lift e).vec ℚ := by
  rw [Subsingleton.elim inst (Fintype.ofFinite ι)]
  let := Fintype.ofFinite ι
  exact (c.exists_image e).choose_spec.2

lemma M_mulVec_vec [Fintype ι] [Finite κ] (c : Col ι) (e : QEmb ι κ)
    (K : Type*) [Field K] [CharZero K] :
    e.M K *ᵥ c.vec K = (c.factor e : K) • (c.lift e).vec K := by
  ext j
  simpa [mulVec, dotProduct, QEmb.M_apply] using
    congrArg (fun q : ℚ => (q : K)) (congrFun (c.mat_mulVec_vec e) j)

lemma lift_unique [Fintype ι] [Finite κ] (c : Col ι) (e : QEmb ι κ)
    {q : ℚ} {d : Col κ} (hq : 0 < q) (h : e.mat *ᵥ c.vec ℚ = q • d.vec ℚ) :
    c.factor e = q ∧ c.lift e = d := by
  have hp := c.factor_pos e
  exact (eq_or_neg_of_smul_vec hp.ne' ((c.mat_mulVec_vec e).symm.trans h)).resolve_right
    (fun he => ((neg_neg_of_pos hq).trans hp).ne he.1.symm)

variable [Finite ι] [Finite κ] [Finite σ]

lemma lift_sq (c : Col ι) (e : QEmb ι κ)
    (R : Type*) [Field R] [StarRing R] [TrivialStar R] [CharZero R] :
    (c.sq R).lift e = ((c.factor e : R) ^ 2) • (c.lift e).sq R := by
  cases nonempty_fintype ι
  apply Herm.mat_injective
  rw [Herm.mat_lift, sq_eq, Herm.mat_outer, star_trivial, mul_vecMulVec,
    vecMulVec_mul, vecMul_transpose, M_mulVec_vec]
  ext
  simp [vecMulVec_apply, sq_apply, pow_two]
  ac_rfl

private lemma comp_aux (c : Col ι) (d : QEmb ι κ) (e : QEmb κ σ) :
    c.factor (e.comp d) = c.factor d * (c.lift d).factor e ∧
    c.lift (e.comp d) = (c.lift d).lift e := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  apply c.lift_unique _ (mul_pos (factor_pos ..) (factor_pos ..))
  rw [QEmb.mat_comp, ← mulVec_mulVec, mat_mulVec_vec, mulVec_smul, mat_mulVec_vec, mul_smul]

lemma lift_lift (c : Col ι) (d : QEmb ι κ) (e : QEmb κ σ) :
    (c.lift d).lift e = c.lift (e.comp d) :=
  (comp_aux c d e).2.symm

lemma factor_comp (c : Col ι) (e : QEmb κ σ) (d : QEmb ι κ) :
    c.factor (e.comp d) = c.factor d * (c.lift d).factor e :=
  (comp_aux c d e).1

private lemma neg_aux (c : Col ι) (e : QEmb ι κ) :
    (-c).factor e = c.factor e ∧ (-c).lift e = -(c.lift e) := by
  cases nonempty_fintype ι
  apply lift_unique _ _ (factor_pos ..)
  rw [vec_neg, mulVec_neg, mat_mulVec_vec, vec_neg, smul_neg]

lemma lift_neg (c : Col ι) (e : QEmb ι κ) : (-c).lift e = -(c.lift e) :=
  (neg_aux c e).2

@[simp] lemma factor_neg (c : Col ι) (e : QEmb ι κ) : (-c).factor e = c.factor e :=
  (neg_aux c e).1

lemma Parallel.factor_eq {c d : Col ι} (h : c.Parallel d) (e : QEmb ι κ) :
    c.factor e = d.factor e := h.congr (factor · e) (factor_neg · e)

private lemma pad_aux (c : Col ι) (f : ι ↪ κ) :
    c.factor (.pad f) = 1 ∧ c.lift (.pad f) = c.pad f := by
  classical
  cases nonempty_fintype ι
  apply lift_unique _ _ one_pos
  ext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    simp [mulVec, dotProduct, QEmb.mat_pad_apply]
  have h (i) : j ≠ f i := fun he => hj ⟨i,he.symm⟩
  simp [mulVec, dotProduct, QEmb.mat_pad_apply, h, pad_apply_of_notMem _ _ hj]

lemma lift_pad (c : Col ι) (f : ι ↪ κ) : c.lift (.pad f) = c.pad f :=
  (pad_aux c f).2

@[simp] lemma factor_pad (c : Col ι) (f : ι ↪ κ) : c.factor (.pad f) = 1 :=
  (pad_aux c f).1

@[simp] lemma lift_id (c : Col ι) : c.lift (.id _) = c := by simp [QEmb.id, lift_pad]
@[simp] lemma factor_id (c : Col ι) : c.factor (.id _) = 1 := factor_pad ..

lemma lift_injective (e : QEmb ι κ) : Function.Injective (lift · e) := by
  cases nonempty_fintype ι
  intro c d h
  dsimp only at h
  have hcd : d.factor e • c.vec ℚ = c.factor e • d.vec ℚ := by
    apply e.mat_injective
    rw [mulVec_smul, mat_mulVec_vec, h, mulVec_smul, mat_mulVec_vec, smul_comm]
  exact ((eq_or_neg_of_smul_vec (d.factor_pos e).ne' hcd).resolve_right fun he =>
    ((neg_neg_of_pos (c.factor_pos e)).trans (d.factor_pos e)).ne he.1.symm).2

@[simp] lemma lift_inj (e : QEmb ι κ) {c d : Col ι} :
    c.lift e = d.lift e ↔ c = d := (lift_injective e).eq_iff

@[simp] lemma Parallel.lift_iff (e : QEmb ι κ) {c d : Col ι} :
    (c.lift e).Parallel (d.lift e) ↔ c.Parallel d := by
  simp [Parallel, ← lift_neg]

lemma Parallel.lift {c d : Col ι} (h : c.Parallel d) (e : QEmb ι κ) :
    (c.lift e).Parallel (d.lift e) := (lift_iff e).mpr h

end Col

namespace Wall

variable [Finite ι] [Finite κ] [Finite σ]

def push (w : Wall ι) (e : QEmb ι κ) : Wall κ :=
  lift (fun c i => (c.lift e).wall i) (by simp [Col.lift_neg]) w

lemma push_wall (c : Col ι) (i : ℤ) (e : QEmb ι κ) :
    (c.wall i).push e = (c.lift e).wall i := rfl

lemma push_injective (e : QEmb ι κ) : Function.Injective (push · e) := by
  intro w v
  cases w
  cases v
  simp [push_wall, Col.wall_eq_wall, ← Col.lift_neg]

@[simp] lemma push_inj (e : QEmb ι κ) {w v : Wall ι} :
    w.push e = v.push e ↔ w = v := (push_injective e).eq_iff

def pushEmb (e : QEmb ι κ) : Wall ι ↪ Wall κ :=
  ⟨_, push_injective e⟩

@[simp] lemma pushEmb_apply (e : QEmb ι κ) (w) : pushEmb e w = w.push e := rfl

lemma col_push_parallel (w : Wall ι) (e : QEmb ι κ) :
    (w.push e).col.Parallel (w.col.lift e) := by
  have h : w.push e = (w.col.lift e).wall w.label := by rw [← push_wall, wall_col]
  rw [h]
  exact col_parallel ..

@[simp] lemma push_alt_push (w v : Wall ι) (e : QEmb ι κ) :
    (w.push e).Alt (v.push e) ↔ w.Alt v := by
  rw [Alt, Alt, Ne, push_inj, ← Col.Parallel.lift_iff e (c := w.col) (d := v.col)]
  exact and_congr ⟨fun h => ((col_push_parallel w e).symm.trans h).trans (col_push_parallel v e),
    fun h => ((col_push_parallel w e).trans h).trans (col_push_parallel v e).symm⟩ Iff.rfl

lemma Alt.push {w v : Wall ι} (h : w.Alt v) (e : QEmb ι κ) :
    (w.push e).Alt (v.push e) := (push_alt_push _ _ _).mpr h

lemma push_push (w : Wall ι) (d : QEmb ι κ) (e : QEmb κ σ) :
    (w.push d).push e = w.push (e.comp d) := by
  cases w
  simp [push_wall, Col.lift_lift]

lemma push_pad (w : Wall ι) (f : ι ↪ κ) :
    w.push (.pad f) = w.pad f := by
  cases w
  simp [push_wall, Col.lift_pad, pad_wall]

@[simp] lemma push_id (w : Wall ι) : w.push (.id _) = w := by simp [QEmb.id, push_pad]

/-- Thickness ratio. -/
def ratio (w : Wall ι) (e : QEmb ι κ) : ℚ := w.col.factor e ^ 2

lemma ratio_wall (c : Col ι) (i : ℤ) (e : QEmb ι κ) :
    (c.wall i).ratio e = c.factor e ^ 2 := by
  rw [ratio, (col_parallel c i).factor_eq e]

lemma Alt.ratio_eq {w v : Wall ι} (h : w.Alt v) (e : QEmb ι κ) :
    w.ratio e = v.ratio e := by rw [ratio, ratio, h.1.factor_eq e]

lemma ratio_pos (w : Wall ι) (e : QEmb ι κ) : 0 < w.ratio e :=
  pow_pos (Col.factor_pos ..) _

lemma ratio_comp (w : Wall ι) (e : QEmb κ σ) (d : QEmb ι κ) :
    w.ratio (e.comp d) = w.ratio d * (w.push d).ratio e := by
  rw [ratio, ratio, ratio, Col.factor_comp, mul_pow, (col_push_parallel w d).factor_eq]

@[simp] lemma ratio_pad (w : Wall ι) (f : ι ↪ κ) :
    w.ratio (.pad f) = 1 := by simp [ratio]

@[simp] lemma ratio_id (w : Wall ι) : w.ratio (.id _) = 1 := ratio_pad ..

lemma lift_sq (w : Wall ι) (e : QEmb ι κ)
    (R : Type*) [Field R] [StarRing R] [TrivialStar R] [CharZero R] :
    (w.sq R).lift e = (w.ratio e : R) • (w.push e).sq R := by
  cases w
  simp [ratio_wall, push_wall, Col.lift_sq, Rat.cast_pow]

end Wall

end OAI.NumberTheory.BSD
