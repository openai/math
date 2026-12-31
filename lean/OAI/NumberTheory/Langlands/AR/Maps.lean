module

public import OAI.NumberTheory.Langlands.AR.Determinant

/-!
# Strict arrows and arrows in a neutral system

Equality of degree across the image coimage comparison ensures degree subtraction for cuts
within the image, specialization of kernels/images, and specialization compatibility for
cuts across that comparison. In a neutral system all arrows are strict.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

variable {I : Type} {n : I → ℝ} (R : AR n) {X Y Z : R.C}

/-- Equality of image/coimage degree. -/
def Strict (f : Mor X Y) : Prop :=
  R.d Y (R.gen.map f).range + R.d X (R.gen.map f).ker = R.d X ⊤

variable {R} {f : Mor X Y} {g : Mor Y Z} {U : Sb (R.gen X)} {V : Sb (R.gen Y)}

namespace Strict

theorem pull (h : R.Strict f) (hv : V ≤ (R.gen.map f).range) :
    R.d X ((R.gen.map f).pull V) = R.d X (R.gen.map f).ker + R.d Y V := by
  apply le_antisymm
  · refine (R.d_push f _).trans ?_
    rw [Mor.push_pull, inf_eq_left.mpr hv,
      inf_eq_right.mpr ((R.gen.map f).ker_le_pull V), add_comm]
  · have he := R.d_pull f V
    rw [sup_eq_left.mpr hv, ← h, add_assoc,
      ← EReal.coe_toReal (R.d_ne_top _ _) (R.d_range_ne_bot f)] at he
    exact ((EReal.addLECancellable_coe _).add_le_add_iff_left).mp he

theorem push (h : R.Strict f) (hu : (R.gen.map f).ker ≤ U) :
    R.d X U = R.d X (R.gen.map f).ker + R.d Y ((R.gen.map f).push U) := by
  rw [← h.pull ((R.gen.map f).push_le_range U), Mor.pull_push, sup_eq_left.mpr hu]

theorem loss (h : R.Strict f) (v : I) (a b : ℝ) :
    R.loss v f ⊤ ⊥ a b = 0 :=
  R.loss_zero_of_eq v f (R.d_top_ne_bot _) (by simp) (by simpa using h.le) a b

theorem sp_ker (h : R.Strict f) (v : I) (a b : ℝ) :
    R.sp v (R.gen.map f).ker a b = ((R.winAt v a b).map f).ker := by
  simpa using (R.loss_eq_zero ..).mp (h.loss v a b)

theorem sp_range (h : R.Strict f) (v : I) (a b : ℝ) :
    R.sp v (R.gen.map f).range a b = ((R.winAt v a b).map f).range := by
  simpa using (R.loss_eq_zero' ..).mp (h.loss v a b)

private theorem rk_pull {C : Ac} [Abel C] [Measured C] {A B : C} {k : Mor A B}
    {W : Sb B} (hw : W ≤ k.range) : rk (k.pull W) = rk W + rk k.ker := by
  rw [Sb.rk_eq, Length.sb_pull, inf_eq_left.mpr hw]
  rfl

theorem sp_pull (h : R.Strict f) (hv : V ≤ (R.gen.map f).range) (v : I) (a b : ℝ) :
    R.sp v ((R.gen.map f).pull V) a b = ((R.winAt v a b).map f).pull (R.sp v V a b) := by
  refine eq_of_le_of_rk_ge (R.sp_pull_le ..) ?_
  have h' := (R.sp_mono v hv a b).trans_eq (h.sp_range v a b)
  rw [rk_pull h', ← h.sp_ker, R.rk_sp, R.rk_sp, R.rk_sp, rk_pull hv, mul_add]

theorem sp_push (h : R.Strict f) (hu : (R.gen.map f).ker ≤ U) (v : I) (a b : ℝ) :
    R.sp v ((R.gen.map f).push U) a b = ((R.winAt v a b).map f).push (R.sp v U a b) := by
  have hh := (R.gen.map f).push_le_range U
  have he := h.sp_pull hh v a b
  rw [Mor.pull_push, sup_eq_left.mpr hu] at he
  rw [he, Mor.push_pull, inf_eq_left.mpr ((R.sp_mono v hh a b).trans_eq (h.sp_range v a b))]

theorem monic (h : R.Strict f) (hf : (R.gen.map f).Monic) (v : I) (a b : ℝ) :
    ((R.winAt v a b).map f).Monic := by
  rw [Mor.monic_iff_ker, ← h.sp_ker, hf.ker, sp_bot]

theorem epic (h : R.Strict f) (hf : (R.gen.map f).Epic) (v : I) (a b : ℝ) :
    ((R.winAt v a b).map f).Epic := by
  rw [Mor.epic_iff_range, ← h.sp_range, hf.range, sp_top]

theorem exact (hf : R.Strict f) (hg : R.Strict g) (he : ExactA (R.gen.map f) (R.gen.map g))
    (v : I) (a b : ℝ) :
    ExactA ((R.winAt v a b).map f) ((R.winAt v a b).map g) := by
  rw [ExactA.iff_range, ← hf.sp_range, ← hg.sp_ker, he.range]

end Strict

namespace Flat

variable (h : R.Flat)
include h

theorem d_le_push (f : Mor X Y) (U : Sb (R.gen X)) :
    R.d X U ≤ R.d Y ((R.gen.map f).push U) :=
  (R.d_push f U).trans (add_le_of_nonpos_right (h.d_nonpos _ _))

theorem d_le_pull (f : Mor X Y) (V : Sb (R.gen Y)) :
    R.d Y V ≤ R.d X ((R.gen.map f).pull V) := by
  have he := R.d_pull f V
  rw [h.d_top, zero_add] at he
  exact he.trans (add_le_of_nonpos_left (h.d_nonpos _ _))

theorem d_push_zero (f : Mor X Y) (hu : R.d X U = 0) :
    R.d Y ((R.gen.map f).push U) = 0 :=
  le_antisymm (h.d_nonpos ..) (hu.ge.trans (h.d_le_push ..))

theorem d_pull_zero (f : Mor X Y) (hv : R.d Y V = 0) :
    R.d X ((R.gen.map f).pull V) = 0 :=
  le_antisymm (h.d_nonpos ..) (hv.ge.trans (h.d_le_pull ..))

theorem d_range (f : Mor X Y) : R.d Y (R.gen.map f).range = 0 := by
  simpa using h.d_push_zero f (h.d_top _)

theorem d_ker (f : Mor X Y) : R.d X (R.gen.map f).ker = 0 := by
  simpa using h.d_pull_zero f (R.d_bot _)

theorem strict (f : Mor X Y) : R.Strict f := by
  rw [Strict, h.d_range, h.d_ker, h.d_top, add_zero]

theorem d_push_of_ker_le (hu : (R.gen.map f).ker ≤ U) :
    R.d Y ((R.gen.map f).push U) = R.d X U := by
  rw [(h.strict f).push hu, h.d_ker, zero_add]

theorem d_pull_of_le_range (hv : V ≤ (R.gen.map f).range) :
    R.d X ((R.gen.map f).pull V) = R.d Y V := by
  rw [(h.strict f).pull hv, h.d_ker, zero_add]

theorem d_push (hf : (R.gen.map f).Monic) (U : Sb (R.gen X)) :
    R.d Y ((R.gen.map f).push U) = R.d X U :=
  h.d_push_of_ker_le (by rw [hf.ker]; exact bot_le)

theorem d_pull (hf : (R.gen.map f).Epic) (V : Sb (R.gen Y)) :
    R.d X ((R.gen.map f).pull V) = R.d Y V :=
  h.d_pull_of_le_range (by rw [hf.range]; exact le_top)

theorem sp_push (hf : (R.gen.map f).Monic) (U : Sb (R.gen X)) (v : I) (a b : ℝ) :
    R.sp v ((R.gen.map f).push U) a b = ((R.winAt v a b).map f).push (R.sp v U a b) :=
  (h.strict f).sp_push (by rw [hf.ker]; exact bot_le) ..

theorem sp_pull (hf : (R.gen.map f).Epic) (V : Sb (R.gen Y)) (v : I) (a b : ℝ) :
    R.sp v ((R.gen.map f).pull V) a b = ((R.winAt v a b).map f).pull (R.sp v V a b) :=
  (h.strict f).sp_pull (by rw [hf.range]; exact le_top) ..

theorem loss_zero (f : Mor X Y) (hu : R.d X U = 0) (hv : R.d Y V = 0)
    (v : I) (a b : ℝ) :
    R.loss v f U V a b = 0 := by
  apply R.loss_zero_of_eq v f (by simp [hu]) (by simp [hv])
  rw [hu, hv, add_zero]
  exact add_nonpos (h.d_nonpos ..) (h.d_nonpos ..)

theorem sp_push_zero (f : Mor X Y) (hu : R.d X U = 0) (v : I) (a b : ℝ) :
    R.sp v ((R.gen.map f).push U) a b = ((R.winAt v a b).map f).push (R.sp v U a b) := by
  simpa using (R.loss_eq_zero' ..).mp (h.loss_zero f hu (R.d_bot Y) v a b)

theorem sp_pull_zero (f : Mor X Y) (hv : R.d Y V = 0) (v : I) (a b : ℝ) :
    R.sp v ((R.gen.map f).pull V) a b = ((R.winAt v a b).map f).pull (R.sp v V a b) := by
  simpa using (R.loss_eq_zero ..).mp (h.loss_zero f (h.d_top X) hv v a b)

variable {U' : Sb (R.gen X)}

theorem d_inf_zero (hu : R.d X U = 0) (hu' : R.d X U' = 0) :
    R.d X (U ⊓ U') = 0 := by
  have he := R.d_super X U U'
  rw [hu, hu', add_zero] at he
  exact le_antisymm (h.d_nonpos ..) (he.trans (add_le_of_nonpos_left (h.d_nonpos ..)))

theorem d_sup_zero (hu : R.d X U = 0) (hu' : R.d X U' = 0) :
    R.d X (U ⊔ U') = 0 := by
  have he := R.d_super X U U'
  rw [hu, hu', add_zero] at he
  exact le_antisymm (h.d_nonpos ..) (he.trans (add_le_of_nonpos_right (h.d_nonpos ..)))

theorem defect_zero (hu : R.d X U = 0) (hu' : R.d X U' = 0) (v : I) (a b : ℝ) :
    R.defect v U U' a b = 0 := by
  rw [← loss_aid]
  exact h.loss_zero _ hu hu' ..

theorem sp_inf_zero (hu : R.d X U = 0) (hu' : R.d X U' = 0) (v : I) (a b : ℝ) :
    R.sp v (U ⊓ U') a b = R.sp v U a b ⊓ R.sp v U' a b :=
  (R.defect_eq_zero ..).mp (h.defect_zero hu hu' ..)

theorem sp_sup_zero (hu : R.d X U = 0) (hu' : R.d X U' = 0) (v : I) (a b : ℝ) :
    R.sp v (U ⊔ U') a b = R.sp v U a b ⊔ R.sp v U' a b :=
  (R.defect_eq_zero' ..).mp (h.defect_zero hu hu' ..)

end Flat

end OAI.NumberTheory.Langlands.AR
