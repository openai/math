module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.AxisMaps

/-!
# Intersection form

`B.cls d`: spectral class of a divisor. `B.form d`: half self-intersection.
`B.cross d e`: intersection of divisors, extending Age.Score.I.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

namespace Surface

open Analysis.Langlands

variable (B : Surface G)

@[expose] section

/-- Spectral class of a divisor. -/
def cls : B.D →ₗ[ℝ] B.score.Space :=
  B.score.vec ∘ₗ B.age.toLinearMap

theorem cls_eq (d) : B.cls d = B.score.vec (B.age d) := rfl

@[simp] theorem cls_rel (f) : B.cls (B.rel f) = B.score.vec f := by rw [cls_eq, age_rel]

theorem cls_eq_zero {d} : B.cls d = 0 ↔ d ∈ B.D.pr :=
  (B.mem_pr d).symm

@[simp] theorem cls_pr (d : B.D.pr) : B.cls d = 0 := B.cls_eq_zero.mpr d.property

theorem denseRange_cls (h : DenseRange B.score.vec) : DenseRange B.cls :=
  h.mono (by rintro _ ⟨f, rfl⟩; exact ⟨_, B.cls_rel f⟩)

/-- Half self-intersection. -/
def form (d : B.D) : ℝ :=
  B.D.deg d false * B.D.deg d true - ‖B.cls d‖ ^ 2 / 2

/-- Intersection bilinear form. -/
def cross : B.D →ₗ[ℝ] B.D →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun d e => B.D.deg d false * B.D.deg e true + B.D.deg d true * B.D.deg e false
      - ⟪B.cls d, B.cls e⟫)
    (by intros; simp [inner_add_left]; ring)
    (by intros; simp [inner_smul_left]; ring)
    (by intros; simp [inner_add_right]; ring)
    (by intros; simp [inner_smul_right]; ring)

theorem cross_eq (d e : B.D) :
    B.cross d e = B.D.deg d false * B.D.deg e true + B.D.deg d true * B.D.deg e false
      - ⟪B.cls d, B.cls e⟫ := rfl

theorem cross_comm (d e) : B.cross d e = B.cross e d := by
  rw [cross_eq, cross_eq, real_inner_comm]
  ring

theorem cross_self (d) : B.cross d d = 2 * B.form d := by
  rw [cross_eq, form, real_inner_self_eq_norm_sq]
  ring

theorem cross_rel (f g) : B.cross (B.rel f) (B.rel g) = B.score.I f g := by
  simp only [cross_eq, cls_rel, deg_rel, moment_h, moment_v, Age.Score.I_def]
  ring

@[simp] theorem form_zero : B.form 0 = 0 := by simp [form]

theorem form_add (d e) : B.form (d + e) = B.form d + B.form e + B.cross d e := by
  simp only [form, map_add, Pi.add_apply, norm_add_sq_real, cross_eq]
  ring

@[simp] theorem form_neg (d) : B.form (-d) = B.form d := by simp [form]

theorem form_sub (d e) : B.form (d - e) = B.form d + B.form e - B.cross d e := by
  rw [sub_eq_add_neg, form_add, form_neg, map_neg, sub_eq_add_neg]

theorem form_smul (c : ℝ) (d) : B.form (c • d) = c ^ 2 * B.form d := by
  simp only [form, map_smul, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem form_pr (d : B.D.pr) : B.form d = B.D.deg d false * B.D.deg d true := by simp [form]

theorem form_rel (f) : B.form (B.rel f) = Age.H f * Age.V f - B.score.Q f := by
  rw [form, cls_rel, deg_rel, moment_h, moment_v, Age.Score.Q]

end

end Surface

end OAI.NumberTheory.Langlands.BlochKato
