module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Study

/-! # Secant bounds in shot units -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι} {K : ℝ}

namespace Shot

open Analysis.Langlands

variable (z : Shot R K)
open scoped RealInnerProductSpace

def wobble (x : z.p.D.X) := (z.st x).δ / z.τ

def pulse (f : Age R.G) (x : z.p.D.X) := ⟪R.M.vec f,z.W x⟫

def jump {X : Type*} (x y m : X) (t : ℝ) (f : X → ℝ) :=
  (1-t)*f x + t*f y - f m

lemma chord_eq (f) (x y m) (t) :
    chord R z.w f (z.st x) (z.st y) (z.st m) t =
      -(z.Λ * jump x y m t (z.pulse f)) := by
  have dif (x y) :
      ⟪R.M.vec f,z.w (z.st x).z⟫ - ⟪R.M.vec f,z.w (z.st y).z⟫ =
        z.Λ * (z.pulse f x - z.pulse f y) := by
    rw [← inner_sub_right,z.w_eq,real_inner_smul_right,inner_sub_right]; rfl
  unfold chord jump
  linear_combination (1-t) * dif m x + t * dif m y

def cost (b : ℝ) (x y m : z.p.D.X) (t : ℝ) :=
  (2*vol b + 2*(vol b)⁻¹) *
    ((1-t)*z.wobble x + t*z.wobble y + 3*z.wobble m)

lemma wave {f C} (F : Flex R f C) (b : ℝ) {x y m : z.p.D.X} {t : ℝ}
    (sp : Spans (z.st x) (z.st y) (z.st m) t) :
    |jump x y m t (z.pulse (f.slide b))| ≤
      2*C * (vol b * jump x y m t z.loss + (vol b)⁻¹ * jump x y m t z.vis +
        z.cost b x y m t) := by
  obtain ⟨_,_,hl⟩ := z.bright
  let D := 2*vol b + 2*(vol b)⁻¹
  have vb : 0 < vol b := Real.exp_pos _
  have dp : 0 < D := by unfold D; positivity
  let s := z.t/D
  have pos : 0 < s := div_pos z.ht dp
  have eq : z.t = s * D := (div_mul_cancel₀ _ dp.ne').symm
  have bound {u} (h : 2*u ≤ D) : 2*(s*u) ≤ z.t := by
    rw [eq,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h pos.le
  have shifted := sp.shifted F hl b (show 0 < s from pos)
    (bound (le_add_of_nonneg_right (by positivity)))
    (bound (le_add_of_nonneg_left (by positivity)))
  have wob (x) : (z.st x).δ = z.wobble x * (s * (2*vol b + 2*(vol b)⁻¹) * z.Λ) :=
    calc
      _ = z.wobble x * z.τ := (div_mul_cancel₀ _ z.τpos.ne').symm
      _ = _ := by rw [τ,eq]
  simp only [wob,z.h_eq,z.v_eq,z.chord_eq,abs_neg,abs_mul,abs_of_pos z.Λpos] at shifted
  apply le_of_mul_le_mul_left _ pos
  apply le_of_mul_le_mul_left _ z.Λpos
  rw [mul_left_comm z.Λ s]
  apply shifted.trans_eq
  unfold jump cost
  ring

def reach (x) := (z.st x).span / √z.τ

lemma reach_ax (s r) :
    (z.reach (z.ax s r))^2 ≤ 32 * (z.DH s + z.DV r) := by
  rw [reach,div_pow,Real.sq_sqrt z.τpos.le,div_le_iff₀ z.τpos,Station.span,
    show (z.st (z.ax s r)).x = z.ax s r from rfl]
  linear_combination 8 * z.sq_p s r + 8 * z.sq_q s r +
    4 * (sq_nonneg (dist (z.ax s r) (z.st (z.ax s r)).p -
      dist (z.ax s r) (z.st (z.ax s r)).q))

lemma wobble_nn (x) : 0 ≤ z.wobble x := div_nonneg (halfDist_nonneg ..) z.τpos.le

lemma wobble_le (x) : z.wobble x ≤ (z.reach x)^2 := by
  rw [wobble,reach,div_pow,Real.sq_sqrt z.τpos.le]
  apply div_le_div_of_nonneg_right _ z.τpos.le
  exact (half_le_self (sq_nonneg _)).trans
    (pow_le_pow_left₀ dist_nonneg (z.st x).dist_z _)

end Shot

namespace Study
open Filter
open scoped Topology
variable [Nonempty ι] (S : Study R)
  {s r : ℝ} {x y : S.I → ℝ}

lemma reach (hs : s < 0) (hr : r < 0) (hx : Tendsto x S.l (𝓝 s))
    (hy : Tendsto y S.l (𝓝 r)) :
    Tendsto (fun n => (S.z n).reach ((S.z n).ax (x n) (y n))) S.l (𝓝 0) := by
  have lim := (((S.dh_slide hs hx).add (S.dv_slide hr hy)).const_mul 32).sqrt
  rw [add_zero,mul_zero,Real.sqrt_zero] at lim
  refine squeeze_zero_norm' (.of_forall fun n => ?_) lim
  rw [Real.norm_eq_abs]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact (S.z n).reach_ax ..)

lemma wobble (hs : s < 0) (hr : r < 0) (hx : Tendsto x S.l (𝓝 s))
    (hy : Tendsto y S.l (𝓝 r)) :
    Tendsto (fun n => (S.z n).wobble ((S.z n).ax (x n) (y n))) S.l (𝓝 0) :=
  squeeze_zero (fun n => (S.z n).wobble_nn _) (fun n => (S.z n).wobble_le _)
    (by simpa using (S.reach hs hr hx hy).pow 2)

end Study
end OAI.NumberTheory.Langlands.BlochKato.SR
