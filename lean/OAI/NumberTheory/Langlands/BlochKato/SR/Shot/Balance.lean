module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Shot.LegLength
public import OAI.NumberTheory.Langlands.BlochKato.SR.Dive

/-!
# Normalized transfer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Shot

open Analysis.Langlands
open Real
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι} {K : ℝ}
  (z : Shot R K)

def balance (f : Age R.G) (x : z.p.D.X) :=
  Age.V f * z.loss x + Age.H f * z.vis x + ⟪R.M.vec f, z.W x⟫

lemma rate_diff (f) (x y) :
    R.rate z.w f (z.st x) - R.rate z.w f (z.st y) =
      z.Λ * (z.balance f y - z.balance f x) := by
  have e := congrArg (fun w => ⟪R.M.vec f, w⟫) (z.w_eq x y)
  simp only [inner_sub_right,real_inner_smul_right] at e
  simp only [Spectrum.rate,z.h_eq,z.v_eq,balance]
  linear_combination -e

lemma balance_diff {f x y} {C n E d ℓ m : ℝ}
    (h : R.rate z.w f (z.st x) - R.rate z.w f (z.st y) ≤
      C * (n * √(2*(z.st y).S) + E/(z.st y).a * (d*(ℓ+m)))) :
    z.balance f y - z.balance f x ≤
      C * (n * √(2*z.surplus y) + E * (d*(ℓ+m)/z.τ)) := by
  rw [z.rate_diff,z.sqrt_eq,show (z.st y).a = z.t from rfl] at h
  apply le_of_mul_le_mul_left _ z.Λpos
  refine h.trans_eq ?_
  have hΛ := z.Λpos
  have ht := z.ht
  unfold τ
  field_simp

theorem dive_step {k} (dive : Dive R K k) {s r a x : ℝ} (ha : 0 ≤ a)
    (near : |Real.exp (-a) - k| < dive.δ) (room : s-r+x ≤ 10)
    {d ℓ m N : ℝ}
    (T : Terms (z.st (z.ax (s-a) (r+1))) (z.st (z.ax s r))
      (vol x) ℓ d m (vol x * N))
    (size : a ≤ vol x * N) :
    Age.V dive.f * (z.H s - z.H (s-a)) ≤
      ( ( (vol x)⁻¹ * Age.H dive.f) * (z.V (r+1) - z.V r) +
        ‖R.M.vec dive.f‖ * dist (z.W (z.ax s r)) (z.W (z.ax (s-a) (r+1))) ) / vol x
      + dive.C * (N * √(2*z.S s r) + d*(ℓ+m)/z.τ) := by
  have hi : (z.st (z.ax (s-a) (r+1))).x = z.p.ax z.x (z.sft s - a) (z.sft r + 1) := by
    simp only [st,ax,sft]
    congr 1 <;> ring
  have step := z.balance_diff (dive.transfer ha near
    (by unfold sft; linarith) z.bright hi rfl T size)
  simp only [balance,z.loss_ax,z.vis_ax,slide_H,slide_V] at step
  have cs := (abs_le.mp (abs_real_inner_le_norm (R.M.vec (dive.f.slide x))
    (z.W (z.ax s r) - z.W (z.ax (s-a) (r+1))))).1
  rw [inner_sub_right,slide_norm,← dist_eq_norm_sub] at cs
  have hp : 0 < vol x := exp_pos _
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_div_cancel₀ _ hp.ne']
  unfold S
  linear_combination step + cs

end OAI.NumberTheory.Langlands.BlochKato.SR.Shot
