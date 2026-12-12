module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Disk
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Perturb
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Schwarz
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Detecting a push value by a probe

A tiny parameter move along an axis.
-/

public section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Disk

open Metric Real MvPolynomial

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {d : ℝ} {o : Disk ι κ} {S x}

private lemma Bound.norm' (b : o.Bound d) (hd : 4 ≤ d) {t}
    (ht : t ∈ o.patch) : ‖o.g t‖ ≤ exp (d^3) :=
  (b.norm ht).trans (by scl only [hd])

private lemma tiny (hd : 4 ≤ d) {z : ℂ} (hz : ‖z‖ ≤ exp (-(d^12))) :
    ‖z‖ < exp (-d) :=
  hz.trans_lt (exp_lt_exp.mpr (neg_lt_neg
    ((pow_one d).symm.trans_lt (pow_lt_pow_right₀ (by linarith) (by decide)))))

lemma Good.probe (h : o.Good S x) (b : o.Bound d) (hd : 4 ≤ d)
    {z : ℂ} (hz : ‖z‖ ≤ exp (-(d^12))) (j : κ) :
    z • unitAt j ∈ o.patch ∧ dist (o.g (z • unitAt j)) x ≤ exp (-d) := by
  have s := ball_subset_ball (x := (0 : κ → ℂ)) b.radius
  have m : z • unitAt j ∈ ball 0 (exp (-d)) := by
    simpa [norm_smul,unit_norm] using tiny hd hz
  rw [← h.center]
  refine ⟨s m,(ball_dist (h.analytic.differentiableOn.mono s)
    (fun _ ht => b.norm (s ht)) m).trans ?_⟩
  rw [dist_zero_right,norm_smul,unit_norm,mul_one]
  scl only [hd,hz]

lemma Good.detect (h : o.Good S x) (b : o.Bound d) (hd : 4 ≤ d)
    (hi : Nat.card ι ≤ d)
    {p : MvPolynomial ι ℂ} (hp : Mass d d p)
    (hf : Mass d d o.factor) (hx : Load x d d) (h0 : eval x p = 0)
    (j : κ) (hq : Mass d d (o.push j p))
    {z : ℂ} (ne : z ≠ 0) (hz : ‖z‖ ≤ exp (-(d^12)))
    (zero : eval (o.g (z • unitAt j)) p = 0) :
    eval x (o.push j p) = 0 := by
  by_contra hn
  have gap := hq.gap hd hi hx hn
  let a (t) := eval (o.g t) p
  have an (t) (ht : t ∈ o.patch) : AnalyticAt ℂ a t :=
    (analytic_eval ..).comp (h.analytic _ ht)
  let f (w : ℂ) := a (w • unitAt j)
  have mem w (hw : w ∈ ball (0:ℂ) (exp (-d))) :=
    o.probe_mem ((mem_ball_zero_iff.mp hw).trans_le b.radius) j
  have bound w (hw : w ∈ ball (0:ℂ) (exp (-d))) : ‖f w‖ ≤ exp (d^7) :=
    hp.eval_bound hd hi (b.norm' hd (mem w hw))
  have line (w : ℂ) : HasDerivAt (fun w : ℂ => w • unitAt j) (unitAt j) w := by
    simpa using (hasDerivAt_id' w).smul_const (unitAt j)
  have df w (hw : w ∈ ball (0:ℂ) (exp (-d))) :
      HasDerivAt f (fderiv ℂ a (w • unitAt j) (unitAt j)) w :=
    (an _ (mem w hw)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq w (line w) rfl
  have det := ball_detect (fun w hw =>
    (df w hw).differentiableAt.differentiableWithinAt)
    bound (mem_ball_zero_iff.mpr (tiny hd hz)) ne
    (by simpa [f,a,h.center] using h0) zero
  rw [(df 0 (mem_ball_self (exp_pos _))).deriv,zero_smul] at det
  rw [← h.center, h.push_eval p h.mem, norm_mul] at gap
  have too := gap.trans (mul_le_mul
    (hf.eval_bound hd hi (b.norm' hd h.mem)) det (norm_nonneg _) (exp_pos _).le)
  have le : exp (-(d^7)) ≤ exp (-(d^8)) :=
    too.trans (by scl only [hd,hz])
  have lt : d^7 < d^8 := pow_lt_pow_right₀ (by linarith) (by decide)
  exact lt.not_ge (neg_le_neg_iff.mp (exp_le_exp.mp le))

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Disk
