module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs

/-! Graphs on the cylinder. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open scoped ContDiff

/-- Horizontally parametrized by time and unit direction; values of the
compact radial coordinate `x` (thus higher = further inside). -/
abbrev Height := ℝ × V 3 → ℝ

namespace Height
open SmoothBranching.Extensions

/-- Signed radial gap from the surface (positive outside). -/
def gap (h : Height) (z : V 4) : ℝ :=
  h (z 0, ang z) - x z

/-- Point on the surface. -/
def pt (h : Height) (t : ℝ) (n : V 3) : V 4 :=
  polar t (h (t,n)) n

/-- Negative gap differential; on the null graph this is the conormal
chosen nonnegative on future vectors. -/
def cov (h : Height) (z : V 4) : V 4 :=
  fun i => -pd i h.gap z

/-- Null velocity maximizing gap widening (given time rate 1).
On the graph this is the generator field. -/
def light (h : Height) (g : V 4 → Mat 4 4) (z : V 4) : V 4 :=
  minVel (g z) (Pi.single 0 1) (h.cov z)

/-- Angular velocity of `light` off and on the graph. -/
def turn (h : Height) (g : V 4 → Mat 4 4) (z : V 4) : V 3 :=
  fderiv ℝ ang z (h.light g z)

variable {h : Height} {t ρ : ℝ} {n : V 3} {z : V 4} {k : ℕ∞ω}

lemma gap_polar (h : Height) (t : ℝ) (hρ : ρ < 2) (hn : rad n = 1) :
    h.gap (polar t ρ n) = h (t,n) - ρ := by
  rw [gap, x_polar t hρ hn, ang_polar t hρ hn, polar_zero]

lemma gap_cd (hz : x z < 2) (hd : ContDiffAt ℝ k h (z 0, ang z)) : ContDiffAt ℝ k h.gap z :=
  (hd.comp z ((contDiffAt_apply ..).prodMk (contDiffAt_ang hz))).sub (contDiffAt_x hz)

@[simp] lemma pt_zero (h : Height) (t : ℝ) (n : V 3) : h.pt t n 0 = t := rfl

lemma x_pt (ht : h (t,n) < 2) (hn : rad n = 1) : x (h.pt t n) = h (t,n) :=
  x_polar t ht hn

lemma ang_pt (ht : h (t,n) < 2) (hn : rad n = 1) : ang (h.pt t n) = n :=
  ang_polar t ht hn

lemma gap_pt (ht : h (t,n) < 2) (hn : rad n = 1) : h.gap (h.pt t n) = 0 :=
  (h.gap_polar t ht hn).trans (sub_self _)

lemma pt_repr (he : h.gap z = 0) : h.pt (z 0) (ang z) = z := by
  rw [pt, sub_eq_zero.mp he, polar_repr]

lemma pt_cd {u} (hd : ContDiffAt ℝ k h u) : ContDiffAt ℝ k (fun p => h.pt p.1 p.2) u :=
  contDiffAt_fst.tx ((contDiffAt_const.sub hd).smul contDiffAt_snd)

lemma cov_dot (h : Height) (z v : V 4) : h.cov z ⬝ᵥ v = -fderiv ℝ h.gap z v := by
  rw [dotProduct_comm, dotProduct, fderiv_apply_eq_sum_pd]
  simp only [cov, mul_neg, Finset.sum_neg_distrib, smul_eq_mul]

lemma gap_d (hz : x z < 2) (hd : DifferentiableAt ℝ h (z 0, ang z)) (v : V 4) :
    fderiv ℝ h.gap z v =
      fderiv ℝ h (z 0, ang z) (v 0, fderiv ℝ ang z v) - fderiv ℝ x z v := by
  have hs := (hd.hasFDerivAt.comp z
    (((ContinuousLinearMap.proj 0).hasFDerivAt).prodMk (differentiableAt_ang hz).hasFDerivAt)).sub
      (differentiableAt_x hz).hasFDerivAt
  exact DFunLike.congr_fun hs.fderiv v

lemma cov_outward (hz : x z < 2) (hd : DifferentiableAt ℝ h (z 0, ang z)) :
    h.cov z ⬝ᵥ tx 0 (ang z) = -1 := by
  rw [cov_dot, gap_d hz hd, fderiv_ang hz, fderiv_x hz, sp_tx, ang_dot hz,
    one_smul, sub_self, smul_zero]
  change -(fderiv ℝ h _ 0 - -1) = -1
  rw [map_zero, zero_sub, neg_neg]

end Height

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
