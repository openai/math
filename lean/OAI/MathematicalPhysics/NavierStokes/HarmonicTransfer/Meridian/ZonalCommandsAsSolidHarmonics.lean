module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ZonalPotentialAndStream
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
import OAI.Analysis.VectorCalculus.Identities

/-!
# Zonal commands as solid harmonics

`zsolid` is the homogeneous solid harmonic for the zonal potential.
Its velocity field is the curl of a swirl with stream factor `zon`,
so `zscalar` really is harmonic (`harmAt_zscalar`).
The associated command jet `zjet` is defined here; for its
evaluation in Col, see `ZJet`.
-/

open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.Meridian

open scoped ContDiff FastVector
open Analysis.AsymptoticField

def cylReal (x : R3) : ℝ × ℝ := (((x 0) ^ 2 + (x 1) ^ 2) / 2, x 2)

/-- Potential of unit zonal command of velocity degree `k`. -/
def zscalar (k : ℕ) (x : R3) : ℝ :=
  (zpot ℝ k).eval (cylReal x)

def zsolid (k : ℕ) : Solid (k + 1) :=
  Solid.fromScalar (k + 1) (iteratedFDeriv ℝ (k + 1) (zscalar k) 0)

variable {b : ℕ}

def zunit (i : Fin (b + 1)) : VJet b :=
  Pi.single i (zsolid i.val)

/-- Embed the list of zonal amplitudes into a harmonic velocity jet. -/
def zjet [Scale] (c : Fin (b + 1) → 𝓡) : Col (VJet b) :=
  ∑ i, c i • fixed (zunit i)

variable (k : ℕ)

private theorem cd_cylReal {n : ℕ∞ω} : ContDiff ℝ n cylReal := by unfold cylReal; fun_prop

theorem contDiff_zscalar {n : ℕ∞ω} : ContDiff ℝ n (zscalar k) :=
  (zpot ℝ k).contDiff.comp cd_cylReal

private theorem grad_cyl {p : ℝ × ℝ → ℝ} (h : Differentiable ℝ p) (x : R3) (i : Fin 3) :
    grad (fun y => p (cylReal y)) x i =
      if i = 2 then fderiv ℝ p (cylReal x) (0, 1)
      else x i * fderiv ℝ p (cylReal x) (1, 0) := by
  have hv (i : Fin 3) : HasFDerivAt (fun x : R3 => x i) (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt
  have hq := ((((hv 0).pow 2).add ((hv 1).pow 2)).mul_const (2 : ℝ)⁻¹).prodMk (hv 2)
  rw [grad_apply, partialDeriv, show (fun y => p (cylReal y)) = p ∘ cylReal from rfl,
    ((h (cylReal x)).hasFDerivAt.comp x (f := cylReal) hq).fderiv,
    ContinuousLinearMap.comp_apply, plane_apply]
  simp
  fin_cases i <;> simp

theorem harmAt_zscalar (x) : IsHarmonicAt (zscalar k) x := by
  let e : R3 := (2⁻¹ : ℝ) • unitVec 2
  have he : ContDiff ℝ 2 (fun y => cross e y) := (crossCLM ℝ e).contDiff
  have hz : ContDiff ℝ 2 (fun y => (zon ℝ k).eval (cylReal y)) :=
    (zon ℝ k).contDiff.comp cd_cylReal
  have eq : grad (zscalar k) = curl (fun y => (zon ℝ k).eval (cylReal y) • cross e y) := by
    funext y
    have c : curl (fun y => cross e y) y = unitVec 2 := by
      simpa [e] using curl_position e y
    rw [curl_smul (hz.differentiable (by decide) y) (he.differentiable (by decide) y), c]
    ext i
    unfold zscalar
    rw [grad_cyl (zpot ℝ k).diff]
    fin_cases i <;> simp [-grad_apply, cross, e, grad_cyl (zon ℝ k).diff, zpot_radial, zpot_axial]
    · ring
    · ring
    rw [fderiv_fun_mul differentiableAt_fst ((zon ℝ k).diff _)]
    simp [cylReal, fderiv_fst]
    ring
  refine ⟨(contDiff_zscalar k).contDiffAt, Eventually.of_forall fun y => ?_⟩
  rw [← coordDivergence_grad (contDiff_zscalar k).contDiffAt, eq]
  exact coordDivergence_curl (hz.smul he).contDiffAt

theorem zscalar_scale (t : ℝ) (x : R3) :
    zscalar k (t • x) = t ^ (k + 1) * zscalar k x := by
  unfold zscalar
  rw [← Bin.eval_scale]
  simp [cylReal]
  congr 2
  ring

variable [HarmTheory]

theorem zsolid_eval : (zsolid k).eval = zscalar k := by
  have ht : (zsolid k).tensor =
      ((k + 1).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ (k + 1) (zscalar k) 0 :=
    VJet.ofScalar_tensor k (harmAt_zscalar k 0) (Fin.last _)
  ext x
  rw [Solid.eval_eq, ht, smul_apply, smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast (k + 1).factorial_ne_zero)]
  let L := ContinuousLinearMap.toSpanSingleton ℝ x
  calc
    _ = iteratedDeriv (k + 1) (zscalar k ∘ L) 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right (contDiff_zscalar k) 0 le_rfl]
      simp [L]
    _ = _ := by
      have e : zscalar k ∘ L = fun t => t ^ (k + 1) *
        zscalar k x := funext fun t => zscalar_scale k t x
      rw [e, iteratedDeriv_mul_const_field, iteratedDeriv_pow, Nat.descFactorial_self]
      simp

theorem zsolid_grad (x : R3) (i : Fin 3) :
    (zsolid k).grad x i =
      if i = 2 then fderiv ℝ (zpot ℝ k).eval (cylReal x) (0, 1)
      else x i * fderiv ℝ (zpot ℝ k).eval (cylReal x) (1, 0) := by
  rw [← Solid.grad_eval, zsolid_eval]
  exact grad_cyl (zpot ℝ k).diff _ _

end HarmonicTransfer.Meridian

end

end OAI.MathematicalPhysics.NavierStokes
