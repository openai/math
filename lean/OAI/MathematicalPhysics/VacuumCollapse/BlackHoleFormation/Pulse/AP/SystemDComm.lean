module

public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemCalc
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinBasic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Horizontal derivative commutator -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section
open FullAt.Extensions
open scoped Reg

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open Complex (I)
open Filter Topology

def DrowL (e : ℝ) (u : Q) : (Pt →L[ℝ] ℂ) →L[ℝ] Row :=
  fdCLM (Drow e u) (Drow_add e u)
    (fun c d => by simpa only [Complex.coe_smul] using Drow_smul e u d c)

variable {e : ℝ} {f : Pt → ℂ} {p : Pt}

theorem fderiv_D_time (hf : ContDiffAt ℝ 2 f p) (v : ℝ × ℝ) :
    fderiv ℝ (D e f) p (v, 0) =
      D e (fun q => fderiv ℝ f q (v, 0)) p := by
  have hd : DifferentiableAt ℝ (D e f) p := (hf.ap_D (m := 1)).differentiableAt (by decide)
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  have h₂ : fderiv ℝ (fun q => fderiv ℝ f q (v, 0)) p =
      fderiv ℝ (fderiv ℝ f) p (v, 0) := by
    refine ContinuousLinearMap.ext fun z => ?_
    refine (fderiv_afterL hf' (ContinuousLinearMap.apply ℝ ℂ (v, 0)) z).trans ?_
    exact hf.isSymmSndFDerivAt (by simp) z _
  rw [D_Drow _ (fun q => _), h₂]
  have h := hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.u
  exact DFunLike.congr_fun
    ((hd.hasFDerivAt.comp p.1 h).unique
      ((DrowL e p.u).hasFDerivAt.comp p.1 (hf'.hasFDerivAt.comp p.1 h))) v

private theorem dD (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (D e f) p :=
  (hf.ap_D (m := 1)).differentiableAt (by decide)

theorem curl_D_0 (hf : ContDiffAt ℝ 2 f p) (i) : curl e (D e f) p 0 i = 0 := by
  rw [curl, D_0, fderiv_slot (dD hf), dv, fderiv_D_time hf]
  exact sub_self _

theorem curl_D_3 (hf : ContDiffAt ℝ 2 f p) (i) : curl e (D e f) p 3 i = 0 := by
  rw [curl, D_3, fderiv_slot (dD hf), dw, fderiv_D_time hf]
  exact sub_self _

private theorem curl_ang (hf : ContDiffAt ℝ 2 f p) :
    curl e (D e f) p 1 2 =
      (e : ℂ) ^ 2 * (-I / 2 * fderiv ℝ (fun u => f (p.1, u)) p.u (I • p.u)) := by
  let g u := f (p.1, u)
  have hg : ContDiffAt ℝ 2 g p.u := by
    unfold g
    ap_reg
  have hd i : DifferentiableAt ℝ (fun q => D e f q i) p :=
    differentiableAt_pi.mp (dD hf) i
  have hc : ∀ᶠ u in 𝓝 p.u, DifferentiableAt ℝ f (p.1, u) := by
    have ht : Tendsto (Prod.mk p.1) (𝓝 p.u) (𝓝 p) := tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (ht.eventually (hf.eventually (by decide))).mono
      fun _ h => h.differentiableAt (by decide)
  have h1 : (fun u => D e f (p.1, u) 1) =ᶠ[𝓝 p.u] (fun u => e * eth g u) :=
    hc.mono fun _ h => D_1 h
  have h2 : (fun u => D e f (p.1, u) 2) =ᶠ[𝓝 p.u] (fun u => e * ethBar g u) :=
    hc.mono fun _ h => D_2 h
  rw [curl, D_1 (hd _), D_2 (hd _), eth_congr h2, ethBar_congr h1,
    eth_const_mul, ethBar_const_mul, ← mul_sub, ← mul_sub,
    eth_bracket hg, pow_two, mul_assoc]

theorem curl_D_12 (hf : ContDiffAt ℝ 2 f p) :
    curl e (D e f) p 1 2 = (e : ℂ) ^ 2 * (-I / 2 * fderiv ℝ f p (0, I • p.u)) := by
  rw [curl_ang hf]
  congr 2
  exact DFunLike.congr_fun
    (((hf.differentiableAt (by decide)).hasFDerivAt.comp p.u (f := Prod.mk p.1)
      (hasFDerivAt_prodMk_right p.1 p.u)).fderiv) _

/-- Commutator on spin `k` fields: curvature of the unit sphere dyad. -/
theorem D_comm (k : ℤ) (hf : ContDiffAt ℝ 2 f p)
    (he : ∀ d, d ≠ 0 → f (p.turn d) = rot d ^ k * f p) (i j) :
    curl e (D e f) p i j = (e : ℂ) ^ 2 * k * f p * wed (basis 1) (basis 2) i j := by
  have h12 : curl e (D e f) p 1 2 = (e : ℂ) ^ 2 * k * f p := by
    have h : DifferentiableAt ℝ (fun u => f (p.1, u)) p.u :=
      (hf.differentiableAt (by decide)).comp p.u ((differentiableAt_const _).prodMk differentiableAt_id)
    rw [curl_ang hf, fderiv_vertical (k := k) _ h, Complex.conj_I]
    · change _ = (e : ℂ) ^ 2 * k * f (p.1, p.u)
      linear_combination -(e : ℂ) ^ 2 * k * f (p.1, p.u) * Complex.I_sq
    · exact he
  cases i using quadCases
  · rw [curl_D_0 hf]
    simp [wed, basis_apply]
  · cases j using quadCases
    · rw [curl_comm, curl_D_0 hf]; simp [wed, basis_apply]
    · simp
    · rw [h12]; simp [wed, basis_apply]
    · rw [curl_comm, curl_D_3 hf]; simp [wed, basis_apply]
  · cases j using quadCases
    · rw [curl_comm, curl_D_0 hf]; simp [wed, basis_apply]
    · rw [curl_comm, h12]; simp [wed, basis_apply]
    · simp
    · rw [curl_comm, curl_D_3 hf]; simp [wed, basis_apply]
  · rw [curl_D_3 hf]
    simp [wed, basis_apply]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
