module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.QForm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# WKB transport coefficients

For an oscillatory phase and a wave system as in WaveJet / QForm.
`LC.phaseRate` is the matrix in the transport ODE for the amplitude with
*ordinary* normalization, along a bicharacteristic at unit time speed.
See e.g. V.H5 and K.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open scoped _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {I K : Type*}

/-- The vector coefficient in transport with phase covector `k`.
In the symmetric case this is minus twice `a k`. -/
def vec (l : LC I K) (k : V 4) : V 4 := -((l.a + l.aᵀ) *ᵥ k)

def tc (l : LC I K) (k : V 4) : ℝ := l.vec k 0

/-- Unit time velocity. -/
def vel (l : LC I K) (k : V 4) : V 4 := (l.tc k)⁻¹ • l.vec k

theorem vel_zero (l : LC I K) (k : V 4) (h : l.tc k ≠ 0) :
    l.vel k 0 = 1 := inv_mul_cancel₀ h

theorem vec_eq (l : LC I K) (h : l.a.IsSymm) (k : V 4) :
    l.vec k = (-2:ℝ) • (l.a *ᵥ k) := by
  rw [vec, h.eq, Matrix.add_mulVec, neg_smul, two_smul ℝ]

section
variable [SMul ℝ K]

theorem smul_vec (s : ℝ) (l : LC I K) (k : V 4) : (s • l).vec k = s • l.vec k := by
  simp only [vec, a, Prod.smul_fst, Matrix.transpose_smul, ← smul_add,
    Matrix.smul_mulVec, smul_neg]

theorem smul_tc (s : ℝ) (l : LC I K) (k : V 4) : (s • l).tc k = s * l.tc k :=
  congrFun (smul_vec s l k) 0

theorem smul_vel {s : ℝ} (hs : s ≠ 0) (l : LC I K) (k : V 4) :
    (s • l).vel k = l.vel k := by
  rw [vel, smul_tc, smul_vec, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hs, mul_one]
  rfl

end

section
variable [DecidableEq I] [NormedRing K] [NormedAlgebra ℝ K]

def phasePot (l : LC I K) (ξ : Cov) : Matrix I I K :=
  boxJet l.a ξ.2 • 1 + ∑ i, ξ.1 i • l.b i

def phaseRate (l : LC I K) (ξ : Cov) : Matrix I I K :=
  (l.tc ξ.1)⁻¹ • l.phasePot ξ

theorem smul_phasePot (s : ℝ) (l : LC I K) (ξ : Cov) :
    (s • l).phasePot ξ = s • l.phasePot ξ := by
  simp only [phasePot, a, b, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, ← boxJetL_apply,
    map_smul, smul_apply, smul_add, smul_eq_mul, mul_smul]
  rw [Finset.smul_sum]
  simp_rw [smul_comm _ s]

theorem smul_phaseRate {s : ℝ} (hs : s ≠ 0) (l : LC I K) (ξ : Cov) :
    (s • l).phaseRate ξ = l.phaseRate ξ := by
  rw [phaseRate, smul_tc, smul_phasePot, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ hs, mul_one]
  rfl

variable [Fintype I]

theorem transport_eq_vec (l : LC I K) (ξ : Cov) (w : Jet1 (I → K)) :
    l.transport ξ w = (∑ i, l.vec ξ.1 i • w.2 i) - l.phasePot ξ *ᵥ w.1 := by
  have hvec i : l.vec ξ.1 i = -(∑ j, (l.a i j + l.a j i) * ξ.1 j) := rfl
  simp only [transport, resid, lower, crossJet, boxJet, phasePot, modGrad,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero, add_zero,
    Matrix.sum_mulVec, Matrix.mulVec_smul, smul_add, smul_eq_mul, hvec, add_mul, neg_smul,
    Finset.sum_neg_distrib, Finset.sum_smul, add_smul, Finset.sum_add_distrib, mul_smul]
  rw [Finset.sum_comm]
  exact alg ..
where
  alg (A B C D : I → K) : -(A+B+C+D) = -(B+A) - (C+D) := by abel

theorem transport_eq_rate (l : LC I K) (ξ : Cov) (w : Jet1 (I → K)) (h : l.tc ξ.1 ≠ 0) :
    l.transport ξ w =
      l.tc ξ.1 • ((∑ i, l.vel ξ.1 i • w.2 i) - l.phaseRate ξ *ᵥ w.1) := by
  rw [transport_eq_vec]
  simp only [phaseRate, vel, Pi.smul_apply, smul_eq_mul, mul_smul, Matrix.smul_mulVec]
  rw [← Finset.smul_sum, ← smul_sub, smul_smul, mul_inv_cancel₀ h, one_smul]

end

/-! ## Smoothness -/

variable [NormedRing K] [NormedAlgebra ℝ K] [Fintype I] {n : ℕ∞ω}

theorem vec_cd : ContDiff ℝ n (fun z : LC I K × V 4 => z.1.vec z.2) := by
  have A : ContDiff ℝ n (fun z : LC I K × V 4 => z.1.a) := contDiff_fst.fst
  exact ((A.add A.matrix_transpose).matrix_mulVec contDiff_snd).neg

theorem tc_cd : ContDiff ℝ n (fun z : LC I K × V 4 => z.1.tc z.2) :=
  contDiff_pi.mp vec_cd 0

theorem vel_cd {z : LC I K × V 4} (h : z.1.tc z.2 ≠ 0) :
    ContDiffAt ℝ n (fun z : LC I K × V 4 => z.1.vel z.2) z :=
  (tc_cd.contDiffAt.inv h).smul vec_cd.contDiffAt

variable [DecidableEq I]

theorem phasePot_cd : ContDiff ℝ n (fun z : LC I K × Cov => z.1.phasePot z.2) := by
  have q : ContDiff ℝ n (fun z : LC I K × Cov => boxJet z.1.a z.2.2) :=
    ((boxJetL ℝ).contDiff.comp contDiff_fst.fst).clm_apply contDiff_snd.snd
  have d : ContDiff ℝ n (fun z : LC I K × Cov => z.1.b) := contDiff_fst.snd.fst
  have e : ContDiff ℝ n (fun z : LC I K × Cov => z.2.1) := contDiff_snd.fst
  exact (q.smul contDiff_const).add (ContDiff.sum fun i _ =>
    (contDiff_pi.mp e i).smul (contDiff_pi.mp d i))

attribute [local irreducible] tc phasePot

theorem phaseRate_cd {z : LC I K × Cov} (h : z.1.tc z.2.1 ≠ 0) :
    ContDiffAt ℝ n (fun z : LC I K × Cov => z.1.phaseRate z.2) z := by
  have a : ContDiff ℝ n (fun z : LC I K × Cov => z.1.tc z.2.1) :=
    tc_cd.comp (contDiff_fst.prodMk contDiff_snd.fst)
  exact (a.contDiffAt.inv h).smul phasePot_cd.contDiffAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC
