module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveNormal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveCoLeg
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveTimely
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveDifference

/-! # Uniqueness via AP principal symbol -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {e σ : ℝ} {l : Pt → ℝ} {s : Pt → State} {p : Pt} {φ : Pt → ℝ}

public section

lemma apMat_symbol (e l s) (hd : DifferentiableAt ℝ φ p) :
    Operator.symbol (apMat e l s) p φ =
      (s p).symbol p.w (l p) (D e (fun q => (φ q : ℂ)) p) := by
  rw [D_real_covector e hd, State.symbol_covector]
  rfl

lemma State.Causal.nonneg {t : State} {w l : ℝ} {ξ : Row} (h : t.Causal w l σ ξ) (v) :
    0 ≤ σ * State.energy (t.symbol w l ξ v) v := by
  rw [State.symbol, ← smul_eq_mul, ← smul_apply, ← map_smul, ← smul_apply,
    ← State.symBlock_smul]
  refine State.symBlock_nonneg v h.1 h.2.1 ?_
  rw [Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq]
  exact (mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg σ)).trans (by apply le_of_eq; ring)

lemma OutNormal.nonneg (h : OutNormal e l s σ p φ) (hd : DifferentiableAt ℝ φ p) (v) :
    0 ≤ σ * State.energy (Operator.symbol (apMat e l s) p φ v) v := by
  rw [apMat_symbol _ _ _ hd]
  exact State.Causal.nonneg h v

lemma OutNormal.depth (h : OutNormal e l s σ p φ) (hd : DifferentiableAt ℝ φ p) :
    0 ≤ σ * fderiv ℝ φ p dw := by
  have := h.1
  rw [D_real_covector e hd] at this
  exact this

variable {D : Set Pt}

lemma ap_scene (e) (hD : RingCompact D)
    (cl : ∀ p ∈ D, ContDiffAt ℝ 1 l p)
    (cs : ∀ p ∈ D, ContDiffAt ℝ 1 s p)
    (hg : ∀ p ∈ D, (s p).Good p.w (l p)) :
    apLaw.Scene D (apParam e l) s where
  ca p hp := contDiffAt_const.prodMk (contDiffAt_fst.snd.prodMk (cl p hp))
  cu := cs
  dom := hg
  timely a b ha := (exists_lt_speed (w := Pt.w) (hD.compact a b ha)
    (fun _ _ => continuousAt_fst.snd)
    (fun p hp => (cl p hp.1).continuousAt)
    (fun p hp => (cs p hp.1).continuousAt)
    (fun p hp => hg p hp.1)).imp fun _ hd p hp => apLaw_timely _ (hg p hp.1) (hd p hp)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
