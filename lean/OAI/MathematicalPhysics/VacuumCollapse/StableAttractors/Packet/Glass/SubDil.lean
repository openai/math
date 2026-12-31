module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEquivariance

/-!
# Exact homogeneity of the two leading terms of the backward action

See `Glass.Reg.sub_dil`; no regularity on the change field is needed,
using automatic covariance of totalized derivatives under dilation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass

set_option autoImplicit false

open ER PS
open scoped Matrix.Norms.Elementwise

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Z4 → F} {t u : ℝ}

private lemma pd_x_dil (hf : ∀ y, f (y.1, t • y.2) = u • f y)
    (ht : 0 < t) (z : Z4) (i : Fin 4) :
    pd (.inl i) f (z.1, t • z.2) = u • pd (.inl i) f z := by
  simpa only [smul_zero] using!
    fderiv_rescale_snd (z := z) ht.ne' (.of_forall hf) (axis (X 4) i, 0)

private lemma pd_freq_dil (hf : ∀ y, f (y.1, t • y.2) = u • f y)
    (ht : 0 < t) (z : Z4) (i : Fin 3) :
    t • pd (.inr i) f (z.1, t • z.2) = u • pd (.inr i) f z := by
  unfold pd
  rw [← map_smul, ← fderiv_rescale_snd ht.ne' (.of_forall hf)]
  congr 1
  change t • ((0, axis (X 3) i) : Z4) = (0, t • axis (X 3) i)
  rw [Prod.smul_mk, smul_zero]

end

variable (G : Glass) (W : Change) (z : Z4) {t : ℝ}

public lemma phase_dil (ht : 0 < t) :
    G.phase W (z.1, t • z.2) = t * G.phase W z := by
  rw [phase, cov_dil _ _ ht, dotProduct_smul]
  rfl

public lemma cross_dil {f : Z4 → ℝ} (hf : ∀ y, f (y.1, t • y.2) = t * f y)
    (ht : 0 < t) :
    cross f (z.1, t • z.2) = cross f z := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (y : Z4) : pd (.inr i) f (y.1, t • y.2) = (1 : ℝ) • pd (.inr i) f y := by
    rw [one_smul]
    exact smul_right_injective ℝ ht.ne' (pd_freq_dil (u := t) hf ht y i)
  rw [pd_x_dil he ht, one_smul]

private lemma tt_dil (ht : 0 < t) :
    G.tt (z.1, t • z.2) = Real.sqrt t • G.tt z := by
  rw [tt, topB, flux_dil _ _ ht, split_dil _ _ ht, mul_smul]
  rfl

private lemma varTT_dil (ht : 0 < t) :
    G.varTT W (z.1, t • z.2) = Real.sqrt t • G.varTT W z := by
  have hd (s : View) : pointFn tt (s.1, t • s.2) = Real.sqrt t • pointFn tt s :=
    tt_dil _ (0, s.2) ht
  simpa only [smul_zero] using!
    fderiv_rescale_snd (z := G.view z) ht.ne' (.of_forall hd) ((G.act W G.g z.1, 0), 0)

private lemma commTT_dil (ht : 0 < t) :
    G.commTT W (z.1, t • z.2) = Real.sqrt t • G.commTT W z := by
  rw [commTT, commTT, cov_dil _ _ ht, smul_sub, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul, mul_comm, mul_smul,
      pd_freq_dil (fun y => tt_dil G y ht) ht, smul_comm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_x_dil (fun y => tt_dil G y ht) ht, smul_comm]

variable {G z}

public lemma Reg.subLeft_dil (hg : G.Reg z) (W : Change) (ht : 0 < t) :
    G.subLeft W (z.1, t • z.2) = G.subLeft W z := by
  rw [subLeft, subLeft, turnLeft_ofJet.dil₀ hg ht, varTT_dil _ _ _ ht,
    tt_dil _ _ ht, commTT_dil _ _ _ ht, topLift_ofPoint.dil hg.toGood ht,
    Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  rw [Matrix.smul_mul, ← smul_add, ← smul_add, Matrix.smul_mul,
    Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.mul_smul,
    smul_inv_smul₀ (Real.sqrt_pos_of_pos ht).ne']

public lemma Reg.sub_dil (hg : G.Reg z) (W : Change) (ht : 0 < t) :
    G.sub W (z.1, t • z.2) = G.sub W z := by
  rw [sub, sub, hg.subLeft_dil W ht, cross_dil _ (fun y => G.phase_dil W y ht) ht]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass
