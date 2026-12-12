module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Growth
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.ExponentialGauge
import OAI.NumberTheory.Transcendence.IteratedPeriods.CanonicalExtension.GaugeDescent
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix

/-!
# Growth of the exponential gauge from its phase formula
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Matrix OAI.NumberTheory.Transcendence

open Filter _root_.Topology Coefficients PurePeriod Function.Periodic
open scoped Matrix.Norms.Operator

open OAI.NumberTheory.Transcendence.IteratedPeriods Canonical Monodromy

namespace ExponentialGauge

variable {n : Type} [Fintype n] [DecidableEq n] (B : ExponentialGauge n)

lemma soft_unip {l : Filter ℂ} {f : ℂ → ℂ} (small : Soft l Complex.im f) :
    Soft l Complex.im (fun z => unip B.T (f z)) := by
  obtain ⟨k,hk⟩ := logarithm_nil B.T
  have h (z : ℂ) : (f z • logarithm B.T)^k = 0 := by rw [smul_pow,hk,smul_zero]
  simp only [unip, Grid.exp_of_pow_zero ℂ (h _)]
  exact Soft.sum fun i _ =>
    (Soft.const _).smul ((small.smul (.const _)).pow i)

def u (z : ℂ) : ℂ := qCover B.d z

lemma soft_u : Soft high Complex.im B.u :=
  Soft.of_tendsto (q_tendsto B.pos)

lemma pow_u (z : ℂ) : B.u z ^ B.d = q z := by
  rw [q_eq_exp]
  unfold u qCover qParam
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  field_simp [B.cov.ne]

lemma soft_F {l : Filter ℂ} (le : l ≤ high) (small : Soft l Complex.im (fun z => z)) :
    Soft l Complex.im B.F := by
  unfold F frame twist
  simp only [phase_qCover,zpow_zero,one_mul]
  exact (B.soft_unip small).mul (Soft.sum fun i _ =>
    ((B.soft_u.mono le).pow _).smul (.const _))

def adj (z : ℂ) : Matrix n n ℂ := B.u z ^ (B.d - 1) • B.F (-z)

lemma adj_u (z : ℂ) : B.u z • B.adj z = q z • B.F (-z) := by
  rw [adj, smul_smul, ← pow_succ', Nat.sub_add_cancel B.pos, B.pow_u]

lemma phase_cancel (i : Fin B.d) (z : ℂ) :
    B.u z ^ i.val * phase B.d 0 i (-z) = 1 := by
  have : B.u z ^ i.val = phase B.d 0 i z := by rw [phase_qCover,zpow_zero,one_mul]; rfl
  rw [this,← phase_add]
  simp [phase]

lemma soft_adj {l : Filter ℂ} (le : l ≤ high) (small : Soft l Complex.im (fun z => z)) :
    Soft l Complex.im B.adj := by
  unfold adj F frame twist
  simp_rw [← Matrix.mul_smul, Finset.smul_sum, smul_smul]
  refine (B.soft_unip small.neg).mul (Soft.sum fun i _ =>
    (Soft.smul ?_ (.const _)))
  refine ((B.soft_u.mono le).pow (B.d - 1 - i.val)).congr (.of_forall fun z => ?_)
  dsimp only
  conv_rhs =>
    lhs
    rw [← Nat.sub_add_cancel (by omega : i.val ≤ B.d - 1),pow_add]
  rw [mul_assoc,B.phase_cancel,mul_one]

lemma u_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}
    (hf : Soft imray Complex.im f) :
    Tendsto (fun z => B.u z • f z) imray (𝓝 0) :=
  log_decay imray_le_high hf (by exact_mod_cast B.pos)

lemma simple_of_soft_inv (hf : Soft imray Complex.im (fun z => B.F (-z))) :
    B.res = B.ν := by
  refine B.res_simple fun i hi => ?_
  have : imray.NeBot := by unfold imray; infer_instance
  refine tendsto_nhds_unique (show Tendsto (fun _ => B.part i) imray _ from tendsto_const_nhds) ?_
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
  refine (B.u_decay (((B.soft_u.mono imray_le_high).pow k).smul (hf.mul
    ((B.soft_unip ray_axis).mul (.const (B.part i)))))).congr' (.of_forall fun z => ?_)
  have e : B.u z ^ i.val • (unip B.T z * B.part i) = B.F z * B.part i := by
    rw [F,frame,mul_assoc, part, twist_proj B.pos B.semi_order,phase_qCover,zpow_zero,
      one_mul,Matrix.mul_smul]; rfl
  dsimp only
  rw [smul_smul, ← pow_succ', ← Nat.succ_eq_add_one k, ← hk, ← Matrix.mul_smul,e,
    ← mul_assoc, ← B.F_add,neg_add_cancel,B.F_zero,one_mul]
