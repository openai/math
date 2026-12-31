module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.RealAux

/-! Canonical real scalar action and automatic real linearity. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X)

/-- The real module structure, not a global instance to spare
unrelated downstream typeclass inference and avoid diamonds if
another structure is given. Use `letI := A.real` to access
smul; without any instance, use `A.act`. -/
abbrev real : Module ℝ A.tame where
  smul := A.act
  one_smul := A.one_act
  mul_smul := A.mul_act
  add_smul := A.add_act
  zero_smul x := by
    have := A.add_act 0 0 x
    change A.act 0 x = 0
    simpa using this.symm
  smul_add := A.act_add
  smul_zero a := by
    have := A.act_add a 0 0
    change A.act a 0 = 0
    simpa using this.symm

attribute [local instance] real

def action (a : ℝ) : A.tame →ₗ[E.R] A.tame := by
  refine Point.Equivar.linear (f := AddMonoidHom.mk' (a • ·) (smul_add a)) ?_
  intro m x
  exact (A.smul_act m a x).symm

theorem act_mem {x : A.tame} {a : ℝ} {b r : ℝ≥0} (hab : |a| ≤ b)
    (hx : (x:X) ∈ A.ball r) : (A.act a x:X) ∈ A.ball (b*r) := by
  refine A.right fun s hs => ?_
  have ht : ∀ᶠ t in 𝓝[>] b, t*r < s :=
    (tendsto_nhdsWithin_of_tendsto_nhds
     (continuousAt_id.mul continuousAt_const)).eventually (gt_mem_nhds hs)
  obtain ⟨t,f,g⟩ := (ht.and self_mem_nhdsWithin).exists
  refine A.mono f.le (A.fee_zero_iff.mp (nonpos_iff_eq_zero.mp ?_))
  have : |a| < t := hab.trans_lt (NNReal.coe_lt_coe.mpr g)
  simpa using (A.act_spec a x 1 0 t (by simpa) r).trans (A.fee_free hx).le

theorem act_mem_iff {b : ℝ≥0} (hb : 0 < b) (x : A.tame) (r : ℝ≥0) :
    (A.act b x:X) ∈ A.ball (b*r) ↔ (x:X) ∈ A.ball r := by
  have q (c : ℝ≥0) : |(c:ℝ)| ≤ c := (abs_of_nonneg c.coe_nonneg).le
  refine ⟨fun h => ?_, A.act_mem (q b)⟩
  have := A.act_mem (x := A.act b x) (q b⁻¹) h
  rwa [← A.mul_act, ← NNReal.coe_mul, inv_mul_cancel₀ hb.ne',
    NNReal.coe_one, A.one_act, inv_mul_cancel_left₀ hb.ne'] at this

variable {Y : Type} [AddCommGroup Y] [Module E.R Y] (B : ACloud E Y)

def realMap (f : A.tame →ₗ[E.R] B.tame) : A.tame →ₗ[ℝ] B.tame where
  toFun := f
  map_add' := f.map_add
  map_smul' := A.map_act B f

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
