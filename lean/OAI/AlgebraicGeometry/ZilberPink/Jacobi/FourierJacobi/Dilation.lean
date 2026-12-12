module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Automorphy
import OAI.NumberTheory.Transcendence.Groups.Representation.Weight

/-!
# Dyadic dilation on the Jacobi zero section
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
open OAI.NumberTheory.Transcendence Analytic Groups
open Jacobi Pink PurePeriod AG
open Set Filter _root_.Topology Matrix
open scoped Matrix.Norms.Operator Plot PointedDomain

variable {s : System} {J S B : PointedDomain} {KJ : J.Level} {KS : S.Level} {KB : B.Level}
  (c : Table s J S B KJ KS KB)

def dt (n : ℕ) : ℂˣ := Units.mk0 (2^n) (by simp)
def dil (n) := c.w (dt n)

open scoped ComplexOrder in
lemma dt_pos (n) : 0 < (dt n:ℂ) := pow_pos (by norm_num) n

lemma dil_moves (n) : c.dil n ∈ J.moves := c.dom.w_moves (dt_pos n)
lemma Idil_moves (n) : c.I (c.dil n) ∈ B.moves := c.dom.Iw_moves (dt_pos n)
lemma dil_fix (n y) : J.act (c.dil n) (c.zero y) = c.zero y := by
  simpa only [dil,c.grp.lev_w,c.grp.p_w,PointedDomain.act_one] using
    (c.dom.zero_act (c.dil_moves n) y).symm

lemma m_dil (n) : (c.m (c.dil n):ℂ) = 4^n := by
  rw [dil,c.grp.m_w,Units.val_pow_eq_pow_val,(show (dt n:ℂ) = 2^n from rfl),pow_right_comm]
  norm_num [dt]

lemma dil_rat (n) : c.dil n ∈ J.P.pts ℚ := by
  refine QGrp.mem_pts_iff.mpr fun σ _ => ?_
  rw [dil,← c.grp.w_gal]
  congr 1; ext
  change σ (2^n) = _
  simp [dt,map_ofNat]

variable [DomainLaws] [PureDomainLaws] [QForm (B.Base s KB)] (F : Forms c.venue)

lemma weight {y v} (b : c.basisVec F (c.zero y) v) :
    ∃ k : ℤ, ∀ t, c.A F (c.w t) *ᵥ v = (t:ℂ)^k • v := by
  let a t := needle v (c.A F (c.w t) *ᵥ v)
  have e (t) : c.A F (c.w t) *ᵥ v = a t • v := by
    apply b.expand (c.mem_align F (Hodge.align_of_conj (fun s => ?_)) b.1)
    rw [← c.dom.h_zero y, ← map_mul, mul_comm (t,t), map_mul, mul_inv_cancel_right]
  let p : ℂˣ →* ℂ := {
    toFun := a
    map_one' := by unfold a; rw [map_one,map_one,one_mulVec,needle_self b.2]
    map_mul' t u := by
      unfold a
      rw [map_mul,map_mul,← mulVec_mulVec,e u,mulVec_smul,map_smul,smul_eq_mul,mul_comm]
      rw [map_smul,needle_self b.2,smul_eq_mul,mul_one] }
  suffices Regular a from by
    obtain ⟨k,hk⟩ := (regular_iff_zpowGroupHom p.toHomUnits).mp ((regular_charFn _).mp this)
    refine ⟨k,fun t => ?_⟩
    rw [e, ← Units.val_zpow_eq_zpow_val]
    rw [show t ^ k = p.toHomUnits t from DFunLike.congr_fun hk t]
    rfl

  obtain ⟨i,hi⟩ := Function.ne_iff.mp b.2
  have g : Regular (fun t => c.A F (c.w t) *ᵥ v) :=
    ((c.A_reg F).comp c.grp.w_reg).matrix_mulVec regular_const
  have eq : a = fun t => (c.A F (c.w t) *ᵥ v) i * (v i)⁻¹ := by
    funext t
    rw [e,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_right₀ hi]
  rw [eq]
  exact ((regular_apply i).comp g).mul regular_const

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
