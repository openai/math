module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Components

/-!
# Opposite unipotent
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Tri

def op (z : ℂ) : S.big.G := S.big.incl (S.big.td (tri 1 0 0) (-z))

lemma run_op (z x v y) :
    run (S.op z).val (tri x v y) = tri (x+z*y) v y := by
  rw [op,S.big.incl_val,S.big.run_td,S.big_E,tri_smul,tri_add]
  simp

lemma op_reg : Regular S.op :=
  (S.big.T_regular (regular_const (y := tri 1 0 0)) regular_id.neg).subtype_mk _

lemma op_zero : S.op 0 = 1 :=
  Subtype.ext (by change S.big.T _ (-0) = 1; rw [neg_zero,S.big.T_zero])

lemma op_add (x y) : S.op (x+y) = S.op x * S.op y :=
  Subtype.ext (by
    change S.big.T _ (-(x+y)) = _
    rw [neg_add,S.big.T_add]
    rfl)

lemma conj_op (t z) :
    S.emb (S.w t) * S.op z * (S.emb (S.w t))⁻¹ =
    S.op (z/(t:ℂ)^2) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine run_ext_sub fun w => ?_
  induction w using casesTri
  rw [Subgroup.coe_mul,Subgroup.coe_mul,run_mul,run_mul,S.emb_val,
    S.run_op,S.run_w,S.run_w,S.run_op,
    ← mul_assoc (z/_), div_mul_cancel₀ _ (pow_ne_zero _ t.ne_zero)]

lemma op_relation (x y : ℂ) (t : ℂˣ) (ht : (t:ℂ) = 1+x*y) :
    S.big.scal t * (S.emb (S.u x) * S.op y) =
    S.op (y/t) * S.emb (S.w t) * S.emb (S.u (x/t)) := by
  refine run_ext_sub fun w => ?_
  induction w using casesTri with | _ a b c =>
  simp only [Subgroup.coe_mul,run_mul,S.big.run_scal,S.emb_val,
    S.run_op,S.run_u,S.run_w]
  rw [tri_smul]
  have hz : (t:ℂ) ^ 2 * (x/t*a + c) = (t:ℂ) * (x*a + (t:ℂ)*c) := by
    rw [sq,mul_assoc,mul_add (t:ℂ) _ c,← mul_assoc (t:ℂ) (x/_),mul_div_cancel₀ _ t.ne_zero]
  rw [hz,← mul_assoc (y/_),div_mul_cancel₀ _ t.ne_zero, ht]
  congr 1 <;> ring

variable (k : ℕ+)

/-- Positive integral multiple, to normalize the period. -/
def step (z : ℂ) := S.u (k.val * z)

lemma step_regular : Regular (S.step k) :=
  S.u_regular.comp (regular_const.mul regular_id)

lemma step_gal (σ z) : S.step k (σ z) = S.J.gal σ (S.step k z) := by
  rw [step,step,← S.u_gal,map_mul,map_natCast]

lemma knz : (k.val : ℂ) ≠ 0 := by exact_mod_cast k.pos.ne'

lemma step_inj : Function.Injective (S.step k) :=
  fun _ _ h => mul_left_cancel₀ (knz k) (S.u_inj h)

lemma step_zero : S.step k 0 = 1 := by rw [step,mul_zero,S.u_zero]

lemma step_add (x y) : S.step k (x+y) = S.step k x * S.step k y := by
  simp only [step,mul_add,S.u_add]

lemma lev_step (z) : S.lev (S.step k z) = 1 := S.lev_u _

lemma conj_step (j z) :
    j * S.step k z * j⁻¹ = S.step k ((S.mj j:ℂ)*z) := by
  rw [step,step,S.conj_u,mul_left_comm]

lemma step_div (z) : S.step k (z/k.val) = S.u z := by
  rw [step,mul_div_cancel₀ _ (knz k)]

lemma range_step : range (S.step k) = range S.u :=
  Subset.antisymm (by rintro _ ⟨_,rfl⟩; exact ⟨_,rfl⟩)
    (by rintro _ ⟨z,rfl⟩; exact ⟨_,S.step_div k z⟩)

variable [Needs]

/-- Corresponding opposite. -/
def opp (z : ℂ) := S.big.q (S.op (z/k.val))

lemma opp_regular : Regular (S.opp k) :=
  S.big.q.regular.comp (S.op_reg.comp (by simp only [div_eq_mul_inv]; exact regular_id.mul regular_const))

lemma opp_zero : S.opp k 0 = 1 := by rw [opp,zero_div,op_zero,map_one]

lemma opp_add (x y) : S.opp k (x+y) = S.opp k x * S.opp k y := by
  simp only [opp,add_div,op_add,map_mul]

lemma conj_opp (t z) :
    S.i (S.w t) * S.opp k z * (S.i (S.w t))⁻¹ = S.opp k (z/(t:ℂ)^2) := by
  rw [S.i_eq,opp,opp,← map_inv,← map_mul,← map_mul,S.conj_op,div_right_comm]

lemma relation (x y : ℂ) (t : ℂˣ) (ht : (t:ℂ) = 1+x*y) :
    S.i (S.step k x) * S.opp k y =
    S.opp k (y/t) * S.i (S.w t) * S.i (S.step k (x/t)) := by
  have ht' : (t:ℂ) = 1+(k.val * x) * (y/k.val) := by
    rw [ht,mul_comm _ x,mul_assoc,mul_div_cancel₀ _ (knz k)]
  have := congrArg S.big.q.hom (S.op_relation _ _ _ ht')
  rw [map_mul,S.big.q_scal S.big.adj,one_mul,map_mul,map_mul,map_mul,
      div_right_comm y, mul_div_assoc] at this
  exact this

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
