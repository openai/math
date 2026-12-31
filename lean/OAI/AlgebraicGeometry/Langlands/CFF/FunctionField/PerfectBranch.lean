module

public import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField.PerfectPlaces
public import OAI.AlgebraicGeometry.Langlands.CFF.Branch
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Evaluating perfected functions on branches -/

@[expose] public section

noncomputable section
open Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF.FunctionField

variable {k : Type} [Field k] [IsAlgClosed k] (D : FunctionField k)

local notation "q" => ringExpChar k
variable {K : Type*} [NormedField K] [PerfectField K] [Algebra k K]
  (b : Branch K k D.F) {S : Set D.Places}

local instance expK : ExpChar K (ringExpChar k) :=
  expChar_of_injective_algebraMap (algebraMap k K).injective _

def evalLocal : D.localRing b.w →ₐ[k] K := D.liftLocal q b.ρ

@[simp] theorem evalLocal_incl (x) :
    D.evalLocal b (D.inclLocal b.w x) = b.ρ x :=
  D.liftLocal_incl q _ _

open Classical in
/-- Evaluation, zero convention at poles. -/
def eval (x : D.Generic) : K :=
  if h : x ∈ D.localRing b.w then D.evalLocal b ⟨x, h⟩
  else (D.evalLocal b ⟨x⁻¹, ((D.perfectPlace b.w).valuation x).resolve_left h⟩)⁻¹

theorem eval_of_mem {x} (hx : x ∈ D.localRing b.w) :
    D.eval b x = D.evalLocal b ⟨x, hx⟩ := dite_eq_left hx

@[simp] theorem eval_incl (x : D.F) : D.eval b (D.incl x) = b.eval x := by
  rw [Branch.eval]
  split
  · next h =>
      rw [D.eval_of_mem b ((D.incl_mem_localRing _).mpr h)]
      exact D.evalLocal_incl _ ⟨_, h⟩
  · next h =>
      rw [FunctionField.eval, dite_eq_right (mt (D.incl_mem_localRing _).mp h)]
      congr 1
      rw [← D.evalLocal_incl]
      congr 1
      exact Subtype.ext (map_inv₀ D.incl _).symm

theorem eval_pow (x : D.Generic) (m : ℕ) : D.eval b (x ^ m) = D.eval b x ^ m := by
  obtain rfl | hm := eq_or_ne m 0
  · rw [pow_zero, pow_zero, D.eval_of_mem _ (one_mem _)]
    exact map_one (D.evalLocal b)
  unfold eval
  have he : x ^ m ∈ D.localRing b.w ↔ x ∈ D.localRing b.w := by
    rw [D.mem_localRing, D.ord_pow, D.mem_localRing, mul_nonneg_iff_of_pos_left
      (by exact_mod_cast Nat.pos_of_ne_zero hm)]
  split
  · next h =>
      rw [dite_eq_left (he.mp h), ← map_pow]
      rfl
  · next h =>
      rw [dite_eq_right (mt he.mpr h), inv_pow, ← map_pow]
      congr 2
      exact Subtype.ext (inv_pow x m).symm

def evalField (hb : 0 < b.paramNorm) : D.Generic →ₐ[k] K :=
  D.lift q (b.evalField hb)

theorem evalField_apply (hb : 0 < b.paramNorm) (x : D.Generic) :
    D.evalField b hb x = D.eval b x := by
  obtain ⟨n, y, hy⟩ := D.down q x
  apply (iterateFrobeniusEquiv K q n).injective
  rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, ← map_pow, ← D.eval_pow, ← hy,
    D.eval_incl, evalField, lift_incl, Branch.evalField_apply]

def evalReg (hb : b.Valid S) : D.reg S →ₐ[k] K :=
  D.liftReg q (b.evalAffine hb)

theorem evalReg_apply (hb : b.Valid S) (x : D.reg S) :
    D.evalReg b hb x = D.eval b x := by
  obtain ⟨n, y, hy⟩ := D.downReg q x
  apply (iterateFrobeniusEquiv K q n).injective
  rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, ← map_pow, ← D.eval_pow]
  change _ = D.eval b (x ^ (q ^ n) : D.reg S)
  rw [← hy, evalReg, liftReg_incl, Branch.evalAffine_apply]
  exact (D.eval_incl ..).symm

@[simp] theorem eval_zero : D.eval b 0 = 0 :=
  (D.eval_of_mem b (zero_mem _)).trans (map_zero (D.evalLocal b))

theorem norm_eval {x : D.Generic} (hx : x ≠ 0) :
    ‖D.eval b x‖ = b.paramNorm ^ (D.ord b.w x : ℝ) := by
  obtain ⟨n, y, hy⟩ := D.down q x
  have hn : q ^ n ≠ 0 := pow_ne_zero _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..)).ne'
  have hy' : y ≠ 0 := (map_ne_zero_iff _ D.incl_injective).mp (hy.symm ▸ pow_ne_zero _ hx)
  apply (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg b.paramNorm_nonneg _) hn).mp
  rw [← norm_pow, ← D.eval_pow, ← hy, D.eval_incl, b.norm_eval hy', ← Real.rpow_intCast,
    ← Real.rpow_mul_natCast b.paramNorm_nonneg]
  congr 1
  rw [mul_comm]
  exact_mod_cast (D.ord_down b.w hy).symm

theorem norm_evalLocal_le_one (x : D.localRing b.w) :
    ‖D.evalLocal b x‖ ≤ 1 := by
  have e : D.eval b x = D.evalLocal b x := D.eval_of_mem b x.property
  rw [← e]
  obtain h | h := eq_or_ne (x : D.Generic) 0
  · simp [h]
  rw [D.norm_eval b h]
  exact Real.rpow_le_one b.paramNorm_nonneg b.paramNorm_lt_one.le
    (by exact_mod_cast (D.mem_localRing _).mp x.property)

theorem norm_evalLocal_lt (x : D.localRing b.w) (hx : D.residue b.w x = 0) :
    ‖D.evalLocal b x‖ < 1 := by
  obtain h | h := eq_or_ne (x : D.Generic) 0
  · rw [show x = 0 from Subtype.ext h]
    simp
  have ho : 0 < D.ord b.w x :=
    ((D.mem_localRing _).mp x.property).lt_of_ne fun e =>
      (D.residue_ne _ _).mpr ⟨fun h' => h (congrArg Subtype.val h'), e.symm⟩ hx
  have e : D.eval b x = D.evalLocal b x := D.eval_of_mem b x.property
  rw [← e, D.norm_eval b h]
  exact Real.rpow_lt_one b.paramNorm_nonneg b.paramNorm_lt_one (by exact_mod_cast ho)

theorem evalLocal_residue (x : D.localRing b.w) :
    ‖D.evalLocal b x - algebraMap k K (D.residue b.w x)‖ < 1 := by
  rw [← (D.evalLocal b).commutes, ← map_sub]
  exact D.norm_evalLocal_lt _ _ (by simp)

end OAI.AlgebraicGeometry.Langlands.CFF.FunctionField
