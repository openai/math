module

public import OAI.NumberTheory.Langlands.MerRegular
public import OAI.NumberTheory.Langlands.MerUnits.Gamma
public import OAI.NumberTheory.Langlands.MerUnits.LocalFinite
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import OAI.NumberTheory.Langlands.FiniteRS.Monomial

/-! # Rationality in q^(-s). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open IntermediateField

/-- The exponential coordinate as meromorphic function. -/
def Q (q : ℕ) : Mer := (MerUnits.expLinear (-(Real.log q : ℂ))).val

/-- Field of rational functions of q^(-s). -/
def rational (q : ℕ) : IntermediateField ℂ Mer := ℂ⟮Q q⟯

theorem const_mem_rational (q : ℕ) (c : ℂ) : Mer.const c ∈ rational q :=
  (rational q).algebraMap_mem c

theorem Q_mem_rational (q : ℕ) : Q q ∈ rational q := mem_adjoin_simple_self _ _

theorem Q_apply_exp (q : ℕ) (s : ℂ) : Q q s = Complex.exp (-(Real.log q : ℂ) * s) := rfl

theorem Q_ne_zero (q : ℕ) (s : ℂ) : Q q s ≠ 0 := Complex.exp_ne_zero _

theorem Q_mem_Reg (q : ℕ) (s : ℂ) : Q q ∈ Mer.Reg s :=
  Mer.mem_Reg_of_ne_zero (Q_ne_zero q s)

variable {q : ℕ}

theorem Q_apply (hq : 1 < q) (s : ℂ) : Q q s = (q : ℂ) ^ (-s) := by
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [Q_apply_exp, Complex.cpow_def_of_ne_zero hn, Complex.ofReal_log (by positivity),
    Complex.ofReal_natCast, neg_mul, mul_neg]

theorem Q_surj (hq : 1 < q) (a : ℂ) (ha : a ≠ 0) : ∃ s, Q q s = a := by
  have hn : -(Real.log q : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hq)).ne')
  exact ⟨_, by rw [Q_apply_exp, mul_div_cancel₀ (Complex.log a) hn, Complex.exp_log ha]⟩

theorem Q_add (q : ℕ) (s t : ℂ) : Q q (s + t) = Q q s * Q q t := by
  rw [Q_apply_exp, mul_add, Complex.exp_add]
  rfl

theorem Q_reflect (q : ℕ) (t : ℂ) :
    Mer.reflect t (Q q) = Mer.const (Q q t) * (Q q)⁻¹ := by
  ext s
  rw [Mer.reflect_apply, Mer.const_mul_apply, Mer.inv_apply]
  rw [Q_apply_exp, mul_sub, Complex.exp_sub, div_eq_mul_inv]
  rfl

theorem reflect_mem_rational (t : ℂ) {f : Mer} (h : f ∈ rational q) : Mer.reflect t f ∈ rational q := by
  suffices rational q ≤ (rational q).comap (Mer.reflect t) from this h
  apply adjoin_simple_le_iff.mpr
  change Mer.reflect t (Q q) ∈ rational q
  rw [Q_reflect]
  exact mul_mem (const_mem_rational _ _) ((rational q).inv_mem (Q_mem_rational q))

theorem translate_mem_rational (t : ℂ) {f : Mer} (h : f ∈ rational q) :
    Mer.translate t f ∈ rational q := by
  rw [show Mer.translate t f = Mer.reflect 0 (Mer.reflect t f) by
    ext s; simp [add_comm]]
  exact reflect_mem_rational _ (reflect_mem_rational _ h)

theorem eulerPoly_val (hq : 1 < q) (a : ℂ) :
    (MerUnits.eulerPoly q a).val = 1 - Mer.const a * Q q := by
  ext s
  rw [MerUnits.val_apply, MerUnits.eulerPoly_apply hq,
    Mer.sub_apply (Mer.Reg s).one_mem (mul_mem (Mer.const_mem_Reg _ _) (Q_mem_Reg _ _)),
    Mer.const_mul_apply, Mer.one_apply, Q_apply hq]

theorem ofRoots_mem_rational (hq : 1 < q) (A : Multiset ℂ) :
    (MerUnits.ofRoots q A).val ∈ rational q := by
  induction A using Multiset.induction with
  | empty => rw [MerUnits.ofRoots_zero, map_one]; exact (rational q).one_mem
  | cons a A ih =>
    rw [MerUnits.ofRoots_cons, map_mul, map_inv, eulerPoly_val hq]
    exact mul_mem ((rational q).inv_mem (sub_mem (rational q).one_mem (mul_mem
      (const_mem_rational _ _) (Q_mem_rational _)))) ih

theorem monomial_of_rat (hq : 1 < q) (f : MerUnits) (hr : f.val ∈ rational q)
    (ho : ∀ s, f.ord s = 0) :
    ∃ d : ℤ, ∃ c : ℂˣ,
      f = MerUnits.const c * MerUnits.expLinear (-(Real.log q : ℂ)) ^ d :=
  exists_monomial _ f ho (Q_ne_zero q) (Q_surj hq) hr

end OAI.NumberTheory.Langlands.FiniteRS
