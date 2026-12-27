module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Eval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermCenter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
Centered variant of the evaluation estimate. Applied followed by chart
substitution in mass bounds. Mechanism: the evaluation estimate itself,
applied after multiplying the moment functional by a polynomial.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol

open Filter
open scoped Topology

open CategoryTheory Polynomial _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

section

variable {D : Type*} [Category D] [Preadditive D] [Linear ℝ D] {A B : D}

/-- Modulate time by a polynomial. -/
private def modulate (f : Series A B) (p : ℝ[X]) : Series A B :=
  moment.symm ((moment f).comp (LinearMap.mulLeft ℝ p))

private lemma moment_modulate (f : Series A B) (p q : ℝ[X]) :
    moment (modulate f p) q = moment f (p*q) := by
  rw [modulate, LinearEquiv.apply_symm_apply]; rfl

private lemma modulate_eq (f : Series A B) (p : ℝ[X]) (k : ℕ) :
    modulate f p k = ((-1:ℝ)^k*k.factorial)⁻¹ • moment f (p*X^k) :=
  (moment_to_coeff ..).symm.trans (by rw [moment_modulate])

variable [CostCat D] [CostLinear ℝ D] [Linear ℂ D] [CostLinear ℂ D] {f : Series A B}

private lemma modulate_sum (hf : IsEntire f) (z : ℂ) (p : ℝ[X]) :
    HasSum (fun k => z^k • modulate f p k) (moment (Formal.center f z 1) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact (hp.add hq).congr_fun (fun k => by simp [modulate_eq,add_mul,smul_add])
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul,
      map_smul,moment_X_pow,smul_smul]
    have h := (hasSum_nat_add_iff' n).mpr (hf.hasSum_center z 1 n)
    rw [Finset.sum_eq_zero (fun k hk => by
      simp [Formal.bin, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]), sub_zero] at h
    refine (h.const_smul _).congr_fun (fun k => ?_)
    rw [modulate_eq,smul_mul_assoc,mul_comm (X^n) (X^k), ← pow_add, map_smul,moment_X_pow]
    simp_rw [← IsScalarTower.algebraMap_smul ℂ (_:ℝ), smul_smul]
    congr 1
    rw [← Nat.add_choose_mul_factorial_mul_factorial]
    simp [Formal.bin,pow_add]
    have hk : (k.factorial : ℂ) ≠ 0 := by simp [Nat.factorial_ne_zero]
    field_simp

end

namespace PMWeight

variable {I : Type*} {C : I → Type*} [∀ i, Category (C i)] [∀ i, Preadditive (C i)]
  [∀ i, CostCat (C i)] [∀ i, Linear ℝ (C i)]
  {A B : ∀ i, C i} {F : ∀ i, Series (A i) (B i)}
  {u a b w v : I → ℝ}

private lemma modulated (hf : PMWeight u a b w F)
    {p : I → ℝ[X]} (hp : ∀ i, IsTest (a i) (b i) (p i))
    (hn : Moderate u (fun i => (p i).natDegree)) :
    PMWeight u a b w (fun i => modulate (F i) (p i)) := by
  refine of_test fun J v r hu q hq hqn => ?_
  refine (((hf.reindex r).mono hu).test (fun j => (hp _).mul (hq j)) ?_).congr
    (fun _ => (moment_modulate ..).symm)
  have : Moderate v (fun j => ((p (r j)).natDegree:ℝ) + (q j).natDegree) := by growth_bound
  exact this.of_le' (fun j => by rw [Nat.abs_cast]; exact_mod_cast natDegree_mul_le)

variable [∀ i, CostLinear ℝ (C i)]
  [∀ i, Linear ℂ (C i)] [∀ i, CostLinear ℂ (C i)] {z : I → ℂ}

public lemma center_le (hf : PMWeight u a b w F)
    (ha : Moderate u a) (hb : Moderate u b) (hz : Moderate u (fun i => ‖z i‖))
    (h : ∀ i t, t ∈ Set.Icc (a i) (b i) → -t*(z i).re + w i ≤ v i) :
    PMWeight u a b v (fun i => Formal.center (F i) (z i) 1) := by
  refine of_test fun J s r hu p hp hn => ?_
  refine ((((hf.reindex r).mono hu).modulated hp hn).eval_le (by growth_bound)
    (by growth_bound) (z := fun j => z (r j)) (by growth_bound) (fun j => h _)).congr (fun j => ?_)
  exact (modulate_sum (hf.isEntire _) ..).tsum_eq

public lemma center (hf : PMWeight u a b w F)
    (ha : Moderate u a) (hb : Moderate u b) (hz : Moderate u (fun i => ‖z i‖)) :
    PMWeight u a b (fun i => typeShift (a i) (b i) (z i) + w i)
      (fun i => Formal.center (F i) (z i) 1) :=
  hf.center_le ha hb hz (fun _ _ ht => add_le_add_left (le_typeShift ht _) _)

end PMWeight
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
