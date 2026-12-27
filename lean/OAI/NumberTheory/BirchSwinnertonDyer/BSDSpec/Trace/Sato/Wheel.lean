module
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.RCLike.Extend

/-!
# Hodge rotations and frequencies
-/

@[expose] public section
noncomputable section

/-! ## Lower bounds on circle frequencies -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Sato
open Submodule

open scoped ComplexConjugate

private def wave (n : ℤ) : Circle →* ℂ where
  toFun z := ((z ^ n : Circle) : ℂ)
  map_mul' := by simp [mul_zpow]
  map_one' := by simp

private theorem independent :
    LinearIndependent ℂ (fun n z => wave n z) := by
  refine (linearIndependent_monoidHom Circle ℂ).comp wave ?_
  intro m n h
  by_contra e
  let z := Circle.exp (Real.pi / (m - n : ℤ))
  have hz : z ^ m = z ^ n := Subtype.ext (DFunLike.congr_fun h z)
  have : z ^ (m - n) = 1 := by rw [zpow_sub, hz, mul_inv_cancel]
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (by exact_mod_cast sub_ne_zero.mpr e)] at this
  have := congrArg (fun z : Circle => (z : ℂ)) this
  norm_num [Circle.coe_exp] at this

inductive Starts (k : ℤ) : (Circle → ℂ) → Prop where
  | atom (n : ℤ) (a : ℂ) (h : k ≤ n) : Starts k (fun z => (z : ℂ)^n * a)
  | add {f g} (h : Starts k f) (h' : Starts k g) : Starts k (fun z => f z + g z)

namespace Starts

variable {k l : ℤ} {f g : Circle → ℂ}

theorem zero : Starts k (fun _ => 0) := by simpa using atom k 0 le_rfl

theorem mul (h : Starts k f) (h' : Starts l g) :
    Starts (k+l) (fun z => f z * g z) := by
  induction h with
  | add _ _ a b => simpa only [add_mul] using a.add b
  | atom n a hn =>
    induction h' with
    | add _ _ a b => simpa only [mul_add] using a.add b
    | atom m b hm =>
      convert atom _ (a*b) (add_le_add hn hm) using 1
      ext z : 1
      rw [zpow_add₀ (by simp)]
      ring

theorem scale (h : Starts k f) (a : ℂ) :
    Starts k (fun z => a * f z) := by
  simpa using (atom 0 a le_rfl).mul h

private theorem listener (d : ℤ → ℂ) :
    ∃ L : (Circle → ℂ) →ₗ[ℂ] ℂ, ∀ n, L (wave n) = d n := by
  obtain ⟨L, h⟩ := ((Finsupp.linearCombination ℂ d).comp independent.repr).exists_extend
  refine ⟨L, fun n => ?_⟩
  have e := DFunLike.congr_fun h ⟨wave n, subset_span ⟨n, rfl⟩⟩
  rw [LinearMap.comp_apply] at e
  rw [LinearMap.comp_apply, independent.repr_eq_single n _ rfl] at e
  simpa using e

/-- A Fourier polynomial with nonnegative frequencies that also has
nonpositive frequencies is constant. Here phrased via conjugation. -/
theorem constant (h : Starts 0 f) (hb : Starts 0 (fun y => conj (f y))) (z : Circle) :
    f z = f 1 := by
  obtain ⟨L, hL⟩ := listener (fun n => if 0 ≤ n then (z : ℂ)^n - 1 else 0)
  have calc' {F} (h : Starts 0 F) :
      L F = F z - F 1 ∧ L (fun y => conj (F y)) = 0 := by
    induction h with
    | @add f g _ _ a b =>
      constructor
      · change L (f+g) = _
        rw [map_add, a.left, b.left]
        ring
      · simp_rw [map_add]
        exact (map_add L _ _).trans (by rw [a.right, b.right, add_zero])
    | atom n a hn =>
      constructor
      · have : (fun y : Circle => (y : ℂ)^n * a) = a • (wave n : Circle → ℂ) := by
          ext : 1; simp [wave, mul_comm]
        rw [this, map_smul, hL, _root_.ite_eq_left hn]
        simp [wave]; ring
      · have : (fun y : Circle => conj ((y : ℂ)^n * a)) =
            conj a • (wave (-n) : Circle → ℂ) := by
          ext : 1
          simp [wave, mul_comm, ← Circle.coe_inv_eq_conj]
        rw [this, map_smul, hL]
        rcases hn.eq_or_lt with hn|hn
        · simp [← hn]
        · rw [_root_.ite_eq_right (by omega), smul_zero]
  have hh := (calc' hb).right
  simp only [starRingEnd_self_apply] at hh
  exact sub_eq_zero.mp ((calc' h).left.symm.trans hh)

theorem hush {c : ℂ} (hk : 0 < k) (h : Starts k (fun _ => c)) : c = 0 := by
  obtain ⟨L, hL⟩ := listener (fun n => if n = 0 then 1 else 0)
  have kill {f} (h : Starts k f) : L f = 0 := by
    induction h with
    | @add f g _ _ a b =>
      change L (f+g) = _
      rw [map_add, a, b, add_zero]
    | atom n a hn =>
      have : (fun y : Circle => (y : ℂ)^n * a) = a • (wave n : Circle → ℂ) := by
        ext : 1; simp [wave, mul_comm]
      rw [this, map_smul, hL, _root_.ite_eq_right (by omega), smul_zero]
  have : (fun _ => c) = c • (wave 0 : Circle → ℂ) := by ext : 1; simp [wave]
  simpa [this, hL] using kill h

theorem finset_sum {ι : Type} (s : Finset ι) {f : ι → Circle → ℂ}
    (h : ∀ i, Starts k (f i)) : Starts k (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero (k := k))
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

end Starts

end BSDSpec.Trace.Sato

/-! ## Real rotations and frequencies of a weight-one Hodge structure -/

namespace BSDSpec.Trace.Sato
open Module Matrix
open scoped ComplexConjugate

variable {V : Type} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
  {n : Type} [Fintype n]
  (b : Basis n ℝ V)

abbrev Rotor (n : Type) := Circle → Matrix n n ℂ

def wheel (z : Circle) : Matrix n n ℂ :=
  of fun i j => b.coord i ((z : ℂ) • b j)

omit [Fintype n] in
theorem wheel_real (z : Circle) : (wheel b z).map conj = wheel b z := by
  ext i j
  apply Complex.conj_ofReal

omit [Fintype n] in
theorem wheel_start [DecidableEq n] : wheel b 1 = 1 := by
  ext
  simp [wheel, one_apply, Finsupp.single_apply, eq_comm, apply_ite Complex.ofReal]

variable [IsScalarTower ℝ ℂ V]

private theorem rs (a : ℝ) (x : V) : (a : ℂ) • x = a • x :=
  algebraMap_smul ℂ a x

theorem wheel_col (z : Circle) (i : n) :
    ∑ k, wheel b z k i • b k = (z : ℂ) • b i := by
  simp only [wheel, of_apply, rs]
  exact b.sum_repr _

theorem wheel_unique (z : Circle) (R : Matrix n n ℂ)
    (real : R.map conj = R)
    (col : ∀ i, ∑ k, R k i • b k = (z : ℂ) • b i) :
    R = wheel b z := by
  classical
  ext i j
  have e k : ((R k j).re : ℂ) = R k j :=
    Complex.conj_eq_iff_re.mp (Matrix.ext_iff.mpr real k j)
  have h : ∑ k, (R k j).re • b k = (z : ℂ) • b j := by
    simp_rw [← rs, e]
    exact col j
  rw [wheel, of_apply, ← h]
  simpa [Finsupp.single_apply] using (e i).symm

omit [Fintype n] in
theorem halves (x : n → ℂ) :
    ∃ f g : Dual ℂ V, ∀ i, x i = f (b i) + conj (g (b i)) := by
  have lift (u : n → ℝ) :
      ∃ f : Dual ℂ V, ∀ i, (f (b i)).re = u i := by
    refine ⟨Dual.extendRCLike (b.constr ℝ u), fun i => ?_⟩
    exact (Dual.re_extendRCLike_apply (𝕜 := ℂ) _ _).trans (b.constr_basis ℝ u i)
  obtain ⟨f, hf⟩ := lift (fun i => (x i).re)
  obtain ⟨g, hg⟩ := lift (fun i => (x i).im)
  let q := ((2 : ℝ)⁻¹ : ℂ)
  refine ⟨q • (f + Complex.I • g), q • (f - Complex.I • g), fun i => ?_⟩
  apply Complex.ext <;> simp [q, hf, hg] <;> ring

/-- Weight-one column of type `≥ p`, in a real basis. -/
def Voiced (p : ℤ) (x : n → ℂ) : Prop :=
  ∃ f g : Dual ℂ V, (1 < p → f = 0) ∧ (0 < p → g = 0) ∧
    ∀ i, x i = f (b i) + conj (g (b i))

variable {b} {p : ℤ} {x : n → ℂ}

omit [Fintype n] in
theorem voiced_nonpos (h : p ≤ 0) : Voiced b p x := by
  obtain ⟨f, g, he⟩ := halves b x
  exact ⟨f, g, by omega, by omega, he⟩

theorem Voiced.starts (h : Voiced b p x) (i) :
    Starts (2*p-1) (fun z => ∑ k, wheel b z k i * x k) := by
  obtain ⟨f, g, hf, hg, e⟩ := h
  have form (z : Circle) (l : Dual ℂ V) :
      ∑ k, wheel b z k i * l (b k) = (z : ℂ) * l (b i) := by
    simpa using congrArg l (wheel_col b z i)
  have anti (z : Circle) :
      ∑ k, wheel b z k i * conj (g (b k)) = (z : ℂ)^(-1 : ℤ) * conj (g (b i)) := by
    simpa [← Circle.coe_inv_eq_conj, wheel] using congrArg conj (form z g)
  simp_rw [e, mul_add, Finset.sum_add_distrib, form, anti]
  apply Starts.add
  · by_cases a : 1 < p
    · simpa [hf a] using Starts.zero (k := 2*p-1)
    simpa using Starts.atom 1 (f (b i)) (by omega : 2*p-1 ≤ 1)
  · by_cases a : 0 < p
    · simpa [hg a] using Starts.zero (k := 2*p-1)
    exact Starts.atom _ _ (by omega)

end BSDSpec.Trace.Sato

end OAI.NumberTheory.BirchSwinnertonDyer
