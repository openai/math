module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Density.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Listener
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rho
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Simultaneous scalars; four closed tests for packets of two counts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Density

open BSDSpec.Trace Matrix Set Filter MeasureTheory
open scoped Classical Topology ENNReal

open Module
open Monitor

variable {n : Type} [Fintype n] [DecidableEq n] {M : Subgroup (GL n ℂ)}

variable {V W : Rho M}

def Scalars (V W : Rho M) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ∃ y : M, sector y = 1 ∧ V.ρ y = s • 1 ∧ W.ρ y = s • 1

private def listen (c : ℂ) : ℂ →* ℂ where
  toFun z := if z = 0 then 0 else Complex.exp (c * Real.log ‖z‖)
  map_one' := by simp
  map_mul' a b := by
    by_cases h : a = 0
    · simp [h]
    by_cases h' : b = 0
    · simp [h']
    simp [h,h',Real.log_mul,mul_add,Complex.exp_add]

lemma scalars [Finite (Components M)] (h : IsReductive M) (r : V.Regular) (r' : W.Regular)
    (x : M) (a : ℝ) (ha : 1 < a)
    (hv : ∀ z ∈ V.roots x, ‖z‖ = a) (hw : ∀ z ∈ W.roots x, ‖z‖ = a) :
    Scalars V W := by
  intro s hs
  let d := Nat.card (Components M)
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let b := Complex.log s / d
  let φ := listen (b / Real.log a)
  obtain ⟨y,hy⟩ := h.zclosed.listener x φ
  have eq (V : Rho M) (r : V.Regular) (hv : ∀ z ∈ V.roots x, ‖z‖ = a) :
      V.ρ (y ^ d) = s • 1 := by
    have : V.ρ y = Complex.exp b • 1 := by
      refine ext_maxGen (V.ρ x) (fun z v hm ↦ ?_)
      by_cases h0 : v = 0
      · simp [h0]
      have hz : z ∈ V.roots x := by
        have : Nontrivial (End.maxGenEigenspace (V.ρ x) z) :=
          ⟨⟨v,hm⟩,0,fun e ↦ h0 (congrArg Subtype.val e)⟩
        rw [Rho.roots, ← Multiset.count_pos, Polynomial.count_roots,
          ← LinearMap.finrank_maxGenEigenspace_eq]
        exact finrank_pos
      have hz' : z ≠ 0 := fun e ↦ V.zero_notMem_roots x (e ▸ hz)
      have ha' : (Real.log a : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos ha).ne'
      simpa [φ,listen,hz',hv _ hz,ha'] using
        (End.mem_eigenspace_iff.mp (hy V r z hm))
    have eb : (d : ℂ) * b = Complex.log s := by rw [mul_comm]; exact div_mul_cancel₀ _ hd
    rw [map_pow,this,smul_pow,one_pow,← Complex.exp_nat_mul,eb,Complex.exp_log hs]
  exact ⟨y ^ d, by rw [map_pow]; exact pow_card_eq_one', eq V r hv, eq W r' hw⟩

section

variable {G : Type} [Group G] (A : Rho G)

/-- false = raw, true = normalized (at arithmetic Frobenius). -/
def value (i : Bool) (x : G) : ℂ :=
  (A.ρ (if i then x⁻¹ else x)).charpoly.eval 1

open Polynomial

lemma value_stable (i : Bool) (g x : G) :
    value A i (g*x*g⁻¹) = value A i x := by
  unfold value
  rw [show (if i then (g*x*g⁻¹)⁻¹ else (g*x*g⁻¹)) =
    g * (if i then x⁻¹ else x) * g⁻¹ by cases i <;> simp [mul_assoc]]
  generalize (if i then x⁻¹ else x) = y
  have : (A.ρ (g*y*g⁻¹)).charpoly = (A.ρ y).charpoly := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (LinearMap.charpoly_monic _)]
    conv_rhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (LinearMap.charpoly_monic _)]
    congr 2; exact A.roots_conj g y
  rw [this]

lemma baseline (x : G) :
    value A true x * (A.ρ x).charpoly.eval 0 = value A false x := by
  unfold value
  simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.eval_charpoly, map_zero,
    zero_sub, map_one]
  rw [← map_mul, mul_neg, sub_mul, one_mul, ← map_mul, inv_mul_cancel, map_one, neg_sub]

lemma cp_zero (x : G) : (A.ρ x).charpoly.eval 0 ≠ 0 := by
  exact mt (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr (A.zero_notMem_roots x)

private def weight (i : Bool) (x : G) : ℂ := if i then (A.ρ x).charpoly.eval 0 else 1
private def fee (i : Bool) := if i then 0 else A.dim

private lemma weight_ne (i x) : weight A i x ≠ 0 := by
  cases i
  · exact one_ne_zero
  exact cp_zero A x

private lemma dilation (i : Bool) (x y : G) (s : ℂ) (hs : s ≠ 0) (hy : A.ρ y = s⁻¹ • 1) :
    (A.ρ x).charpoly.eval s = value A i (y*x) * weight A i x * s ^ fee A i := by
  have h : s • A.ρ (y*x) = A.ρ x := by
    rw [map_mul,hy,smul_mul_assoc,one_mul,smul_smul,mul_inv_cancel₀ hs,one_smul]
  have e t : (A.ρ x).charpoly.eval (s*t) = (A.ρ (y*x)).charpoly.eval t * s ^ A.dim := by
    rw [LinearMap.eval_charpoly, LinearMap.eval_charpoly, ← h, map_mul,
      ← Algebra.smul_def, ← smul_sub, LinearMap.det_smul, mul_comm]
    rfl
  conv_lhs => rw [← mul_one s, e]
  change value A false (y*x) * s ^ A.dim = _
  cases i
  · rw [weight, _root_.ite_eq_right Bool.false_ne_true, mul_one]; rfl
  · rw [← baseline A (y*x)]
    simp only [weight,fee,↓reduceIte,pow_zero,mul_one]
    simpa [← mul_assoc] using congrArg (value A true (y*x) * ·) (e 0).symm

private lemma extreme (x : G) (w : ℂ) (h : w ≠ 0) (n : ℕ) :
    rootMultiplicity 0 ((A.ρ x).charpoly * C w * X ^ n) = n := by
  have a := mul_ne_zero (LinearMap.charpoly_monic (A.ρ x)).ne_zero (C_ne_zero.mpr h)
  rw [rootMultiplicity_mul (mul_ne_zero a (pow_ne_zero _ X_ne_zero)),
    rootMultiplicity_mul a, rootMultiplicity_eq_zero (cp_zero A x),
    rootMultiplicity_eq_zero (show ¬(C w).IsRoot 0 by simp [IsRoot,h])]
  simpa using rootMultiplicity_X_sub_C_pow (0 : ℂ) n
end

open Polynomial

/-- A patch of agreement. Exact spectral conclusion on the whole component. -/
lemma agreement (h : Scalars V W) (i j : Bool) (x : M)
    (he : ∀ y, sector y = sector x → value V i y = value W j y) :
    V.dim = W.dim ∧ (0 < V.dim → i = j) ∧ (V.ρ x).charpoly = (W.ρ x).charpoly := by
  have eq : (V.ρ x).charpoly * C (weight W j x) * X ^ fee W j =
      (W.ρ x).charpoly * C (weight V i x) * X ^ fee V i := by
    refine eq_of_infinite_eval_eq _ _ ((finite_singleton (0 : ℂ)).infinite_compl.mono ?_)
    intro s hs
    obtain ⟨y,hy,hv,hw⟩ := h s⁻¹ (inv_ne_zero hs)
    simp only [_root_.Set.mem_ofPred_eq, eval_mul, eval_C, eval_pow, eval_X]
    rw [dilation V i x y s hs hv, dilation W j x y s hs hw,
      he _ (by rw [map_mul,hy,one_mul])]
    ring
  have hf := congrArg (rootMultiplicity 0) eq
  rw [extreme _ _ _ (weight_ne _ _ _), extreme _ _ _ (weight_ne _ _ _)] at hf
  rw [hf] at eq
  have eq' := mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) eq
  have hw := congrArg leadingCoeff eq'
  rw [leadingCoeff_mul,leadingCoeff_mul,
    (LinearMap.charpoly_monic _).leadingCoeff,(LinearMap.charpoly_monic _).leadingCoeff,
    leadingCoeff_C,leadingCoeff_C,one_mul,one_mul] at hw
  rw [hw] at eq'
  have cp := mul_right_cancel₀ (C_ne_zero.mpr (weight_ne _ _ _)) eq'
  have d : V.dim = W.dim := by
    simpa [Rho.dim, LinearMap.charpoly_natDegree] using congrArg natDegree cp
  refine ⟨d,fun hpos ↦ ?_,cp⟩
  cases i <;> cases j <;> simp [fee] at hf ⊢ <;> omega

def test (V W : Rho M) (ij : Bool × Bool) : Set M :=
  {x | value V ij.1 x = value W ij.2 x}

lemma test_closed (h : IsReductive M) (r : V.Regular) (s : W.Regular) (ij) :
    ZClosed (Subtype.val '' test V W ij) := by
  have hv {V : Rho M} (r : V.Regular) (i : Bool) : value V i ∈ reg M := by
    cases i
    · exact regular_eval r 1
    exact reg_inv (regular_eval r 1)
  exact h.zclosed.eq (hv r _) (hv s _)

lemma test_stable (V W : Rho M) (ij) : Stable (test V W ij) := by
  intro g x
  simp only [test, _root_.Set.mem_ofPred_eq, value_stable]

lemma holes_spec (h : Scalars V W) (x : M) (hx : sector x ∉ holes (test V W)) :
    V.dim = W.dim ∧ V.char x = W.char x := by
  obtain ⟨ij,hij⟩ := not_not.mp hx
  obtain ⟨hd,-,he⟩ := agreement h ij.1 ij.2 x hij
  rw [← V.sum_roots, ← W.sum_roots, Rho.roots, Rho.roots, he]
  exact ⟨hd,rfl⟩

open BSDSpec

variable {d : GalAbs ℚ →* M}

/-- The geometric part of separation. -/
theorem packets (h : Monitor d) (r : V.Regular) (s : W.Regular)
    (hne : ¬ V.Iso W) (hs : Scalars V W)
    (S : Set Nat.Primes)
    (eq : ∀ᶠ p in cofinite,
      let x := d (ratPlace p).arithFrob
      p ∈ S ↔ ∀ i j, value V i x ≠ value W j x) :
    ∃ p, HasPrimeDensity S p ∧
      (V.dim ≠ W.dim → p = 1) ∧
      (V.dim = W.dim → 2 ≤ p * (2 * ((endSize V : ℝ) + endSize W))) := by
  let E := test V W
  refine ⟨_, avoidance h E (test_closed h.red r s) (test_stable V W) ?_, ?_, ?_⟩
  · filter_upwards [eq] with p hp using
      hp.trans ⟨fun he ij ↦ he ij.1 ij.2, fun he i j ↦ he (i,j)⟩
  · intro hdim
    have := h.finite
    have : holes E = Set.univ := Set.eq_univ_of_forall fun c ↦ by
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (neutral M) c
      exact of_not_not (fun hx ↦ hdim (holes_spec hs x hx).1)
    rw [this,ncard_univ,div_self]
    exact_mod_cast (Nat.card_pos (α := Components M)).ne'
  exact fun hd ↦ components_bound h.red r s hd hne _ (fun x hx ↦ (holes_spec hs x hx).2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Density
