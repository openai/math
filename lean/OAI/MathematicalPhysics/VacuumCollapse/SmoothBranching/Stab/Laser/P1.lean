module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Real-variable polynomials with module values

Tools for finite-order polynomial-logarithmic profiles in the laser
construction. We certify actual functions as polynomials of bounded
degree. Coefficients are available if needed, but many arguments can
use interpolation on a fixed integer grid.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

set_option autoImplicit false

open Filter
open scoped Topology ContDiff

noncomputable section

open Finset

/-- Polynomial of degree ≤ d. -/
def P1 (d : ℕ) {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : ℝ → E) : Prop :=
  ∃ c : ℕ → E, ∀ r, f r = ∑ i ∈ range (d+1), (r ^ i) • c i

namespace P1

variable {E F G : Type*}
variable {d e : ℕ}

section Module

variable [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
variable {f g : ℝ → E}

lemma series (c : ℕ → E) : P1 d (fun r => ∑ i ∈ range (d+1), (r ^ i) • c i) :=
  ⟨c, fun _ => rfl⟩

lemma congr (hf : P1 d f) (h : ∀ r, f r = g r) : P1 d g := (funext h : f = g) ▸ hf

lemma add (hf : P1 d f) (hg : P1 d g) : P1 d (fun r => f r + g r) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨fun i => c i + b i, fun r => by simp only [hc, hb, smul_add, sum_add_distrib]⟩

lemma map (hf : P1 d f) (L : E →ₗ[ℝ] F) : P1 d (fun r => L (f r)) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨fun i => L (c i), fun r => by simp only [hc, map_sum, map_smul]⟩

lemma monomial {i : ℕ} (hi : i ≤ d) (x : E) : P1 d (fun r => (r ^ i) • x) :=
  ⟨fun j => if i = j then x else 0, fun r => by
    simp only [smul_ite, smul_zero, sum_ite_eq, mem_range, Nat.lt_succ_iff, hi, ↓reduceIte]⟩

lemma const (x : E) : P1 d (fun _ => x) := by
  simpa only [pow_zero, one_smul] using monomial (Nat.zero_le d) x

lemma zero : P1 d (fun _ => (0 : E)) := const _

lemma id : P1 1 (fun r => r) := by
  simpa only [pow_one, smul_eq_mul, mul_one] using monomial (show 1 ≤ 1 from le_rfl) (1 : ℝ)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → E} (h : ∀ i ∈ s, P1 d (f i)) :
    P1 d (fun r => ∑ i ∈ s, f i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (d := d) (E := E))
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma mono (hf : P1 d f) (h : d ≤ e) : P1 e f := by
  obtain ⟨c, hc⟩ := hf
  rw [funext hc]
  exact sum fun i hi => monomial ((Nat.lt_succ_iff.mp (mem_range.mp hi)).trans h) _

lemma const_smul (hf : P1 d f) (x : ℝ) : P1 d (fun r => x • f r) := hf.map (x • LinearMap.id)

lemma smul_const {f : ℝ → ℝ} (hf : P1 d f) (x : E) : P1 d (fun r => f r • x) :=
  hf.map (LinearMap.toSpanSingleton ℝ E x)

lemma prodMk {g : ℝ → F} (hf : P1 d f) (hg : P1 d g) : P1 d (fun r => (f r, g r)) :=
  ((hf.map (LinearMap.inl ℝ E F)).add (hg.map (LinearMap.inr ℝ E F))).congr fun _ => by simp

lemma fst {f : ℝ → E × F} (hf : P1 d f) : P1 d (fun r => (f r).1) := hf.map (LinearMap.fst ..)

lemma snd {f : ℝ → E × F} (hf : P1 d f) : P1 d (fun r => (f r).2) := hf.map (LinearMap.snd ..)

lemma bilinear [AddCommMonoid G] [Module ℝ G] {g : ℝ → F} (hf : P1 d f) (hg : P1 e g)
    (B : E →ₗ[ℝ] F →ₗ[ℝ] G) : P1 (d+e) (fun r => B (f r) (g r)) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨b, hb⟩ := hg
  simp only [hc, hb, map_sum, LinearMap.sum_apply]
  refine sum fun j hj => sum fun i hi => ?_
  have hil := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hjl := Nat.lt_succ_iff.mp (mem_range.mp hj)
  simp only [map_smul, LinearMap.smul_apply, smul_smul, ← pow_add]
  exact monomial (by omega) _

lemma smul {f : ℝ → ℝ} (hf : P1 d f) (hg : P1 e g) : P1 (d+e) (fun r => f r • g r) :=
  hf.bilinear hg (LinearMap.lsmul ℝ E)

lemma comp {g : ℝ → ℝ} (hf : P1 d f) (hg : P1 e g) : P1 (d*e) (fun r => f (g r)) := by
  have aux (n : ℕ) : P1 (n*e) (fun r => g r ^ n) := by
    induction n with
    | zero => simp only [pow_zero]; exact const _
    | succ n ih => simp only [pow_succ, Nat.succ_mul]; exact ih.smul hg
  obtain ⟨c, hc⟩ := hf
  simp only [hc]
  exact sum fun i hi => ((aux i).smul_const _).mono (Nat.mul_le_mul_right _
    (Nat.lt_succ_iff.mp (mem_range.mp hi)))

end Module

section Neg
variable [AddCommGroup E] [Module ℝ E] {f g : ℝ → E}

lemma neg (hf : P1 d f) : P1 d (fun r => -f r) := hf.map (-LinearMap.id)

lemma sub (hf : P1 d f) (hg : P1 d g) : P1 d (fun r => f r - g r) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Neg

section Algebra
variable [Semiring E] [Algebra ℝ E] {f g : ℝ → E}

lemma mul (hf : P1 d f) (hg : P1 e g) : P1 (d+e) (fun r => f r * g r) :=
  hf.bilinear hg (LinearMap.mul ℝ E)

lemma pow (hf : P1 d f) (i : ℕ) : P1 (i*d) (fun r => f r ^ i) := by
  induction i with
  | zero => simp only [pow_zero]; exact const _
  | succ i ih => simp only [pow_succ, Nat.succ_mul]; exact ih.mul hf

end Algebra

section Pi
variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)]
  {f : ℝ → ∀ i, E i}

lemma apply (hf : P1 d f) (i : ι) : P1 d (fun r => f r i) := hf.map (LinearMap.proj i)

lemma pi (h : ∀ i, P1 d (fun r => f r i)) : P1 d f := by
  choose c hc using h
  exact ⟨fun j i => c i j, fun r => funext fun i => by
    rw [Finset.sum_apply]
    exact hc i r⟩

end Pi

section Interp

open Polynomial

/-- Lagrange weight at node `i`, degree bound `d`. -/
def pw (d i : ℕ) (r : ℝ) : ℝ :=
  (Lagrange.basis (range (d+1)) (Nat.cast : ℕ → ℝ) i).eval r

/-- Coefficient extraction weight (degree-`j` coefficient). -/
def cw (d i j : ℕ) : ℝ :=
  (Lagrange.basis (range (d+1)) (Nat.cast : ℕ → ℝ) i).coeff j

lemma cw_rat (d i j : ℕ) :
    cw d i j =
    ((Lagrange.basis (range (d+1)) (Nat.cast : ℕ → ℚ) i).coeff j : ℝ) := by
  have h : Lagrange.basis (range (d+1)) (Nat.cast : ℕ → ℝ) i =
      Polynomial.map (algebraMap ℚ ℝ) (Lagrange.basis (range (d+1)) (Nat.cast : ℕ → ℚ) i) := by
    simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod]
  rw [cw, h, coeff_map]
  simp

lemma pw_nat {j : ℕ} (i : ℕ) (hj : j ≤ d) : pw d i j = if i = j then 1 else 0 := by
  have hj' := mem_range.mpr (Nat.lt_succ_iff.mpr hj)
  split_ifs with h
  · subst i
    exact Lagrange.eval_basis_self Nat.cast_injective.injOn hj'
  · exact Lagrange.eval_basis_of_ne h hj'

lemma pw_series {i : ℕ} (hi : i ≤ d) (r : ℝ) :
    pw d i r = ∑ j ∈ range (d+1), (r ^ j) • cw d i j := by
  have hi' := mem_range.mpr (Nat.lt_succ_iff.mpr hi)
  rw [pw, eval_eq_sum_range, Lagrange.natDegree_basis Nat.cast_injective.injOn hi',
    card_range]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma pw_poly {i : ℕ} (hi : i ≤ d) : P1 d (pw d i) :=
  ⟨_, pw_series hi⟩

lemma sum_cw_mul_pow {j : ℕ} (hj : j ≤ d) (k : ℕ) :
    ∑ i ∈ range (d+1), cw d i k * (i : ℝ) ^ j = if k = j then 1 else 0 := by
  have hd : ((X : ℝ[X]) ^ j).degree < #(range (d+1)) := by
    rw [degree_X_pow, card_range]
    exact_mod_cast Nat.lt_succ_iff.mpr hj
  rw [← coeff_X_pow, Lagrange.eq_interpolate Nat.cast_injective.injOn hd,
    Lagrange.interpolate_apply, finsetSum_coeff]
  exact sum_congr rfl fun i _ => by rw [eval_pow, eval_X, coeff_C_mul]; exact mul_comm _ _

variable [AddCommMonoid E] [Module ℝ E] {f g : ℝ → E}

/-- Coefficient via grid extraction (`d` degree bound). -/
def coef (d : ℕ) (f : ℝ → E) (j : ℕ) : E := ∑ i ∈ range (d+1), cw d i j • f i

lemma coef_series (c : ℕ → E) (k : ℕ) :
    coef d (fun r => ∑ j ∈ range (d+1), (r ^ j) • c j) k = if k ≤ d then c k else 0 := by
  simp only [coef, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  have aux {j} (hj : j ∈ range (d+1)) := sum_cw_mul_pow (Nat.lt_succ_iff.mp (mem_range.mp hj)) k
  simp (config := {contextual := true}) only [← Finset.sum_smul, aux, ite_smul, one_smul, zero_smul]
  rw [sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff]

lemma eq_series (hf : P1 d f) (r : ℝ) :
    f r = ∑ j ∈ range (d+1), (r ^ j) • coef d f j := by
  obtain ⟨c, hc⟩ := hf
  rw [funext hc]
  exact sum_congr rfl fun j hj => by rw [coef_series, ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj))]

lemma interp (hf : P1 d f) (r : ℝ) : f r = ∑ i ∈ range (d+1), pw d i r • f i := by
  rw [hf.eq_series r]
  simp only [coef, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by
    rw [← Finset.sum_smul, pw_series (Nat.lt_succ_iff.mp (mem_range.mp hi))]
    rfl

lemma of_interp (h : ∀ r, f r = ∑ i ∈ range (d+1), pw d i r • f i) : P1 d f := by
  conv => arg 2; rw [funext h]
  exact sum fun i hi => (pw_poly (Nat.lt_succ_iff.mp (mem_range.mp hi))).smul_const _

lemma ext (hf : P1 d f) (hg : P1 d g) (h : ∀ i : ℕ, i ≤ d → f i = g i) : f = g := by
  funext r
  rw [hf.interp r, hg.interp r]
  exact sum_congr rfl fun i hi => by rw [h i (Nat.lt_succ_iff.mp (mem_range.mp hi))]

lemma sum_pw (d : ℕ) (r : ℝ) : ∑ i ∈ range (d+1), pw d i r = 1 := by
  simpa only [smul_eq_mul, mul_one] using ((const (d := d) (1 : ℝ)).interp r).symm

lemma diag {f : ℝ → ℝ → E} (hx : ∀ y, P1 d (fun x => f x y))
    (hy : ∀ x, P1 e (f x)) : P1 (d+e) (fun x => f x x) := by
  have eq : ∀ x, f x x = ∑ i ∈ range (d+1), pw d i x • f i x := fun x => (hx x).interp x
  rw [funext eq]
  exact sum fun i hi => (pw_poly (Nat.lt_succ_iff.mp (mem_range.mp hi))).smul (hy _)

end Interp

section Analytic

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : ℝ → E} {n : ℕ∞ω}

lemma clm (hf : P1 d f) (L : E →L[ℝ] F) : P1 d (fun r => L (f r)) := hf.map L.toLinearMap

lemma contDiff (hf : P1 d f) : ContDiff ℝ n f := by
  obtain ⟨c, hc⟩ := hf
  rw [funext hc]
  exact ContDiff.sum fun _ _ => (contDiff_id.pow _).smul contDiff_const

lemma contDiffAt (hf : P1 d f) {r : ℝ} : ContDiffAt ℝ n f r := hf.contDiff.contDiffAt

lemma continuous (hf : P1 d f) : Continuous f := (hf.contDiff (n := 0)).continuous

lemma of_tendsto {ι : Type*} {l : Filter ι} [NeBot l] {u : ι → ℝ → E}
    (hu : ∀ᶠ i in l, P1 d (u i))
    (hf : ∀ r, Tendsto (fun i => u i r) l (𝓝 (f r))) : P1 d f := by
  refine of_interp fun r => tendsto_nhds_unique_of_eventuallyEq (hf r)
    (tendsto_finsetSum _ fun j _ => (hf j).const_smul (pw d j r)) ?_
  exact hu.mono fun i hi => hi.interp r

lemma fderiv_at {f : ℝ → F → E} {x : F} (hf : ∀ᶠ y in 𝓝 x, P1 d (fun r => f r y))
    (hd : ∀ r, DifferentiableAt ℝ (f r) x) : P1 d (fun r => fderiv ℝ (f r) x) := by
  refine of_interp fun r => ?_
  have h : f r =ᶠ[𝓝 x] fun y => ∑ i ∈ range (d+1), pw d i r • f i y :=
    hf.mono fun y hy => hy.interp r
  rw [h.fderiv_eq, fderiv_fun_sum]
  swap; · exact fun i _ => (hd _).const_smul _
  exact sum_congr rfl fun i _ => fderiv_fun_const_smul (hd _) _

lemma iteratedFDeriv_at {f : ℝ → F → E} {x : F} (hf : ∀ᶠ y in 𝓝 x, P1 d (fun r => f r y))
    {k : ℕ} (hd : ∀ r, ContDiffAt ℝ k (f r) x) : P1 d (fun r => iteratedFDeriv ℝ k (f r) x) := by
  refine of_interp fun r => ?_
  have h : f r =ᶠ[𝓝 x] fun y => ∑ i ∈ range (d+1), pw d i r • f i y :=
    hf.mono fun y hy => hy.interp r
  rw [(h.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_sum_apply]
  swap; · exact fun i _ => (hd _).const_smul _
  exact sum_congr rfl fun i _ => iteratedFDeriv_const_smul_apply (hd _)

lemma deriv_series (hf : P1 d f) (r : ℝ) :
    deriv f r = ∑ j ∈ range (d+1), r ^ (j-1) • (j : ℝ) • coef d f j := by
  apply HasDerivAt.deriv
  conv => arg 1; rw [funext hf.eq_series]
  exact HasDerivAt.fun_sum fun j _ => by
    rw [smul_smul, mul_comm]
    exact (hasDerivAt_pow j r).smul_const _

lemma deriv (hf : P1 d f) : P1 (d-1) (deriv f) := by
  rw [funext hf.deriv_series]
  exact sum fun j hj => monomial
    (Nat.sub_le_sub_right (Nat.lt_succ_iff.mp (mem_range.mp hj)) _) _

end Analytic

end P1

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser
