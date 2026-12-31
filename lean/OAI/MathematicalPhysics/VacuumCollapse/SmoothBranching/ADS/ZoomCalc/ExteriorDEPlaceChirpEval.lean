module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Weight

/-!
# Evaluation of multivariate polynomials over K
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open MvPolynomial

variable [Zoom] {σ : Type} {p : MvPolynomial σ K} {x : σ → K}

/-! ## Prices -/

section
variable {a d : ℝ}

theorem Price.mv_eval₂ {R : Type} [CommSemiring R] {q : MvPolynomial σ R} {n : ℕ}
    (hx : Price (-d) x) (f : R →+* K) (hd : 0 ≤ d)
    (hq : ∀ m, Price a (f (q.coeff m))) (hn : q.totalDegree ≤ n) :
    Price (a - n*d) (eval₂ f x q) := by
  rw [eval₂_eq]
  refine .sum fun m hm => ((hq m).mul (.prod (fun i _ => (hx.apply i).pow (m i)))).mono ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, sub_eq_add_neg, mul_neg]
  gcongr
  exact (le_totalDegree hm).trans hn

theorem Price.mv_eval (hx : Price (-d) x) (hd : 0 ≤ d)
    (hp : ∀ m, Price a (p.coeff m)) {n : ℕ} (hn : p.totalDegree ≤ n) :
    Price (a - n*d) (eval x p) :=
  hx.mv_eval₂ (RingHom.id K) hd hp hn

theorem Price.mv_eval0 (hx : Price 0 x) (hp : ∀ m, Price a (p.coeff m)) :
    Price a (eval x p) := by
  rw [← neg_zero] at hx
  simpa only [mul_zero, sub_zero] using hx.mv_eval le_rfl hp le_rfl

theorem Price.mv_aeval (hx : Price (-d) x) (hd : 0 ≤ d)
    {q : MvPolynomial σ ℝ} {n : ℕ} (hn : q.totalDegree ≤ n) :
    Price (-(n*d)) (aeval x q) := by
  rw [← zero_sub]
  exact hx.mv_eval₂ (algebraMap ℝ K) hd (fun _ => .real _) hn

theorem price_coeff_pderiv (hp : ∀ m, Price a (p.coeff m)) (i : σ) (m) :
    Price a ((pderiv i p).coeff m) := by
  rw [coeff_pderiv, ← Nat.cast_add_one]
  exact ((hp _).mul (.natCast _)).mono (by rw [add_zero])

end

theorem mv_eval_of_totalDegree_le [Finite σ] {n : ℕ} (hn : p.totalDegree ≤ n) (x : σ → K) :
    eval x p = ∑ m ∈ (Finsupp.finite_of_degree_le n).toFinset,
      p.coeff m * eval x (monomial m 1) := by
  simp_rw [eval_monomial, one_mul]
  rw [eval_eq]
  apply Finset.sum_subset
  · intro m hm
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred, Finsupp.degree_apply]
    exact (le_totalDegree hm).trans hn
  · intro m _ hm
    rw [mem_support_iff, not_not] at hm
    rw [hm, zero_mul]

/-! ## Lifting -/

variable {A : Type} {U : Set A} {z : A → σ → K} {q : A → MvPolynomial σ K}

private theorem eval_ind (P : (A → K) → Prop)
    (hc : ∀ c, P (fun _ => c))
    (ha : ∀ {f g}, P f → P g → P (f+g))
    (hm : ∀ {f g}, P f → P g → P (f*g))
    (hz : ∀ i, P (fun a => z a i)) : P (fun a => eval (z a) p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp only [eval_C]; exact hc _
  | add _ _ h k => simp only [map_add]; exact ha h k
  | mul_X _ _ h => simp only [map_mul, eval_X]; exact hm h (hz _)

namespace LiftsOn
variable {R : Type} [Reps A R]

theorem mv_eval (p : MvPolynomial σ K) (hz : ∀ i, LiftsOn (fun a => z a i) U) :
    LiftsOn (fun a => eval (z a) p) U :=
  eval_ind (LiftsOn · U) const add mul hz

theorem mv_aeval (p : MvPolynomial σ ℝ) (hz : ∀ i, LiftsOn (fun a => z a i) U) :
    LiftsOn (fun a => aeval (z a) p) U :=
  (mv_eval (map (algebraMap ℝ K) p) hz).congr (fun _ _ => eval_map ..)

theorem mv_eval_family [Finite σ] (hz : ∀ i, LiftsOn (fun a => z a i) U)
    (hq : ∀ m, LiftsOn (fun a => (q a).coeff m) U)
    {n : ℕ} (hn : ∀ a ∈ U, (q a).totalDegree ≤ n) :
    LiftsOn (fun a => eval (z a) (q a)) U :=
  (sum (fun m _ => (hq m).mul (mv_eval _ hz))).congr
    (fun _ ha => (mv_eval_of_totalDegree_le (hn _ ha) _).symm)

theorem mv_coeff_pderiv (hq : ∀ m, LiftsOn (fun a => (q a).coeff m) U)
    (i : σ) (m) : LiftsOn (fun a => (pderiv i (q a)).coeff m) U := by
  simp only [coeff_pderiv]
  exact (hq _).mul (.const _)

end LiftsOn

/-! ## Arc calculus -/

section
variable [Arcs A]

namespace Hol

theorem mv_eval (p : MvPolynomial σ K) (hz : ∀ i, Hol (fun a => z a i) U) :
    Hol (fun a => eval (z a) p) U :=
  eval_ind (Hol · U) const add mul hz

theorem mv_aeval (p : MvPolynomial σ ℝ) (hz : ∀ i, Hol (fun a => z a i) U) :
    Hol (fun a => aeval (z a) p) U :=
  (mv_eval (map (algebraMap ℝ K) p) hz).congr (fun _ _ => eval_map ..)

theorem mv_eval_family [Finite σ] (hz : ∀ i, Hol (fun a => z a i) U)
    (hq : ∀ m, Hol (fun a => (q a).coeff m) U)
    {n : ℕ} (hn : ∀ a ∈ U, (q a).totalDegree ≤ n) :
    Hol (fun a => eval (z a) (q a)) U :=
  (sum (fun m _ => (hq m).mul (mv_eval _ hz))).congr
    (fun _ ha => (mv_eval_of_totalDegree_le (hn _ ha) _).symm)

theorem mv_coeff_pderiv (hq : ∀ m, Hol (fun a => (q a).coeff m) U)
    (i : σ) (m) : Hol (fun a => (pderiv i (q a)).coeff m) U := by
  simp only [coeff_pderiv]
  exact (hq _).mul (.const _)

end Hol

theorem HolAt.mv_eval [Prices A] [Sub A] {a : A} (p : MvPolynomial σ K)
    (hz : ∀ i, HolAt (fun b => z b i) a) :
    HolAt (fun b => eval (z b) p) a :=
  eval_ind (HolAt · a) HolAt.const HolAt.add HolAt.mul hz

end

theorem Arc.mv_eval {z : K → σ → K} (p : MvPolynomial σ K)
    (hz : ∀ i, Arc (fun a => z a i)) :
    Arc (fun a => eval (z a) p) :=
  eval_ind Arc Arc.const Arc.add Arc.mul hz

variable [Fintype σ]

theorem HasDifZ.mv_eval [Add A] [SMul K A] {a v : A} {w : σ → K}
    (p : MvPolynomial σ K) (hz : ∀ i, HasDifZ (fun b => z b i) a v (w i)) :
    HasDifZ (fun b => eval (z b) p) a v (∑ i, eval (z a) (pderiv i p) * w i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C => simpa using (HasDifZ.const _)
  | add _ _ h g =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact h.add g
  | mul_X p i h =>
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib]
    convert! h.mul (hz i) using 2
    · simp only [Finset.sum_mul, mul_right_comm _ (z a i)]
    · simp [pderiv_X, Pi.single_apply]

theorem difZ_mv_eval (p : MvPolynomial σ K) (x v : σ → K) :
    difZ (fun y => eval y p) x v = ∑ i, eval x (pderiv i p) * v i :=
  (HasDifZ.mv_eval p HasDifZ.id.apply).difZ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
