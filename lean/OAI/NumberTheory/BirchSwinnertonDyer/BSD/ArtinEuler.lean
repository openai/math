module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.EulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Log
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace

/-!
# Convergence and formalism on the right
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.ArtinRep
open Complex
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K] [Places K] (A : ArtinRep K)

theorem euler_degree (v : FPlace K) : (A.euler v).natDegree ≤ A.dim :=
  frobPoly_natDegree_le ..

theorem euler_root (v : FPlace K) {x : ℂ} (hx : x ∈ (A.euler v).roots) :
    ‖x‖ = 1 := by
  let := A.finite_image
  let n := Nat.card A.Image
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have hg (g : GalAbs K) : A.ρ (g ^ n) = 1 := by
    change A.faithful ((g : A.Image) ^ Nat.card A.Image) = 1
    rw [pow_card_eq_one', map_one]
  have h : frobOp false A.ρ v ^ n = 1 := by
    rw [frobOp, ← map_pow]
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change A.ρ ((v.frob false : GalAbs K) ^ n) y = y
    rw [hg]; rfl
  rw [euler, frobPoly_eq] at hx
  have he : x ^ n ∈ (frobOp false A.ρ v ^ n).charpoly.roots := by
    rw [roots_charpoly_pow]
    exact Multiset.mem_map.mpr ⟨_, hx, rfl⟩
  rw [h, LinearMap.charpoly_one] at he
  have hz := Polynomial.isRoot_of_mem_roots he
  rw [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one] at hz
  exact norm_eq_one_of_pow_eq_one (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)) hn

theorem euler_good : A.euler.Good 0 where
  monic v := frobPoly_monic ..
  degree_bdd := ⟨_, A.euler_degree⟩
  root_le v x hx := by simp [A.euler_root v hx]

variable {s : ℂ}

theorem euler_ne (hs : 1 < s.re) : A.euler.L s ≠ 0 :=
  A.euler_good.L_ne_zero (by simpa)

theorem euler_relation_of_tr {ι : Type*} [Fintype ι] (B : ι → ArtinRep K) (c : ι → ℤ)
    (h : ∀ v n, A.euler.tr v n = ∑ i, (c i : ℂ) * (B i).euler.tr v n)
    (hs : 1 < s.re) :
    A.euler.L s = ∏ i, (B i).euler.L s ^ c i := by
  have hs' : 0 + 1 < s.re := by simpa
  have he : A.euler.logL s = ∑ i, (c i : ℂ) * (B i).euler.logL s := by
    apply (A.euler_good.hasSum_logTerm hs').unique
    refine (hasSum_sum fun i (_ : i ∈ Finset.univ) =>
      ((B i).euler_good.hasSum_logTerm hs').mul_left (c i : ℂ)).congr_fun ?_
    rintro ⟨v,n⟩
    simp [Euler.logTerm, h, Finset.sum_mul, Finset.sum_div, mul_assoc, mul_div_assoc]
  rw [← A.euler_good.exp_logL hs', he, exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [exp_int_mul, (B i).euler_good.exp_logL hs']

theorem euler_conj_of_tr (B : ArtinRep K)
    (h : ∀ v n, A.euler.tr v n = conj (B.euler.tr v n))
    (hs : 1 < s.re) :
    A.euler.L s = conj (B.euler.L (conj s)) := by
  rw [← A.euler_good.exp_logL (by simpa), ← B.euler_good.exp_logL (by simpa), ← exp_conj]
  congr 1
  simp [Euler.logL, Euler.logLocal, Euler.logTerm, h, conj_tsum, Euler.conj_q_cpow]

open Polynomial

private lemma triv_aux (v : FPlace K) :
    (triv K).euler v = (1 : Module.End ℂ ℂ).charpoly :=
  frobPoly_unramified _ (triv K).ρ v (fun _ _ => rfl)

theorem triv_euler (v : FPlace K) : (triv K).euler v = X - C 1 := by
  simp [triv_aux, LinearMap.charpoly_one]

theorem triv_D (v : FPlace K) (s : ℂ) :
    (triv K).euler.D v s = 1 - (v.q : ℂ) ^ (-s) := by
  rw [Euler.D, triv_euler, Euler.reverse_X_sub_C, Euler.q_fPlace]
  simp

theorem triv_tr (v : FPlace K) (n : ℕ) : (triv K).euler.tr v n = 1 := by
  rw [Euler.tr_eq_trace (triv_aux v)]
  simp [LinearMap.trace_one]

private lemma term_eq (v : FPlace K) (n : ℕ) (z : ℂ) :
    (triv K).euler.logTerm v n z =
    exp (-((n+1) * Real.log v.q * z)) / ↑(n+1) := by
  rw [Euler.logTerm, triv_tr, one_mul, Euler.q_cpow, Euler.q_fPlace, ← exp_nat_mul]
  push_cast
  ring_nf

private lemma term_re (v : FPlace K) (n : ℕ) (z : ℂ) :
    ((triv K).euler.logTerm v n z).re =
      Real.exp (-(↑(n+1) * Real.log v.q * z.re)) *
      Real.cos (-(↑(n+1) * Real.log v.q * z.im)) / ↑(n+1) := by
  rw [term_eq, div_natCast_re]
  generalize Real.log _ = L
  simp [exp_re]

private lemma cos_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t r : ℝ) :
    0 ≤ 3 * (a / b) + 4 * (a * Real.cos (r*t) / b) + a * Real.cos (r*(2*t)) / b := by
  rw [mul_left_comm r, Real.cos_two_mul]
  refine (mul_nonneg (div_nonneg ha hb) (show 0 ≤ 2 * (Real.cos (r*t) + 1)^2 by positivity)).trans_eq ?_
  ring

/-- ζ_E(x) = |ζ_E(x)|, x>1. -/
theorem triv_norm_L {x : ℝ} (hx : 1 < x) :
    ↑‖(triv K).euler.L x‖ = (triv K).euler.L x := by
  have g := (triv K).euler_good
  have h := hasSum_im <| g.hasSum_logTerm (z := x) (by simpa)
  have hz : ((triv K).euler.logL x).im = 0 := by
    rw [← h.tsum_eq]
    refine (tsum_congr (g := fun _ => 0) ?_).trans tsum_zero
    rintro ⟨v,n⟩
    rw [term_eq, div_natCast_im]
    generalize Real.log _ = L
    simp [exp_im]
  rw [← g.exp_logL (by simpa), norm_exp, ofReal_exp]
  congr 1; apply Complex.ext <;> simp [hz]

/-- Mertens inequality from Euler positivity. -/
theorem triv_mertens (K : Type) [Field K] [NumberField K] [Places K]
    {x : ℝ} (hx : 1 < x) (t : ℝ) :
    let L := (triv K).euler.L
    1 ≤ (L x).re ^ 3 * ‖L (x + I*t)‖ ^ 4 * ‖L (x + I*(2*t))‖ := by
  have g := (triv K).euler_good
  have h (z : ℂ) (hz : z.re = x) := hasSum_re <| g.hasSum_logTerm (z := z) (by simpa [hz])
  have hs := (((h x rfl).mul_left 3).add ((h (x+I*t) (by simp)).mul_left 4)).add
    (h (x + I*(2*t)) (by simp))
  dsimp only
  rw [← triv_norm_L hx, ofReal_re]
  rw [← g.exp_logL (by simpa), ← g.exp_logL (by simpa), ← g.exp_logL (by simpa)]
  simp only [norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  push_cast
  rw [Real.one_le_exp_iff, ← hs.tsum_eq]
  apply tsum_nonneg
  rintro ⟨v,n⟩
  simp [term_re]
  exact cos_aux (Real.exp_pos _).le (by positivity) _ _

end BSD.Common.ArtinRep

namespace BSD.P1.MFunc
open Filter Topology Complex Common.ArtinRep

/-- No zeros on the boundary for the trivial Artin L-function over a
number field (given continuation, at most simple pole at 1). -/
theorem mertens_boundary (K : Type) [Field K] [NumberField K] [Places K]
    (f : MFunc) (h : ∀ z, 1 < z.re → f z = (triv K).euler.L z)
    (h1 : -1 ≤ f.ord 1) (ha : ∀ z, z.re = 1 → z ≠ 1 → 0 ≤ f.ord z)
    {z} (hz : z.re = 1) (hne : z ≠ 1) : f.ord z = 0 := by
  by_contra hz'
  have hz' : 1 ≤ f.ord z := by have := ha z hz hne; omega
  let t := z.im
  have e : 1 + I*t = z := by apply Complex.ext <;> simp [hz,t]
  have hi : t ≠ 0 := fun h => hne (by simpa [h] using e.symm)
  have h₂ := ha (1 + I*(2*t)) (by simp) (by simp [hi])
  let g := linear 1 * f
  have hg : 0 ≤ g.ord 1 := by simp [g]; omega
  let j := (linear z)⁻¹ * f
  have hj : 0 ≤ j.ord z := by simp [j]; omega
  have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa [ContinuousWithinAt] using!
      continuous_ofReal.continuousWithinAt (x := 1) (s := Set.Ioi 1)
  have hb := (((ord_nonneg.mp hg).continuousAt.tendsto.comp hc).pow 3).mul
    (((ord_nonneg.mp hj).continuousAt.tendsto.comp
      (e ▸ hc.add_const (I*t))).pow 4)
  have hlim := ((hb.mul ((ord_nonneg.mp h₂).continuousAt.tendsto.comp
    (hc.add_const _))).mul (hc.sub_const 1)).norm
  rw [sub_self, mul_zero, norm_zero] at hlim
  refine not_le.mpr zero_lt_one (ge_of_tendsto hlim ?_)
  refine eventually_mem_nhdsWithin.mono fun x (hx : 1 < x) => ?_
  have hne' : x + I*t ≠ z := by rw [← e]; simp [hx.ne']
  have hx' : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne'
  simp only [Function.comp_apply, g,j]
  rw [mul_apply_left (by simp [hx']), mul_apply_left (by simp [hne']), inv_apply,
    linear_apply, linear_apply, show x + I*t - z = x - 1 by rw [← e]; ring,
    h _ (by simpa), h _ (by simpa), h _ (by simpa)]
  have hm := triv_mertens K hx t
  dsimp only at hm
  rw [← triv_norm_L hx, ofReal_re] at hm
  simp only [norm_mul, norm_pow, norm_inv]
  refine hm.trans_eq ?_
  have : ‖(x : ℂ) - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx')
  field_simp

end BSD.P1.MFunc

end OAI.NumberTheory.BirchSwinnertonDyer
