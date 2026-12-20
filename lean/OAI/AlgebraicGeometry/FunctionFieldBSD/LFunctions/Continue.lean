module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.BirchSwinnertonDyer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Analytic
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Continuation and leading coefficient

Given rationality and leading coefficient in z=p^{1−s}:

* descend the rational fraction (as germ at 0) to argument q^{1−s}
  using invariance of the Euler product by rotations;
* deduce continuation;
* any continuation agrees meromorphically with the given one;
* compute its lead, restoring log factors.
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.BSD
variable (B : Base)

/-- All-place Euler product in variable z near zero. -/
def Germ (P : B.V → ℚ[X]) (F : PolyFrac ℚ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ),
    HasProd (fun v => (((P v).map (algebraMap ℚ ℂ)).eval (z ^ v.deg))⁻¹)
      ((F.map (algebraMap ℚ ℂ)).eval z)

private def val (P : ℚ[X]) (z : ℂ) : ℂ :=
  (P.map (algebraMap ℚ ℂ)).eval z

private lemma rotation (P : ℚ[X]) {d : ℕ} (hd : 0 < d)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) (z : ℂ) :
    ∑ i ∈ Finset.range d, val P (ζ ^ i * z) = d * val (P.contract d) (z ^ d) := by
  have swap (i n : ℕ) : (ζ ^ i)^n = (ζ ^ n)^i := by rw [← pow_mul, mul_comm, pow_mul]
  have poly (Q : ℂ[X]) :
      (∑ i ∈ Finset.range d, Q.comp (C (ζ ^ i) * X)) =
        C (d : ℂ) * (expand ℂ d) (Q.contract d) := by
    ext n
    rw [finsetSum_coeff, coeff_C_mul, coeff_expand hd, coeff_contract hd.ne']
    simp_rw [comp_C_mul_X_coeff, fun i => swap i n]
    rw [← Finset.mul_sum]
    split_ifs with h
    · rw [(hζ.pow_eq_one_iff_dvd n).mpr h, Nat.div_mul_cancel h]
      simp [mul_comm]
    · rw [geom_sum_eq ((hζ.pow_eq_one_iff_dvd n).not.mpr h), swap, hζ.pow_eq_one]
      simp
  unfold val
  rw [map_contract hd.ne']
  simpa only [eval_finsetSum, expand_eq_comp_X_pow, eval_comp, eval_mul, eval_C, eval_pow, eval_X]
    using congrArg (eval z) (poly (P.map (algebraMap ℚ ℂ)))

private lemma nz (Q : ℚ[X]) (h : Q.eval 0 = 1) :
    ∀ᶠ z in 𝓝 (0:ℂ), val Q z ≠ 0 := by
  have h0 : val Q 0 = 1 := by
    unfold val
    rw [← map_zero (algebraMap ℚ ℂ), eval_map_apply, h, map_one]
  exact (((Q.map (algebraMap ℚ ℂ)).continuous).continuousAt).eventually_ne
    (h0.trans_ne one_ne_zero)

variable {B} {P : B.V → ℚ[X]} {F : PolyFrac ℚ}

private lemma descend (h : Germ B P F) :
    let G := F.map (algebraMap ℚ ℂ)
    ∀ᶠ z in 𝓝 (0 : ℂ),
      val (F.num.contract B.deg) (z ^ B.deg) =
        val (F.den.contract B.deg) (z ^ B.deg) * G.eval z := by
  intro G
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ B.deg :=
    ⟨_, Complex.isPrimitiveRoot_exp _ B.deg_pos.ne'⟩
  have e (i : ℕ) : ∀ᶠ z in 𝓝 (0 : ℂ),
      val F.num (ζ ^ i * z) = val F.den (ζ ^ i * z) * G.eval z := by
    have t : Tendsto (fun z => ζ ^ i * z) (𝓝 (0:ℂ)) (𝓝 0) :=
      by simpa using ((tendsto_id (α:=ℂ) (x:=𝓝 0)).const_mul (ζ ^ i))
    filter_upwards [h, t.eventually h, t.eventually (nz _ F.den0)] with z a b c
    have w : G.eval z = G.eval (ζ ^ i * z) := by
      refine a.unique (b.congr_fun fun v => ?_)
      rw [mul_pow, ← pow_mul,
        (hζ.pow_eq_one_iff_dvd _).mpr (dvd_mul_of_dvd_right v.deg_dvd i), one_mul]
    rw [w]
    exact (mul_div_cancel₀ _ c).symm
  filter_upwards [(eventually_all_finset (Finset.range B.deg)).mpr (fun i _ => e i)] with z hz
  apply mul_left_cancel₀ (show (B.deg : ℂ) ≠ 0 by exact_mod_cast B.deg_pos.ne')
  rw [← mul_assoc, ← rotation _ B.deg_pos hζ, ← rotation _ B.deg_pos hζ, Finset.sum_mul]
  exact Finset.sum_congr rfl hz

lemma log_pos (B : Base) : 0 < Real.log B.p :=
  Real.log_pos (by exact_mod_cast B.prime.one_lt)

private def arg (B : Base) (s : ℂ) : ℂ :=
  Complex.exp ((1-s) * (Real.log B.p : ℂ))

private lemma shift (Q : ℚ[X]) {q d : ℕ} (h : q = B.p ^ d) (s : ℂ) :
    atShift q Q s = val Q (arg B s ^ d) := by
  rw [atShift, h, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_left_comm, Complex.exp_nat_mul]
  rfl

private abbrev right := Filter.comap Complex.re atTop

private lemma far {p : ℂ → Prop} :
    (∀ᶠ s in right, p s) ↔ ∃ c : ℝ, ∀ s : ℂ, c < s.re → p s := by
  rw [eventually_comap, atTop_basis_Ioi.eventually_iff]
  simp only [true_and, Set.mem_Ioi]
  exact exists_congr (fun c => ⟨fun h s hs => h hs s rfl,
    fun h _ hb s e => h s (e.symm ▸ hb)⟩)

private lemma arg_small (B : Base) : Tendsto (arg B) right (𝓝 0) := by
  have e : Tendsto (fun s => 1 - Complex.re s) right atBot := by
    refine tendsto_atBot.mpr fun b => far.mpr ⟨1 - b, ?_⟩
    intro s hs; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [arg, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.sub_re, Complex.one_re, Function.comp_def] using
    Real.tendsto_exp_atBot.comp (e.atBot_mul_const (log_pos B))

private lemma expEuler (h : Germ B P F) :
    let G := F.map (algebraMap ℚ ℂ)
    ∀ᶠ s in right,
      G.den.eval (arg B s) ≠ 0 ∧ G.eval (arg B s) ≠ 0 ∧
      HasProd (fun v => (atShift v.q (P v) s)⁻¹) (G.eval (arg B s)) := by
  intro G
  filter_upwards [(arg_small B).eventually h, (arg_small B).eventually (nz _ F.den0),
    (arg_small B).eventually (nz _ F.num0)] with s e d n
  exact ⟨d, div_ne_zero n d, e.congr_fun (fun v => by rw [shift _ v.q_eq]; rfl)⟩

theorem Germ.continuation (h : Germ B P F) : ∃ N D, Continuation B P N D := by
  let N := F.num.contract B.deg
  let D := F.den.contract B.deg
  have d0 : D.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_contract B.deg_pos.ne', zero_mul,
      coeff_zero_eq_eval_zero, F.den0]
  have dne : D ≠ 0 := fun e => zero_ne_one (by rwa [e, eval_zero] at d0)
  have t : Tendsto (fun s => arg B s ^ B.deg) right (𝓝 0) := by
    simpa [B.deg_pos.ne'] using (arg_small B).pow B.deg
  refine ⟨N, D, dne, far.mp ?_⟩
  filter_upwards [expEuler h, (arg_small B).eventually (descend h),
    t.eventually (nz D d0)] with s e r d
  rw [lValue, shift _ B.q_eq, shift _ B.q_eq, r, mul_div_cancel_left₀ _ d]
  exact ⟨fun v hv => e.2.1 (e.2.2.unique (hasProd_zero_of_exists_eq_zero
    ⟨v, inv_eq_zero.mpr hv⟩)), d, e.2⟩

private lemma unique {a b c d : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a Set.univ) (hb : AnalyticOnNhd ℂ b Set.univ)
    (hc : AnalyticOnNhd ℂ c Set.univ) (hd : AnalyticOnNhd ℂ d Set.univ)
    (h : ∀ᶠ s in right, b s ≠ 0 ∧ d s ≠ 0 ∧ a s / b s = c s / d s) :
    ∀ᶠ s in 𝓝[≠] (1:ℂ), a s / b s = c s / d s := by
  obtain ⟨r, hr⟩ := far.mp h
  obtain ⟨x, hx⟩ : ∃ x : ℂ, r < x.re := ⟨↑(r+1), by simp⟩
  have e : (fun s => a s * d s) = fun s => c s * b s := by
    refine (ha.mul hd).eq_of_eventuallyEq (hc.mul hb) (z₀:=x) ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hx)] with s hs
    obtain ⟨u, v, w⟩ := hr s hs
    exact (div_eq_div_iff u v).mp w
  have k {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ) (ne : f x ≠ 0) :
      ∀ᶠ s in 𝓝[≠] (1:ℂ), f s ≠ 0 := by
    by_contra fq
    exact ne (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ 1) fq (Set.mem_univ x))
  filter_upwards [k hb (hr x hx).1, k hd (hr x hx).2.1] with s u v
  exact (div_eq_div_iff u v).mpr (congrFun e s)

theorem Germ.leading (h : Germ B P F) {N D : ℚ[X]} (cont : Continuation B P N D)
    {r : ℕ} {a : ℚ} (ha : F.IsLead (r : ℤ) a) :
    Leading (lValue B N D) r ((a : ℂ) * (Real.log B.p : ℂ)^r) := by
  let G := F.map (algebraMap ℚ ℂ)
  have e : ∀ᶠ s in 𝓝[≠] (1:ℂ), lValue B N D s = G.eval (arg B s) := by
    have analytic (q : ℕ) (Q : ℚ[X]) : AnalyticOnNhd ℂ (atShift q Q) Set.univ :=
      fun _ _ => (PolyFrac.poly _ _).comp
        (((analyticAt_const.sub analyticAt_id).mul analyticAt_const).cexp)
    refine unique (analytic _ N) (analytic _ D) (analytic B.p F.num) (analytic B.p F.den) ?_
    filter_upwards [expEuler h, far.mpr cont.2] with s u v
    exact ⟨v.2.1, u.1, v.2.2.2.unique u.2.2⟩
  let c : ℂ := Real.log B.p
  have cne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (log_pos B).ne'
  have t : HasDerivAt (arg B) (-c) 1 := by
    simpa using! (((hasDerivAt_id' (1:ℂ)).const_sub 1).mul_const c).cexp
  have t0 : arg B 1 = 1 := by simp [arg]
  have u : Tendsto (arg B) (𝓝[≠] 1) (𝓝[≠] 1) := by
    simpa only [t0] using t.tendsto_nhdsNE (neg_ne_zero.mpr cne)
  have v : Tendsto (fun s => (1 - arg B s) / (s-1)) (𝓝[≠] 1) (𝓝 c) := by
    convert t.tendsto_slope.neg using 1
    · ext s
      rw [slope_def_field, t0, ← neg_div, neg_sub]
    · rw [neg_neg]
  have hG : G.IsLead r a := ha.map (algebraMap ℚ ℂ)
  refine ⟨mul_ne_zero hG.ne (pow_ne_zero _ cne), ?_⟩
  refine Tendsto.congr' ?_ ((hG.tendsto.comp u).mul (v.pow r))
  filter_upwards [e, u self_mem_nhdsWithin] with s eq ne
  have ne' : 1 - arg B s ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  rw [Function.comp_apply, eq, zpow_natCast, div_pow, ← mul_div_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ ne')]

end OAI.AlgebraicGeometry.FunctionFieldBSD.BSD
