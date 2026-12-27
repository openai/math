module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Values

/-!
# Log mean inequality and minimum length
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open Set Metric ComplexConjugate Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {B C : Type} [AddCommGroup B] [AddCommGroup C]

namespace Base

private lemma net (X : Base E B C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, ∃ y, ‖x-y‖ < δ ∧ n • X.exp y = 0 := by
  obtain ⟨r,hr,h⟩ := X.cov
  obtain ⟨n,hn⟩ := exists_nat_gt (r/δ)
  have hp : 0 < (n:ℝ) := (by positivity : 0 < r/δ).trans hn
  refine ⟨n, by exact_mod_cast hp, fun x => ?_⟩
  obtain ⟨d,hd,hx⟩ := h ((n:ℝ) • x)
  refine ⟨(n:ℝ)⁻¹ • d, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_left _ hp.le
    refine lt_of_le_of_lt ?_ ((div_lt_iff₀ hδ).mp hn)
    rwa [← Real.norm_of_nonneg hp.le, ← norm_smul, Real.norm_of_nonneg hp.le,
      smul_sub, smul_inv_smul₀ hp.ne']
  · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hp.ne']
    exact hd

variable [FiniteDimensional ℂ E]

private lemma mean_test (X : Base E B C) (M : Mean E) {f : E → ℝ} (hf : Continuous f)
    (per : ∀ x y, X.exp x = X.exp y → f x = f y)
    (gr : ∀ (n : ℕ), 0 < n → ∀ [Fintype (X.grid n)], ∃ z,
      0 ≤ ∑ b : X.grid n, f (z + X.lift b)) :
    0 ≤ M.r f := by
  let := FiniteDimensional.proper ℂ E
  by_contra! neg
  obtain ⟨ε,hε,hneg⟩ := exists_between (neg_pos.mpr neg)
  obtain ⟨r,-,hc⟩ := X.cov
  have comp := isCompact_closedBall (0:E) r
  obtain ⟨K,hK⟩ := comp.exists_bound_of_continuousOn hf.continuousOn
  have sub (d) (hd : d ∈ X.Λ) (x : E) : f (x-d) = f x :=
    per _ _ (by rw [map_sub,X.mem.mp hd,sub_zero])
  have bd (x) : f x ∈ Icc (-K) K := by
    obtain ⟨d,hd,h⟩ := hc x
    rw [← sub d hd]
    exact abs_le.mp (hK _ (by simpa using h))
  obtain ⟨δ,hδ,u⟩ := mem_uniformity_dist.mp
    (comp.uniformContinuousAt_of_continuousAt f (fun _ _ => hf.continuousAt)
      (dist_mem_uniformity hε))
  have cont (x y) (h : ‖x-y‖ < δ) : f x - f y ≤ ε := by
    obtain ⟨d,hd,hx⟩ := hc x
    have hd' : dist (x-d) (y-d) < δ := by rwa [dist_sub_right,dist_eq_norm_sub]
    have he : dist (f (x-d)) (f (y-d)) < ε :=
      u hd' (show x-d ∈ closedBall 0 r by simpa using hx)
    rw [sub d hd, sub d hd, Real.dist_eq] at he
    exact le_of_abs_le he.le
  obtain ⟨n,hn,net⟩ := X.net hδ
  have := X.finite_grid hn
  let := Fintype.ofFinite (X.grid n)
  obtain ⟨z,hz⟩ := gr n hn
  let g x := ∑ b : X.grid n, f (x + X.lift b)
  have hg (x) : 0 ≤ ε * Fintype.card (X.grid n) + g x := by
    obtain ⟨y,hy,ky⟩ := net (z-x)
    obtain ⟨c,hc⟩ := X.from_grid hn ky
    have e : g (x+y) = g x := by
      refine Finset.sum_equiv (Equiv.addLeft c) (by simp) (fun b _ => per _ _ ?_)
      rw [map_add,map_add,hc,map_add,X.exp_lift,X.exp_lift]
      change _ = X.exp x + X.emb ((c:B)+(b:B))
      rw [map_add,add_assoc]
    have h : g z - g (x+y) ≤ ∑ _b : X.grid n, ε := by
      unfold g
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun _ _ => cont _ _ ?_)
      rwa [add_sub_add_right_eq_sub, ← sub_sub]
    rw [e] at h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    linarith only [h, show 0 ≤ g z from hz]
  have hg' (x) : g x ∈ Icc (-ε * Fintype.card (X.grid n)) (∑ _b : X.grid n, K) :=
    ⟨by linarith only [hg x], Finset.sum_le_sum (fun _ _ => (bd _).2)⟩
  have h := (M.bound g hg').1
  have t (y) : M.r (fun x => f (x+y)) = M.r f := M.trans y _ bd
  unfold g at h
  rw [M.r_sum _ (fun (b : X.grid n) x => f (x + X.lift b))] at h
  simp only [t, Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at h
  have pos : (0:ℝ) < Fintype.card (X.grid n) := by exact_mod_cast Fintype.card_pos
  linarith only [h,mul_lt_mul_of_pos_left hneg pos]

end Base

private lemma dense_nonzero {f : E → ℂ} (hf : Differentiable ℂ f)
    (x : E) (hx : f x ≠ 0) : Dense {y | f y ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hu ⟨a,ha⟩
  by_contra h
  let l (z : ℂ) := a + z • (x-a)
  have hd : Differentiable ℂ l := by unfold l; fun_prop
  have hn : AnalyticOnNhd ℂ (f ∘ l) univ := fun z _ => (hf.comp hd).analyticAt z
  have he : f ∘ l =ᶠ[𝓝 0] 0 := by
    filter_upwards [(hd.continuous.tendsto 0) (hu.mem_nhds (show l 0 ∈ U by simpa [l]))]
      with z hz
    exact not_not.mp fun ne => h ⟨_,hz,ne⟩
  apply hx
  simpa [l] using hn.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ trivial he (mem_univ 1)

namespace Shift

variable {X : Base E B C} {p : Nat.Primes}

private lemma np : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero

private lemma open_dense (s : Shift X p) (hs : ∃ x, s.g x ≠ 0) (b : E) :
    let U := {y | s.g ((p:ℕ) • (y+b)) ≠ 0}
    IsOpen U ∧ Dense U := by
  obtain ⟨x,hx⟩ := hs
  let l (y : E) := (p:ℕ) • (y+b)
  have hd : Differentiable ℂ l := by
    unfold l
    simp only [← Nat.cast_smul_eq_nsmul ℂ]
    fun_prop
  refine ⟨isOpen_ne_fun (s.theta.continuous.comp hd.continuous) continuous_const, ?_⟩
  have hz : l ((p.val:ℝ)⁻¹ • x - b) = x := by
    unfold l
    rw [sub_add_cancel, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ np]
  have ne : (Real.exp (‖x‖^2) : ℂ) * s.g x ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hx
  rw [← hz] at ne
  exact (dense_nonzero (s.theta.hol.comp hd) _ ne).mono
    (fun _ h => right_ne_zero_of_mul h)

variable [FiniteDimensional ℂ E]

private lemma grid (s : Shift X p) (ar : s.Arith) (hs : ∃ x, s.g x ≠ 0)
    (n : ℕ) (hn : 0 < n) [Fintype (X.grid n)] :
    ∃ z, 1 ≤ ∏ b : X.grid n, ‖s.g ((p:ℕ) • (z + X.lift b))‖^2 := by
  let := FiniteDimensional.proper ℂ E
  let U (b : X.grid n) := {y | s.g ((p:ℕ) • (y + X.lift b)) ≠ 0}
  have op (b) : IsOpen (U b) := (s.open_dense hs _).1
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen op (fun _ => (s.open_dense hs _).2)).nonempty
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp (isOpen_iInter_of_finite op) x hx
  obtain ⟨m,hm,net⟩ := X.net hδ
  obtain ⟨y,hy,ky⟩ := net x
  exact s.prod_grid ar hn hm y ky (mem_iInter.mp (h (by rwa [mem_ball, dist_comm,dist_eq_norm_sub])))

private lemma nonvanishing (s : Shift X p) (hr : X.regular p) : ∃ x, s.g x ≠ 0 := by
  by_contra! h
  obtain ⟨a,b,ha,-,hb⟩ := X.mass_bounds
  let M : Mean E := Classical.ofNonempty
  have pos := ha.trans_le (hb M).1
  rw [← s.mass hr] at pos
  simp [Mean.mass,h] at pos

lemma entropy (s : Shift X p) (ar : s.Arith) (hr : X.regular p)
    (M : Mean E) {b : E → ℝ} (hb : Continuous b)
    (per : ∀ d ∈ X.Λ, ∀ x, b (x + (p:ℕ) • d) = b x)
    (he : ∀ x, ‖s.g x‖^2 ≤ Real.exp (b x)) :
    0 ≤ M.r b := by
  let b' x := b ((p:ℕ) • x)
  let l := LinearEquiv.smulOfNeZero ℝ E p.val np
  have h : (M.push l.symm.toAddEquiv).r b' = M.r b := by
    rw [M.push_r]
    refine M.r_congr (fun x => ?_)
    unfold b'
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact congrArg _ (l.apply_symm_apply x)
  rw [← h]
  refine X.mean_test _ (by unfold b'; fun_prop) ?_ ?_
  · intro x y h
    have hd := per (x-y) (by rw [X.mem,map_sub,h,sub_self]) ((p:ℕ) • y)
    rw [← smul_add,add_sub_cancel] at hd
    exact hd
  · intro n hn _
    obtain ⟨z,hz⟩ := s.grid ar (s.nonvanishing hr) n hn
    refine ⟨z,Real.one_le_exp_iff.mp ?_⟩
    rw [Real.exp_sum]
    exact hz.trans (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ _ => he _))

end Shift

private def osc (d x : E) := (χ x d ^ 2).re

private lemma osc_bound (d x : E) : |osc d x| ≤ 1 := by
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_pow,norm_χ,one_pow])

private lemma osc_mean {d : E} (hd : d ≠ 0) (M : Mean E) : M.r (osc d) = 0 := by
  obtain ⟨y,hy⟩ := χ_sq_neg_one hd
  have e : -M.r (osc d) = M.r (osc d) := by
    rw [← map_neg]
    refine Eq.trans ?_ (M.trans y _ (fun x => abs_le.mp (osc_bound d x)))
    refine M.r_congr (fun x => ?_)
    rw [Pi.neg_apply,osc,osc,χ_add_left,mul_pow,hy,mul_neg_one,Complex.neg_re]
  linarith

open Real (exp)

private def slopeK (K : ℝ) := K * exp (K*2)

private lemma exp_majorant {K t y : ℝ} (hk : 0 < K) (ht : t ∈ Icc 0 2) (hy : 0 ≤ y) :
    y ≤ exp (-K*t + (1 + slopeK K*t) * y) := by
  have h : exp (K*t) ≤ 1 + slopeK K*t := by
    have ht' := ht.1
    have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(K*t))) (Real.exp_pos (K*t)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at e
    have le : exp (K*t)*(K*t) ≤ exp (K*2)*(K*t) := by gcongr; exact ht.2
    unfold slopeK
    linarith
  rw [neg_mul, neg_add_eq_sub, Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right h hy).trans (by linarith [Real.add_one_le_exp ((1+slopeK K*t)*y)])

namespace Shift

variable {X : Base E B C} {p : Nat.Primes}
variable [FiniteDimensional ℂ E]

private lemma length (s : Shift X p) (ar : s.Arith) (hr : X.regular p)
    (M : Mean E) {d : E} (hd : d ∈ s.D) (hn : d ≠ 0)
    {K : ℝ} (hk : 0 < K) :
    K ≤ (1 + slopeK K * (1 - exp (-(‖d‖^2)))) * M.mass X.f := by
  let B := slopeK K
  let b (x) := -K*(1 - osc d x) + ((1+B) * ‖s.g x‖^2 - B*(osc d x * ‖s.g x‖^2))
  have cont : Continuous b := by
    have := s.theta.continuous
    unfold b osc χ
    fun_prop
  have per (l) (hl : l ∈ X.Λ) (x) : b (x + (p:ℕ) • l) = b x := by
    have h := s.in_mem hl
    unfold b osc
    rw [(s.period h).norm, χ_add_left, s.integral h hd, mul_one]
  have bd (x) : ‖s.g x‖^2 ≤ exp (b x) := by
    rw [show b x = -K*(1 - osc d x) + (1+B*(1-osc d x))*‖s.g x‖^2 by unfold b; ring]
    have hb := abs_le.mp (osc_bound d x)
    exact exp_majorant hk ⟨by linarith, by linarith⟩ (sq_nonneg _)
  have h := s.entropy ar hr M cont per bd
  have coeff : M.r (fun x => osc d x * ‖s.g x‖^2) = exp (-(‖d‖^2)) * M.mass s.g :=
    s.theta.coeff M d (s.period hd)
  unfold b at h
  rw [M.r_add,M.r_mul,M.r_sub,M.r_const,osc_mean hn,M.r_sub,M.r_mul,M.r_mul,
    coeff, ← Mean.mass,s.mass hr] at h
  unfold B at h
  linarith only [h]

end Shift

lemma Base.shortest (X : Base E B C) [FiniteDimensional ℂ E] :
    ∃ ε, 0 < ε ∧ ∀ (p : Nat.Primes) (s : Shift X p),
      s.Arith → X.regular p → separated s.D ε := by
  let M : Mean E := Classical.ofNonempty
  let a := M.mass X.f
  obtain ⟨K,hk⟩ := exists_gt (max 0 a)
  let F (r : ℝ) := (1 + slopeK K * (1 - Real.exp (-(r^2)))) * a
  have hc : Continuous F := by unfold F; fun_prop
  have h : F 0 < K := by simpa [F] using (le_max_right _ _).trans_lt hk
  obtain ⟨ε,he,hε⟩ := Metric.eventually_nhds_iff.mp
    ((hc.tendsto 0).eventually (eventually_lt_nhds h))
  refine ⟨ε,he,fun p s ar hr d hd hn => le_of_not_gt (fun hne => ?_)⟩
  have : F ‖d‖ < K := hε (by simpa using hne)
  exact this.not_ge (s.length ar hr M hd hn ((le_max_left _ _).trans_lt hk))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta
