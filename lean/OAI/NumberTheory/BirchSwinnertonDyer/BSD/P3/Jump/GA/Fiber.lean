module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA.Factor

/-!
# Reading on fibers

A monic polynomial of fixed positive degree. When reading on a finite
union of target balls as in `grid`, one may omit small neighborhoods
of critical values. We use this to bound the cost of recovering
the low coefficients at a target from the values over its fiber:
the derivative bounds root collisions uniformly.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA
open BSD.Common.Hodge

variable {p : Nat.Primes}

open Polynomial

variable {P : (Cp p)[X]} {d : ℕ} {a : Cp p}

/-- List a fiber of a monic polynomial. -/
lemma fiber (hP : P.Monic) (hd : P.natDegree = d) (hpos : 0 < d) (a : Cp p) :
    ∃ r : Fin d → Cp p,
      P - C a = ∏ i, (X - C (r i)) := by
  obtain ⟨r,hr⟩ := factors (P-C a) d (natDegree_sub_C.trans hd)
  have h : (P-C a).leadingCoeff = 1 := by
    rw [leadingCoeff, natDegree_sub_C, coeff_sub, ← leadingCoeff, hP, hd, coeff_C]
    simp [hpos.ne']
  exact ⟨r, by simpa [h] using hr⟩

variable {r : Fin d → Cp p}

lemma fiber_eval (hr : P - C a = ∏ i, (X - C (r i))) (z : Cp p) :
    P.eval z - a = ∏ i, (z-r i) := by
  simpa [eval_prod] using congrArg (Polynomial.eval z) hr

lemma fiber_root (hr : P - C a = ∏ i, (X - C (r i))) (i) :
    P.eval (r i) = a := by
  rw [← sub_eq_zero, fiber_eval hr]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

lemma fiber_derivative (hr : P - C a = ∏ i, (X - C (r i))) (i) :
    (derivative P).eval (r i) = ∏ j ∈ Finset.univ.erase i, (r i-r j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hr
  simpa [derivative_mul, eval_prod] using
    congrArg (fun Q => (derivative Q).eval (r i)) hr

private lemma distances {S : Finset (Fin d)} {z : Cp p} {b u : ℝ} (hb : b ≤ 0)
    (hr : ∀ i, V b (r i)) (hu : valp p (∏ i ∈ S, (z-r i)) ≤ ↑u)
    (i) (hi : i ∈ S) :
    valp p (r i-z) < ↑(max u 0 + 1 - d*b) := by
  by_contra! h
  change V _ _ at h
  have hz : V b z := by
    rw [← sub_sub_cancel (r i) z]
    exact (hr i).sub (h.mono (by
      linarith [le_max_right u 0, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) d) hb]))
  rw [← Finset.mul_prod_erase _ _ hi] at hu
  have H := WithTop.coe_le_coe.mp ((h.flip.mul (V.prod fun j _ => hz.sub (hr j))).trans hu)
  rw [Finset.sum_const, nsmul_eq_mul] at H
  have hcard : ((S.erase i).card : ℝ) ≤ d := by
    exact_mod_cast (show (S.erase i).card ≤ d by simpa using Finset.card_le_univ (S.erase i))
  linarith [mul_le_mul_of_nonpos_right hcard hb, le_max_left u 0]

/-- Uniform recovery on good fibers.
`b` is a lower valuation bound on the fiber; `u` is a depth to
avoid critical values to. -/
lemma fiber_read (p : Nat.Primes) (hpos : 0 < d) {b : ℝ} (hb : b ≤ 0) (u : ℝ) :
    ∃ cost : ℝ, ∀ P : (Cp p)[X], P.Monic → P.natDegree = d →
      ∃ B : Finset (Cp p),
      ∀ a, (∀ y ∈ B, valp p (a-y) ≤ ↑u) → (∀ z, P.eval z = a → V b z) →
      ∀ G : (Cp p)[X], G.natDegree < d →
      ∀ m, (∀ z, P.eval z = a → V m (G.eval z)) →
      ∀ j, V (m-cost) (G.coeff j) := by
  classical
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp
    ((valp_lt_top p).mpr (show (d : Cp p) ≠ 0 by exact_mod_cast hpos.ne')).ne
  let e := max u 0 + 1 - d*b
  let U := v + ((d-1 : ℕ) : ℝ)*e
  let D := max U 0 + 1 - d*b
  have hD : 0 ≤ D := by
    dsimp only [D]
    have : (d : ℝ)*b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hb
    linarith [le_max_right U 0]
  refine ⟨d*(D-b), ?_⟩
  intro P hP hd
  obtain ⟨w, hw⟩ := factors (derivative P) (d-1) (by rw [natDegree_derivative,hd])
  rw [leadingCoeff_derivative, hP, hd, one_mul] at hw
  refine ⟨Finset.univ.image (fun j => P.eval (w j)), ?_⟩
  intro a ha hlow G hG m hval j
  obtain ⟨r,hr⟩ := fiber hP hd hpos a
  have hr' : ∀ i, V b (r i) := fun i => hlow _ (fiber_root hr i)
  have der (i) : valp p ((derivative P).eval (r i)) ≤ ↑U := by
    rw [hw, eval_mul, eval_C, eval_prod, AddValuation.map_mul, ← hv]
    dsimp only [U]
    rw [WithTop.coe_add]
    refine add_le_add le_rfl ?_
    have h : ∀ k ∈ (Finset.univ : Finset (Fin (d-1))), valp p (r i-w k) ≤ ↑e := by
      intro k hk
      refine (distances hb hr' ?_ i (Finset.mem_univ _)).le
      rw [← fiber_eval hr, ← neg_sub a _, AddValuation.map_neg]
      exact ha _ (Finset.mem_image_of_mem _ hk)
    simpa using upper_prod h
  have sep (i k) (ne : i ≠ k) : valp p (r i-r k) < ↑D := by
    have H := der k
    rw [fiber_derivative hr] at H
    exact distances hb hr' H i (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩)
  obtain ⟨s,hs⟩ := factors G _ rfl
  obtain ⟨i, hi⟩ : ∃ i, ∀ k, valp p (r i-s k) ≤ ↑D := by
    by_contra! H
    choose f hf using H
    have hinj : Function.Injective f := by
      intro i j he
      by_contra ne
      have h1 : V D (r i-s (f i)) := (hf i).le
      rw [he] at h1
      exact (sep i j ne).not_ge (h1.chain (show V D (r j-s (f j)) from (hf j).le).flip)
    exact hG.not_ge (by simpa using Fintype.card_le_of_injective _ hinj)
  have hDb : 0 ≤ D-b := by linarith
  have h := coeff_from_eval hs (hr' i) (hval _ (fiber_root hr i))
    (fun _ => D-b) (fun k _ => ⟨hDb, by simpa using hi k⟩) j
  refine h.mono ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd' : (G.natDegree : ℝ) ≤ d := by exact_mod_cast hG.le
  have : b*(j : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb (by positivity)
  linarith [mul_le_mul_of_nonneg_right hd' hDb]

section Series
variable {ι : Type} (S : Finset ι) (k : ι → ℕ) (c : ι → Cp p)

/-- Univariate sum, allowing repeated exponents. -/
@[expose] def series : (Cp p)[X] := ∑ i ∈ S, C (c i) * X ^ k i

lemma coeff_series (j) : (series S k c).coeff j = ∑ i ∈ S with k i = j, c i := by
  simp [series, coeff_C_mul, coeff_X_pow, Finset.sum_filter, eq_comm]

lemma eval_series (x) : (series S k c).eval x = ∑ i ∈ S, c i*x^(k i) := by
  simp [series, eval_finsetSum]

lemma degree_series {N : ℝ} (hN : 0 ≤ N) (h : ∀ i ∈ S, (k i : ℝ) ≤ N) :
    ((series S k c).natDegree : ℝ) ≤ N := by
  by_contra! hi
  have : series S k c = 0 := by
    rw [← leadingCoeff_eq_zero, leadingCoeff, coeff_series]
    apply Finset.sum_eq_zero
    intro i hi'
    obtain ⟨hi',e⟩ := Finset.mem_filter.mp hi'
    exact (hi.not_ge (e ▸ h i hi')).elim
  simp [this, hN.not_gt] at hi

end Series

variable {w t ε : ℝ}

/-- Membership in the union of target balls. -/
@[expose] def Grid.ok (g : Grid p w t ε) (a : Cp p) : Prop := ∃ c ∈ g.S, V t (a-c)

lemma Grid.bound (g : Grid p w t ε) (ht : w ≤ t) (ha : g.ok a) : V w a := by
  obtain ⟨c,hc,h⟩ := ha
  simpa using (h.mono ht).add (g.center _ hc)

/-- Recover a univariate triangular coefficient up to constant loss plus
ε loss per degree. The grid is in the target. -/
lemma Grid.recover (hpos : 0 < d) (g : Grid p (w*d) t ε) (hε : 0 ≤ ε)
    {b : ℝ} (hb : b ≤ 0) :
    ∃ cost, ∀ P : (Cp p)[X], P.Monic → P.natDegree = d →
    (∀ z, g.ok (P.eval z) → V b z) →
    ∀ {ι : Type} (S : Finset ι) (k : ι → ℕ) (c : ι → Cp p)
      (m N : ℝ), 0 ≤ N → (∀ i ∈ S, (k i : ℝ) ≤ N) →
    (∀ z, g.ok (P.eval z) → V m (∑ i ∈ S, c i * (P.eval z ^ (k i / d) * z ^ (k i % d)))) →
    ∀ j : ℕ, V (m - (w*j + cost + ε*N)) (∑ i ∈ S with k i = j, c i) := by
  obtain ⟨cost,H⟩ := fiber_read p hpos hb (t+1)
  refine ⟨cost + |w| * d, ?_⟩
  intro P hP hd hlow ι S k c m N hN hk he j
  obtain ⟨B,H⟩ := H P hP hd
  let f := series (S.filter fun i => k i % d = j % d) (fun i => k i / d) c
  have hf : (f.natDegree : ℝ) ≤ N := by
    refine degree_series _ _ _ hN ?_
    intro i hi
    exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (hk i (Finset.mem_filter.mp hi).1)
  have hval : ∀ a, g.ok a → (∀ y ∈ B, valp p (a-y) ≤ ↑(t+1)) →
      V (m-cost) (f.eval a) := by
    intro a ha hgood
    let G := series S (fun i => k i % d) (fun i => c i * a ^ (k i / d))
    have hG : G.natDegree < d := by
      suffices (G.natDegree : ℝ) ≤ ((d-1 : ℕ) : ℝ) by
        have : G.natDegree ≤ d-1 := by exact_mod_cast this
        omega
      exact degree_series _ _ _ (by positivity) fun i _ =>
        Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Nat.mod_lt _ hpos))
    rw [show f.eval a = G.coeff (j%d) by simp [G,f,coeff_series,eval_series]]
    refine H a hgood (fun z hz => hlow z (hz.symm ▸ ha)) G hG m ?_ _
    intro z hz
    simpa [G, eval_series, hz, mul_assoc] using he z (hz.symm ▸ ha)
  have h := g.test f _ B hval (j/d)
  have e : f.coeff (j/d) = ∑ i ∈ S with k i = j, c i := by
    unfold f
    rw [coeff_series, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) (fun _ _ => rfl)
    rw [and_comm, Nat.div_mod_unique hpos, Nat.mod_add_div]
    simp [Nat.mod_lt j hpos, eq_comm]
  rw [e] at h
  refine h.mono ?_
  have hj : (((j%d : ℕ) : ℝ) + d * ((j/d : ℕ) : ℝ)) = j := by
    exact_mod_cast Nat.mod_add_div _ _
  have : -w * ((j%d : ℕ) : ℝ) ≤ |w| * d := by
    gcongr
    · exact neg_le_abs w
    · exact (Nat.mod_lt _ hpos).le
  linarith [congrArg (w * ·) hj, mul_le_mul_of_nonneg_left hf hε]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA
