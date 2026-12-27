module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Limit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.GoodOver

/-!
# Geometric decay summation (e.g. high bits)

Suppose at each index i we have a bit decomposition of an arrow:
the sum over a finite range of `2^j • f j`. Suppose

* each `f` is good at the budget, jointly;
* rank decays geometrically, up to a scaled-moderate factor.

Then the arrows are good, even when no bounds whatsoever are
placed on the range of bits in use.

This uses the completion property. At precision k the cut in bit number
will be order scale times k plus a scale-times-polynomial surcharge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {b : Budget I}

lemma fits_fin {n : I → ℕ} (h : ScaledModerate b.v b.T (fun i => n i)) :
    b.Fits (fun i => .of (Fin (n i))) :=
  h.congr (fun _ => congrArg _ (Fintype.card_fin _).symm)

variable {R : Type*} [Ring R]

namespace Rank

variable (r : Rank R) {X Y : Raw R}

lemma raw_nsmul (n : ℕ) (f : X ⟶ Y) : r.raw (n • f) ≤ r.raw f := by
  simpa [Preadditive.nsmul_comp] using r.raw_comp_le_right (n • 𝟙 X) f

end Rank

variable {L : Plot R} {S : I → Subring R}
  {X Y : ∀ i, RawOver (S i)}

namespace Plot.GoodOver

variable {f : ∀ i, X i ⟶ Y i}


lemma nsmul {n : I → ℕ} (hf : L.GoodOver b f)
    (hn : ScaledModerate b.v b.T (fun i => n i)) :
    L.GoodOver b (fun i => n i • f i) :=
  (sum (fits_fin hn) (fun i _ => f i) hf.src hf.tgt (hf.pull Sigma.fst)).congr fun i => by
    change ∑ _ : Fin (n i), f i = _
    simp

lemma zsmul {n : I → ℤ} (hf : L.GoodOver b f)
    (hn : ScaledModerate b.v b.T (fun i => n i)) :
    L.GoodOver b (fun i => n i • f i) := by
  have aux (z : I → ℤ) (hz : ScaledModerate b.v b.T (fun i => z i)) :
      L.GoodOver b (fun i => (z i).toNat • f i) :=
    hf.nsmul ((hz.max (.const _ _ 0)).congr fun i => by exact_mod_cast (show max (z i) 0 = ((z i).toNat : ℤ) by omega))
  refine ((aux n hn).sub (aux (fun i => -(n i)) (hn.neg.congr (by simp)))).congr fun i => ?_
  rw [← natCast_zsmul, ← natCast_zsmul (f i) (-n i).toNat, ← sub_smul]
  congr 1
  omega

end Plot.GoodOver


namespace Complete
open Filter Topology

variable {r : Rank R} (hc : Complete L r)

include hc in
/-- Closure criterion. -/
lemma goodOver (x : ∀ i, X i ⟶ Y i)
    (a : ∀ t : I × ℕ, X t.1 ⟶ Y t.1)
    (ha : L.GoodOver b.bump a)
    (hd : ∀ i j, r.raw ((a (i,j)).raw - (x i).raw) ≤
      Real.exp (-scale (b.T i) * j) / 2) :
    L.GoodOver b x := by
  have hd' (i) (j : ℕ) :
      r.raw ((a (i,j+1)).raw - (a (i,j)).raw) ≤ Real.exp (-scale (b.T i) * j) := by
    refine (r.raw_triangle _ (x i).raw _).trans ?_
    rw [r.raw_sub_comm (x i).raw]
    refine (add_le_add (hd i (j+1)) (hd i j)).trans ?_
    rw [← add_div, div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_two]
    exact add_le_add (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (by exact_mod_cast Nat.le_succ j) (neg_nonpos.mpr (scale_pos _).le))) le_rfl
  obtain ⟨y,hy,ht⟩ := hc.raw (X := fun i => (X i).raw) (Y := fun i => (Y i).raw)
    (fun t => (a t).raw) ha hd'
  have he (i) : y i = (x i).raw := by
    refine (ht i).unique (squeeze_zero (fun _ => r.raw_nonneg _) (hd i) ?_)
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (scale_pos (b.T i))))
    simpa only [mul_comm (-scale _), Real.exp_nat_mul, zero_div] using h.div_const 2
  rw [funext he] at hy
  exact hy

private lemma tail {X Y : Raw R} (f : ℕ → (X ⟶ Y))
    {c q : ℝ} (hc : 0 ≤ c) (hq : 0 < q) (hq' : q < 1)
    (h : ∀ j, r.raw (f j) ≤ c * q^j)
    (n m : ℕ) :
    r.raw ((∑ j ∈ Finset.range (min m n), f j) - ∑ j ∈ Finset.range n, f j) ≤
      (c * (1-q)⁻¹) * q^m := by
  rcases le_total n m with hn|hm
  · rw [min_eq_right hn, sub_self, r.raw_zero]
    have : 0 < 1-q := by linarith
    positivity
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [min_eq_left hm, Finset.sum_range_add, ← sub_sub, sub_self, zero_sub, r.raw_neg]
  refine (r.raw_sum_le ..).trans ((Finset.sum_le_sum (fun j _ => h (m+j))).trans ?_)
  simp_rw [pow_add, ← Finset.mul_sum]
  rw [mul_right_comm c, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← tsum_geometric_of_lt_one hq.le hq']
  exact (summable_geometric_of_lt_one hq.le hq').sum_le_tsum _ (fun _ _ => by positivity)

private lemma cut {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    {g : I → ℝ} (hg : ScaledModerate b.v b.T g) (hg' : ∀ i, 0 ≤ g i) :
    ∃ m : I × ℕ → ℕ,
      ScaledModerate b.bump.v b.bump.T (fun t => (2:ℝ)^m t) ∧
      ∀ i k, g i * q^m (i,k) ≤ Real.exp (-scale (b.T i)*k) / 2 := by
  let cmp (t : I × ℕ) := 2 * Real.exp (scale (b.T t.1) * t.2) * g t.1 + 1
  have hg'' := (hg.comp Prod.fst).mono b.le_bump.rel b.le_bump.scaleRatio
  have he : ScaledModerate b.bump.v b.bump.T cmp :=
    ((ScaledModerate.mul (.const ..) (.scaled_exp b.bump_bound.poly)).mul hg'').add (.const ..)
  have h₁ t : 1 ≤ cmp t := le_add_of_nonneg_left (mul_nonneg (by positivity) (hg' _))
  have hq1 : 1 < q⁻¹ := by rwa [one_lt_inv₀ hq]
  choose m hlo hhi using fun t => exists_nat_pow_near (h₁ t) hq1
  refine ⟨fun t => m t + 1, ?_, ?_⟩
  · obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt 2 hq1
    refine ((he.mul (.const _ _ q⁻¹)).pow k).of_le' fun t => ?_
    rw [abs_of_pos (by positivity : (0:ℝ) < 2 ^ (m t + 1))]
    refine (pow_le_pow_left₀ (by norm_num) hk.le _).trans ?_
    rw [← pow_mul, mul_comm, pow_mul, pow_succ]
    gcongr
    exact hlo t
  · intro i k
    rw [neg_mul,Real.exp_neg,le_div_iff₀ (by norm_num : (0:ℝ) < 2), ← one_div,
      le_div_iff₀ (Real.exp_pos _)]
    have h := hhi (i,k)
    have h' := (le_add_of_nonneg_right (a := 2 * Real.exp (scale (b.T i) * k) * g i)
      zero_le_one).trans h.le
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)] at h'
    convert h' using 1
    ring

include hc in
/-- Good bit sum with geometric decay and no requirement on length. -/
lemma bit_sum {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (f : ∀ i, ℕ → (X i ⟶ Y i))
    (hf : L.GoodOver (b.comp Prod.fst) (fun t : I × ℕ => f t.1 t.2))
    {c : I → ℝ} (hcost : ScaledModerate b.v b.T c)
    (hd : ∀ i j, r.raw (f i j).raw ≤ c i * q^j)
    (n : I → ℕ) :
    L.GoodOver b (fun i => ∑ j ∈ Finset.range (n i), ((2:ℕ)^j) • f i j) := by
  have hc0 i : 0 ≤ c i := by
    simpa using (r.raw_nonneg _).trans (hd i 0)
  obtain ⟨m,hm,hcut⟩ := cut hq hq' (hcost.mul (.const _ _ (1-q)⁻¹))
    (fun i => mul_nonneg (hc0 i) (inv_nonneg.mpr (sub_nonneg.mpr hq'.le)))
  let k t := min (m t) (n t.1)
  refine hc.goodOver _ (fun t => ∑ j ∈ Finset.range (k t), ((2:ℕ)^j) • f t.1 j) ?_ ?_
  · have hk : ScaledModerate b.bump.v b.bump.T (fun t => k t) :=
      hm.of_le' fun t => by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast ((min_le_left ..).trans (Nat.lt_two_pow_self (n := m t)).le)
    have hf' := hf.mono b.le_bump
    let J := (Σ t, Fin (k t))
    let φ (x : J) : I × ℕ := (x.1.1,x.2)
    have hr := hf.reindex φ (b.le_bump.comp Sigma.fst)
    have h2 : ScaledModerate (b.bump.comp Sigma.fst).v (b.bump.comp Sigma.fst).T
        (fun x : J => (((2:ℕ)^(x.2:ℕ) : ℕ) : ℝ)) :=
      (hm.comp Sigma.fst).of_le' fun x => by
        rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) (x.2.isLt.le.trans (min_le_left ..))
    exact (Plot.GoodOver.sum (fits_fin hk)
      (fun t (j : Fin (k t)) => ((2:ℕ)^(j:ℕ)) • f t.1 j)
      hf'.src hf'.tgt (hr.nsmul h2)).congr fun t =>
        Fin.sum_univ_eq_sum_range (fun j => ((2:ℕ)^j) • f t.1 j) _
  · intro i j
    have e (l : ℕ) :
        (∑ h ∈ Finset.range l, ((2:ℕ)^h) • f i h).raw =
          ∑ h ∈ Finset.range l, ((2:ℕ)^h) • (f i h).raw := by
      change (RawOver.forget _).map _ = _
      rw [Functor.map_sum]
      exact Finset.sum_congr rfl (fun _ _ => Functor.map_nsmul ..)
    rw [e,e]
    exact (tail _ (hc0 i) hq hq' (fun j => (r.raw_nsmul ..).trans (hd i j))
      _ (m (i,j))).trans (hcut i j)

end Complete
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
