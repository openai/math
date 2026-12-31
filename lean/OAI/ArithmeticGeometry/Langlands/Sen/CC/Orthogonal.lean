module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Stage

/-!
# Gauss orthogonality across levels

We prove exact max estimates by varying the radius a little to avoid
ties. This works even on circles: first treat Laurent polynomials, which
can be formed on a slightly bigger annulus, then pass to limits.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open Filter Topology FF FF.B

private lemma no_tie {q : ℝ → ℝ} (hq : ∀ r, 0 < q r) (hi : Function.Injective q)
    (a b : ℝ) {k l : ℤ} (h : k ≠ l) (s : ℝ) :
    ∀ᶠ r in 𝓝[<] s, 0 < a * q r ^ k → a * q r ^ k ≠ b * q r ^ l := by
  by_cases ha : a = 0
  · simp [ha]
  let f r := q r ^ (k-l)
  have hf : Function.Injective f := fun r t e ↦
    hi ((zpow_left_inj₀ (hq r).le (hq t).le (sub_ne_zero.mpr h)).mp e)
  have he : ∀ᶠ r in 𝓝[<] s, f r ≠ b / a :=
    (hf.tendsto_cofinite.mono_left ((nhdsLT_le_nhdsNE s).trans (nhdsNE_le_cofinite s))).eventually
      (eventually_cofinite_ne _)
  filter_upwards [he] with r hr
  intro _ e
  apply hr
  have qne := (hq r).ne'
  rw [show f r = _ from zpow_sub₀ qne k l, div_eq_div_iff (zpow_ne_zero _ qne) ha, mul_comm]
  exact e

variable [Theory] {p : ℕ} [hp : Fact p.Prime] {I : Region} {ι : Type*} {s : ℝ}

private lemma orth {t : Finset ι} (x : ι → A p I)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → 0 < gauss s (x i) → gauss s (x i) ≠ gauss s (x j))
    {i} (hi : i ∈ t) :
    gauss s (x i) ≤ gauss s (∑ j ∈ t, x j) := by
  classical
  by_contra! he
  obtain ⟨k, hk, hm⟩ := t.exists_max_image (fun j ↦ gauss s (x j)) ⟨_, hi⟩
  have hlt := he.trans_le (hm i hi)
  have hpos : 0 < gauss s (x k) := (gauss_nonneg ..).trans_lt hlt
  apply hlt.ne
  apply gauss_eq_of_sub_lt
  rw [← Finset.sum_erase_add _ _ hk, add_sub_cancel_right]
  refine Finset.sum_induction x (fun y ↦ gauss s y < gauss s (x k))
    (fun _ _ ha hb ↦ (gauss_add ..).trans_lt (max_lt ha hb))
    ((gauss_zero _).trans_lt hpos) ?_
  intro j hj
  obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
  exact (hm j hj).lt_of_ne (h k hk j hj hne.symm hpos).symm

variable [Estimates] [Good I] {n : ℕ}

namespace High

lemma mixed (h : High p I n) (hs : s ∈ I)
    (t : Finset ι) (j : ι → ℕ) (k : ι → ℤ) (c : ι → ℚ_[p])
    (hi : Function.Injective (fun u ↦ (j u : ℤ) + p * k u))
    {i} (hit : i ∈ t) :
    gauss s (c i • (T p I (n+1) ^ j i * h.mon (k i))) ≤
      gauss s (∑ u ∈ t, c u • (T p I (n+1) ^ j u * h.mon (k u))) := by
  obtain ⟨a, ha, b, hb, hh⟩ := bounds I
  have ha0 := I.pos ha
  have ha2 := half_lt_self ha0
  let J := Region.Icc (a/2) b (by positivity) (ha2.le.trans (hh b hb).1)
  have le : I ≤ J := ⟨fun _ hr ↦ ⟨ha2.le.trans (hh _ hr).1, (hh _ hr).2⟩, vac I⟩
  have hj : High p J n := fun r hr ↦
    (h b hb).trans_le ((q_anti p n).antitone hr.2)
  let x u := c u • (T p J (n+1) ^ j u * hj.mon (k u))
  suffices he : gauss s (x i) ≤ gauss s (∑ u ∈ t, x u) by
    have er (z : A p J) : gauss s (res p _ le z) = gauss s z := gauss_res hs z
    rw [← er (x i), ← er (∑ u ∈ t, x u), map_sum] at he
    simpa only [x, map_smul, map_mul, map_pow, res_T, res_mon] using he
  let d u := (j u : ℤ) + p * k u
  have hx {r : ℝ} (hr : r ∈ J) (u) :
      gauss r (x u) = ‖c u‖ * q p (n+1) r ^ d u := by
    unfold x d
    rw [gauss_smul, gauss_mul, gauss_pow, hj.succ.gauss_T hr, gauss_mon _ hr,
      zpow_add₀ (q_pos ..).ne', zpow_natCast, zpow_mul, zpow_natCast, q_succ]
  have hjn : ∀ᶠ r in 𝓝[<] s, r ∈ J := by
    filter_upwards [Ioo_mem_nhdsLT (ha2.trans_le (hh s hs).1)] with r hr
    exact ⟨hr.1.le, hr.2.le.trans (hh s hs).2⟩
  have ct (y : A p J) : Tendsto (fun r ↦ gauss r y) (𝓝[<] s) (𝓝 (gauss s y)) :=
    (continuousOn_gauss y s (le.1 hs)).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hjn))
  refine le_of_tendsto_of_tendsto (ct _) (ct _) ?_
  have pair : ∀ᶠ r in 𝓝[<] s, ∀ u ∈ t, ∀ v ∈ t, u ≠ v →
      0 < gauss r (x u) → gauss r (x u) ≠ gauss r (x v) := by
    simp only [eventually_all_finset]
    intro u _ v _
    by_cases he : u = v
    · simp [he]
    filter_upwards [hjn, no_tie (q_pos p (n+1)) (q_anti p _).injective
      ‖c u‖ ‖c v‖ (show d u ≠ d v from hi.ne he) s] with r hr hne
    rw [hx hr, hx hr]
    exact fun _ ↦ hne
  exact pair.mono (fun _ hp ↦ orth _ hp hit)

lemma pure_bound (h : High p I n) (hs : s ∈ I)
    (t : Finset ℤ) (c : ℤ → ℚ_[p]) {i} (hi : i ∈ t) :
    gauss s (c i • h.mon i) ≤ gauss s (∑ k ∈ t, c k • h.mon k) := by
  have pinj : Function.Injective (fun u : ℤ ↦ ((0 : ℕ) : ℤ) + p * u) :=
    fun _ _ e ↦ mul_left_cancel₀ (NeZero.ne (p : ℤ)) (add_left_cancel e)
  simpa using h.mixed hs t (fun _ ↦ 0) id c pinj hi

lemma across (h : High p I n) (hs : s ∈ I)
    (c : Fin p → A p I) (hc : ∀ i, c i ∈ stage p I n) (i : Fin p) :
    gauss s (T p I (n+1) ^ (i : ℕ) * c i) ≤
      gauss s (∑ j : Fin p, T p I (n+1) ^ (j : ℕ) * c j) := by
  let L := {x | ∃ a : ℤ →₀ ℚ_[p], ∑ k ∈ a.support, a k • h.mon k = x}
  have hcl : c ∈ closure (Set.univ.pi fun _ ↦ L) := by
    rw [closure_pi_set]
    exact fun j _ ↦ h.dense_mon (hc j)
  let w (j : Fin p) (b : Fin p → A p I) := T p I (n+1) ^ (j : ℕ) * b j
  have cw (j) : Continuous (w j) := continuous_const.mul (continuous_apply _)
  have closed : IsClosed {b | gauss s (w i b) ≤ gauss s (∑ j, w j b)} :=
    isClosed_le ((continuous_gauss s).comp (cw i))
      ((continuous_gauss s).comp (continuous_finsetSum _ fun j _ ↦ cw j))
  refine closure_minimal ?_ closed hcl
  intro b hb
  choose a ha using fun j ↦ hb j trivial
  change gauss s (w i b) ≤ _
  have he (j) : w j b = ∑ k ∈ (a j).support, a j k • (T p I (n+1) ^ (j : ℕ) * h.mon k) := by
    unfold w
    rw [← ha j, Finset.mul_sum]
    simp only [mul_smul_comm]
  simp only [he]
  rw [Finset.sum_sigma']
  refine gauss_sum_le (gauss_nonneg ..) fun k hk ↦ ?_
  refine h.mixed (ι := Σ _ : Fin p, ℤ) hs _ (fun j ↦ j.fst) Sigma.snd (fun j ↦ a j.fst j.snd) ?_
    (i := ⟨i, k⟩) (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hk⟩)
  rintro ⟨j, l⟩ ⟨j', l'⟩ e
  change (j.val : ℤ) + p*l = j'.val + p*l' at e
  have em (i : Fin p) : (i.val : ℤ) % p = i.val :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have e' := congrArg (· % (p : ℤ)) e
  rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, em, em] at e'
  have : j = j' := Fin.ext (by omega)
  subst j'
  have : l = l' := mul_left_cancel₀ (NeZero.ne (p : ℤ)) (add_left_cancel e)
  subst l'
  rfl

lemma Y_recovery (h : High p I n) {b : ℝ} (hb : ∀ s ∈ I, s ≤ b)
    (c : Fin p → A p I) (hc : ∀ i, c i ∈ stage p I n) (i : Fin p) :
    ‖c i‖ ≤ (q p n b)⁻¹ * ‖∑ j : Fin p, Y p I (n+1) ^ (j : ℕ) * c j‖ := by
  let T' := T p I (n+1)
  let Y' := Y p I (n+1)
  let x := ∑ j : Fin p, Y' ^ (j : ℕ) * c j
  let d (i : Fin p) := ∑ j : Fin p, ((j : ℕ).choose i : A p I) * c j
  have hd (i) : d i ∈ stage p I n :=
    (stage ..).sum_mem fun j _ ↦ (stage ..).mul_mem ((stage ..).natCast_mem _) (hc j)
  have he : x = ∑ i : Fin p, T' ^ (i : ℕ) * d i := by
    simp only [d, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    have ep : Y' = T' + 1 := (one_add_T ..).symm.trans (add_comm ..)
    rw [ep, add_pow]
    simp only [one_pow, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ T' ^ k * ((j : ℕ).choose k : A p I))]
    rw [Finset.sum_subset (Finset.range_mono j.isLt)]
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero]
  have dn (i : Fin p) : ‖d i‖ ≤ (q p n b)⁻¹ * ‖x‖ := by
    refine (norm_le_iff ..).mpr fun s hs ↦ ?_
    have hle : q p n b ≤ q p (n+1) s ^ (i : ℕ) := by
      refine ((q_anti p n).antitone (hb s hs)).trans ?_
      rw [← q_succ]
      exact pow_le_pow_of_le_one (q_pos ..).le (q_lt p _ (I.pos hs)).le i.isLt.le
    have ha := h.across hs d hd i
    rw [gauss_mul, gauss_pow, h.succ.gauss_T hs, ← he] at ha
    rw [← div_eq_inv_mul, le_div_iff₀' (q_pos ..)]
    exact (mul_le_mul_of_nonneg_right hle (gauss_nonneg ..)).trans
      (ha.trans (gauss_le_norm _ hs))
  have r0 : 0 ≤ (q p n b)⁻¹ * ‖x‖ :=
    mul_nonneg (inv_nonneg.mpr (q_pos ..).le) (norm_nonneg _)
  change ‖c i‖ ≤ (q p n b)⁻¹ * ‖x‖
  have wf : WellFounded ((· > ·) : Fin p → Fin p → Prop) := wellFounded_gt
  induction i using wf.induction with
  | h i ih =>
    have e : c i = d i - ∑ j ∈ Finset.univ.erase i, ((j : ℕ).choose i : A p I) * c j := by
      unfold d
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_left]
      simp
    rw [e]
    refine sub_le (dn i) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0 ?_)
    intro j hj
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h | h
    · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, norm_zero]
      exact r0
    · refine (norm_mul_le ..).trans (le_trans ?_ (ih j h))
      exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..)

end High

end OAI.ArithmeticGeometry.Langlands.Sen.CC
