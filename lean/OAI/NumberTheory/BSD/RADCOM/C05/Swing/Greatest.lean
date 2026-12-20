module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.PulseBounds

/-!
# The best degree via concentrated charges

Use the pulse where D plus the bend is the identity. By release, the sum of
the forward offsets largely dominates the degree on which we concentrate
the charge. In most of the strike range, an offset too large would challenge
trace optimality, by comparison of bent scores.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Orchard.Path.Hull
open Energy OAI.NumberTheory.HeckeWeil.AR MeasureTheory

/-! ## Splitting an integral into two edges and a middle -/

lemma integral_three {l m n h R S : ℝ} {f : ℝ → ℝ} (hlm : l ≤ m) (hmn : m ≤ n) (hnh : n ≤ h)
    (hi : IntervalIntegrable f volume l h)
    (hr : ∀ t ∈ Set.Icc l h, f t ≤ R)
    (hs : ∀ t ∈ Set.Icc m n, f t ≤ S) :
    (∫ t in l..h, f t) ≤ (m-l)*R + (n-m)*S + (h-n)*R := by
  have hlh := hlm.trans (hmn.trans hnh)
  have part {a b : ℝ} (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ h) :
      IntervalIntegrable f volume a b :=
    hi.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le hlh]; exact Set.Icc_subset_Icc ha hb)
  have i₁ := part le_rfl hlm (hmn.trans hnh)
  have i₂ := part hlm hmn hnh
  have i₃ := part (hlm.trans hmn) hnh le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (i₁.trans i₂) i₃,
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂]
  have bound {a b c : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
      (hc : ∀ t ∈ Set.Icc a b, f t ≤ c) :
      (∫ t in a..b, f t) ≤ (b-a)*c := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on (g := fun _ => c) hab hf intervalIntegrable_const hc
  exact add_le_add (add_le_add
    (bound hlm i₁ fun t ht => hr t ⟨ht.1, ht.2.trans (hmn.trans hnh)⟩)
    (bound hmn i₂ hs))
    (bound hnh i₃ fun t ht => hr t ⟨(hlm.trans hmn).trans ht.1, ht.2⟩)

/-! ## Concentrated charge and its penalty -/

variable {B : Blocks} {v : Dims B} {O : Orchard v} {P : O.Path}
variable {H : P.Hull} {N : ℝ} {x y : H.L} {d m : Form v}

def charge (hn : 0 ≤ N) (hy : H.Limits y m) : H.Prize where
  ι := Unit
  c _ := N
  b := 0
  nonneg _ := hn
  cut _ := y
  award _ := m
  limits _ := hy

lemma charge_size (hn : 0 ≤ N) (hy : H.Limits y m) : (charge hn hy).size = N := by
  change ∑ _ : Unit, N = N
  simp

lemma charge_degree (hn : 0 ≤ N) (hy : H.Limits y m) :
    (charge hn hy).degree = N • m := by
  change (∑ _ : Unit, N • m) + (0:ℝ) • P.d ⊤ = _
  simp

lemma charge_pay (hn : 0 ≤ N) (hy : H.Limits y m) (w : H.L) :
    (charge hn hy).pay w = N * len (w ⊓ y) := by
  change (∑ _ : Unit, N * len (w ⊓ y)) + 0 * len w = _
  simp

/-- Concentration penalty. The two directional penalties have coefficients
t and N−t respectively. -/
lemma penalty {L : Type*} [RankLat L] (x y w : L) (hn : 0 ≤ N)
    {t A : ℝ} (ht : t ∈ Set.Icc A (N-A)) :
    N * (len (w ⊓ y) - len (x ⊓ y)) - t * (len w - len x) ≤
      - A * dist w x + N * dist y x := by
  have h := gap_triangle w y x
  have h₁ := gap_eq w y
  have h₂ := gap_eq x y
  have h₃ := gap_sub_rev w x
  rw [dist_eq_d1, dist_eq_d1, d1_eq, d1_eq]
  obtain ⟨hl, hu⟩ := ht
  have hp := mul_le_mul_of_nonneg_right hl (gap_nonneg w x)
  have hq := mul_le_mul_of_nonneg_right hu (gap_nonneg x w)
  -- h gives w∧y ≤ len w - gap w x + gap y x.
  linear_combination N*h + N*h₁ - N*h₂ + (t-N)*h₃ + hp + hq

def LipTrace (H : P.Hull) (x : H.L) (d : Form v) (ε A : ℝ) : Prop :=
  ∀ {w e}, H.Limits w e →
    Form.dot 1 e ≤ Form.dot 1 d + ε + A * dist w x

lemma lip_trace (hO : O.Basic) (hx : H.Optimal x d) {ε : ℝ} (he : 0 < ε) :
    ∃ A > 0, LipTrace H x d ε A := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (hx.near hO (lt_add_of_pos_right _ he))
  obtain ⟨A, hA⟩ := exists_gt
    (max 0 ((Form.dot 1 O.ceiling - (Form.dot 1 d + ε)) / r))
  obtain ⟨ha, hb⟩ := max_lt_iff.mp hA
  refine ⟨A, ha, ?_⟩
  intro w e hw
  rcases lt_or_ge (dist w x) r with hd | hd
  · exact (h hd _ hw).trans (le_add_of_nonneg_right (mul_nonneg ha.le dist_nonneg))
  · apply (Form.monotone_dot zero_le_one (hw.bound hO)).trans
    rw [← sub_le_iff_le_add']
    exact ((div_lt_iff₀ hr).mp hb).le.trans (mul_le_mul_of_nonneg_left hd ha.le)

lemma score_penalty {ε A t : ℝ} (hlip : LipTrace H x d ε A)
    (hn : 0 ≤ N) (hy : H.Limits y m) (hnear : N * dist y x ≤ ε)
    (ht : t ∈ Set.Icc A (N-A))
    {w e} (hw : H.Limits w e) :
    (charge hn hy).score 1 t (w,e) + ε ≤ (charge hn hy).score 1 t (x,d) + 3 * ε := by
  simp only [Prize.score, charge_pay]
  linear_combination penalty x y w hn ht + hlip hw + hnear

noncomputable def edge (P : O.Path) (ε c A : ℝ) (d Q : Form v) : ℝ :=
  2 * (A+c) * (Q.dot O.ceiling + ε) - 2 * A * (Q.dot d + 3 * ε) + 2 * ε -
    (O.euler (residual Q) Q + c * Q.dot (P.d ⊤))

lemma big (P : O.Path) {ε : ℝ} (he : 0 < ε) (c A : ℝ) (d : Form v) :
    ∃ N > 0, 2*A ≤ N ∧ ∀ Q ∈ Set.Icc 0 1, edge P ε c A d Q ≤ N * ε := by
  have hc : Continuous (edge P ε c A d) := by unfold edge; fun_prop
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := 0) (b := 1)).bddAbove_image hc.continuousOn
  obtain ⟨N, hN⟩ := exists_gt (max 0 (max (2*A) (R/ε)))
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ he] at hN
  exact ⟨N, hN.1, hN.2.1.le, fun Q hQ => (hR ⟨Q, hQ, rfl⟩).trans hN.2.2.le⟩

/-! ## Apply the pulse -/

variable {ε A c : ℝ} {b : B} {k : Params v b}

lemma apply_pulse (hO : O.Basic) (hx : H.Limits x d)
    (hc : 0 < c) (ha : 0 < A) (hlip : LipTrace H x d ε A)
    (hn : 0 < N) (hb : 2*A ≤ N) (hk : Normal k) (he : edge P ε c A d (quad k) ≤ N * ε)
    (hy : H.Limits y m) (hnear : N * dist y x ≤ ε)
    {p : Pulse v b} (hp : p.Laws (charge hn.le hy) (residual (quad k)) (-c) (N+c) ε) :
    (quad k).dot m ≤ (quad k).dot d + 4 * ε := by
  have hlm : -c ≤ A := (neg_nonpos.mpr hc.le).trans ha.le
  have hmn : A ≤ N-A := by linarith only [hb]
  have hnh : N-A ≤ N+c := by linarith only [ha, hc]
  have middle (t) (ht : t ∈ Set.Icc A (N-A)) : p.a k t ≤ (quad k).dot d + 3 * ε := by
    obtain ⟨w⟩ := hp.trident hk.valid t ⟨hlm.trans ht.1, ht.2.trans hnh⟩
    apply w.upper hk.valid hx (mul_nonneg (by norm_num) hp.accuracy.le)
    rw [hk.residual_add]
    exact score_penalty hlip hn.le hy hnear ht w.ly
  have est := integral_three hlm hmn hnh (hp.integrable hk.valid)
    (fun _ ht => hp.ceiling hO hk.valid ht) middle
  have base := hp.integral hk.valid (hlm.trans (hmn.trans hnh))
  rw [Pulse.base, charge_degree, map_smul, smul_eq_mul] at base
  unfold edge at he
  apply le_of_mul_le_mul_left _ hn
  linear_combination base + est + he

lemma covers {K : ℝ} (hK : 0 < K) (hc : K * Form.dot (1:Form v) 1 < c) (hk : Normal k)
    (hn : 0 ≤ N) (hy : H.Limits y m) :
    Covers K (charge hn hy).toWeights (residual (quad k)) (-c) (N+c) := by
  have hc0 : 0 < c :=
    lt_of_le_of_lt (mul_nonneg hK.le (Form.dot_nonneg zero_le_one zero_le_one)) hc
  have hc' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Form.dot_le_dot hk.residual_le zero_le_one) hK.le) hc
  have hz : (charge hn hy).b = 0 := rfl
  refine ⟨?_, ?_, neg_lt_zero.mpr hc0, add_pos_of_nonneg_of_pos hn hc0⟩
  · rw [hz, zero_sub]; exact neg_lt_neg hc'
  · rw [hz, charge_size, zero_add]; exact add_lt_add_right hc' _

open Filter
open scoped Topology

public theorem best (hO : O.Basic) (hp : Pulsates H) : H.Best where
  toBasic := hO
  near := by
    intro x hx δ hd
    obtain ⟨K, hK, make⟩ := hp
    obtain ⟨c, hc⟩ := exists_gt (K * Form.dot (1:Form v) 1)
    have hc0 : 0 < c :=
      lt_of_le_of_lt (mul_nonneg hK.le (Form.dot_nonneg zero_le_one zero_le_one)) hc
    have he : 0 < δ / 64 := by positivity
    obtain ⟨A, ha, hlip⟩ := lip_trace hO (hx.optimal hO) he
    obtain ⟨N, hn, hb, hedge⟩ := big P he c A (H.degree x)
    rw [Metric.eventually_nhds_iff]
    refine ⟨_, div_pos he hn, ?_⟩
    intro y hnear m hy
    apply test_normal
    intro b k hk
    obtain ⟨p, hp⟩ := make _ _ hk.pd (covers hK hc hk hn.le hy) b _ he
    have hn' : N * dist y x ≤ δ/64 := by rw [mul_comm]; exact ((lt_div_iff₀ hn).mp hnear).le
    have h := apply_pulse hO (hx.limits hO) hc0 ha hlip hn hb hk
      (hedge _ ⟨quad_nonneg k, hk.quad_one⟩) hy hn' hp
    rw [map_add, map_smul, smul_eq_mul, hk.tr]
    exact h.trans_eq (by ring)

end OAI.NumberTheory.BSD.RADCOM.Orchard.Path.Hull
