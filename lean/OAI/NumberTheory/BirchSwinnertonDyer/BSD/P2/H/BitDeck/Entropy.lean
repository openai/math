module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BitDeck.Shear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance

/-!
# Distance and conditional entropy (P7)

Apply the refinements construction to independent copies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BitDeck
open Obs Real Score Filter
open scoped Topology

variable {A : Arith} (D : BitDeck A)
variable {α : Type} [FinAlphabet α]

private def cost (o p : Obs α) (a b : ℝ) :=
  ((D.read o).scale a).d₂ ((D.read p).scale b)

private def leg (a b H R : ℝ) :=
  √(a ^ 2 * H + b ^ 2 * R - 2 * (a * b * H))

private lemma cost_eq (o p : Obs α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    D.cost o p a b =
      √(a ^ 2 * o.entropy + b ^ 2 * p.entropy - 2 * (a * b * (D.read o).inner (D.read p))) := by
  rw [cost, ← sqrt_sq (d₂_nonneg ..), d₂_sq_inner ((D.read_l2 _).scale a) ((D.read_l2 _).scale b),
    inner_scale_sq _ ha, inner_scale_sq _ hb, inner_read_self, inner_read_self,
    scale_inner _ _ ha, inner_scale _ _ hb]
  congr 1; ring

private lemma leg_bound (o u : Obs α) (h : Finer u o)
    {a b l H R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l)
    (ho : o.entropy = l * H) (hu : u.entropy ≤ l * R) :
    D.cost o u a b ≤ √l * leg a b H R := by
  rw [cost_eq _ _ _ ha hb, inner_finer D h, ho, leg, ← sqrt_mul hl]
  apply sqrt_le_sqrt
  linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg b)]

private lemma detour (o p u v : Obs α)
    (hu : Finer u o) (hv : Finer v p)
    {a b c l H H' R M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hl : 0 ≤ l)
    (eo : o.entropy = l * H) (ep : p.entropy = l * H')
    (eu : u.entropy ≤ l * R) (ev : v.entropy ≤ l * R)
    (hm : (D.read u).d₂ (D.read v) ≤ M) :
    D.cost o p a b ≤ √l * (leg a c H R + leg b c H' R) + c * M := by
  have O := (D.read_l2 o).scale a
  have P := (D.read_l2 p).scale b
  have U := (D.read_l2 u).scale c
  have V := (D.read_l2 v).scale c
  rw [mul_add, add_assoc, add_comm (_ * leg b c H' R)]
  apply (d₂_triangle O U P).trans
  refine add_le_add (leg_bound D o u hu ha hc hl eo eu) ((d₂_triangle U V P).trans ?_)
  rw [d₂_scale (D.read_l2 _) (D.read_l2 _) hc, d₂_comm ((D.read v).scale c)]
  exact add_le_add (mul_le_mul_of_nonneg_left hm hc) (leg_bound D p v hv hb hc hl ep ev)

variable [Fintype α] {q i j : ℕ}

private lemma copies (o p : Obs α) (ho : o.Digits q i) (hp : p.Digits q j)
    (r t : ℝ) (B : ℕ) (hB : 0 < B) (l : ℕ) :
    ∃ (X : Type) (_ : FinAlphabet X) (_ : Fintype X) (O P : Obs X), B ∣ Nat.card X ∧
      O.Digits q (l * i) ∧ P.Digits q (l * j) ∧
      O.chernoff P (l * r) t = (o.chernoff p r t) ^ l ∧
      (D.read O).inner (D.read P) = l * (D.read o).inner (D.read p) := by
  induction l with
  | zero =>
    have : FinAlphabet (Fin B) := ⟨by simpa using hB⟩
    exact ⟨Fin B, inferInstance, inferInstance, blank, blank, by simp,
      by simpa using digits_blank _, by simpa using digits_blank _, by simp [chernoff_blank], by simp⟩
  | succ l ih =>
    obtain ⟨X, _, _, O, P, h, u, v, e, f⟩ := ih
    rw [Nat.succ_mul, Nat.succ_mul]
    refine ⟨X × α, inferInstance, inferInstance, O.prod o, P.prod p,
      by rw [Nat.card_prod]; exact dvd_mul_of_dvd_left h _, u.prod ho, v.prod hp, ?_, ?_⟩
    · rw [Nat.cast_succ, add_mul, one_mul, chernoff_prod, e, pow_succ]
    · rw [inner_prod, f, Nat.cast_succ, add_mul, one_mul]

private lemma finite_estimate (hq : 1 < q)
    (o p : Obs α) (ho : o.Digits q i) (hp : p.Digits q j)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (l m n : ℕ) (r R t : ℝ) (hr : o.joint p ≤ r)
    (hm : l * r ≤ (m * n : ℕ) * log q) (hM : (m * n : ℕ) * log q ≤ l * R)
    (ht : t ∈ Set.Ioc 0 1) (hs : (o.chernoff p r t) ^ l * ((q : ℝ) ^ n) ^ 2 ≤ 1) :
    √l * D.cost o p a b ≤
      √l * (leg a c o.entropy R + leg b c p.entropy R) + c * (m * (8 * √(log q))) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨X, _, _, O, P, B, u, v, e, f⟩ := copies D o p ho hp r t (q ^ (m * n)) (by positivity) l
  have eo : O.entropy = l * o.entropy := by rw [u.entropy, ho.entropy, Nat.cast_mul, mul_assoc]
  have ep : P.entropy = l * p.entropy := by rw [v.entropy, hp.entropy, Nat.cast_mul, mul_assoc]
  have dv (w : Obs X) (z : ℕ) (h : w.Digits q z) (hw : w.entropy ≤ l * r) :
      Nat.card w.Output ∣ q ^ (m * n) := by
    rw [(digits_iff ..).mp h]
    rw [h.entropy] at hw
    apply pow_dvd_pow
    exact_mod_cast le_of_mul_le_mul_right (hw.trans hm)
      (log_pos (by exact_mod_cast hq))
  have hlo : o.entropy ≤ r := (p.le_joint o).trans ((joint_comm ..).le.trans hr)
  have hlp : p.entropy ≤ r := (o.le_joint p).trans hr
  obtain ⟨U, V, hU, hV, eU, eV, fee⟩ := exists_refinements D q O P m n
    (dv _ _ u (by rw [eo]; gcongr))
    (dv _ _ v (by rw [ep]; gcongr)) B (l * r) t hm ht (by rw [e]; exact hs)
  have hl : 0 ≤ (l : ℝ) := by positivity
  apply le_trans _ (detour D O P U V hU hV ha hb hc hl eo ep (eU.le.trans hM) (eV.le.trans hM) fee)
  apply le_of_eq
  rw [cost_eq _ _ _ ha hb, cost_eq _ _ _ ha hb, eo, ep, f, ← sqrt_mul hl]
  congr 1; ring

private lemma rates {r R Q s : ℝ} (h : r < R) (hr : 0 ≤ r)
    (hq : 1 < Q) (hs : 0 ≤ s) (hs' : s < 1) :
    ∃ k m : ℕ, 0 < k ∧ k * r ≤ m * log Q ∧ m * log Q ≤ k * R ∧
      s ^ k * Q ^ 2 ≤ 1 := by
  have a : ∀ᶠ k : ℕ in atTop, log Q ≤ k * (R-r) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr h)).eventually (eventually_ge_atTop _)
  have b : ∀ᶠ k : ℕ in atTop, s ^ k * Q ^ 2 ≤ 1 := by
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one hs hs').mul_const (Q ^ 2)).eventually
      (ge_mem_nhds (by simp : 0 * Q ^ 2 < 1))
  obtain ⟨k, ha, hb, hk⟩ := (a.and (b.and (eventually_gt_atTop 0))).exists
  have hQ := log_pos hq
  let m := ⌈k * r/log Q⌉₊
  refine ⟨k, m, hk, (div_le_iff₀ hQ).mp (Nat.le_ceil _), ?_, hb⟩
  have : (m : ℝ)-1 < k * r/log Q := sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
  linarith [(lt_div_iff₀ hQ).mp this]

private lemma amplify {k : ℕ} (hk : 0 < k) (z : ℝ) {x y : ℝ}
    (h : ∀ n : ℕ, √(k * n : ℕ) * x ≤ √(k * n : ℕ) * y + z) :
    x ≤ y := by
  by_contra! hy
  have hh : Tendsto (fun n : ℕ => √(k * n : ℕ) * (x-y)) atTop atTop := by
    push_cast
    exact (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by exact_mod_cast hk))).atTop_mul_const (sub_pos.mpr hy)
  obtain ⟨n, hn⟩ := (hh.eventually (eventually_gt_atTop z)).exists
  linarith [h n]

private lemma estimate (hq : 1 < q)
    (o p : Obs α) (ho : o.Digits q i) (hp : p.Digits q j)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (L : ℝ) (hL : o.joint p ≤ L) :
    D.cost o p a b ≤ leg a c o.entropy L + leg b c p.entropy L := by
  let f R := leg a c o.entropy R + leg b c p.entropy R
  have hf : Continuous f := by unfold f leg; fun_prop
  apply ge_of_tendsto (show Tendsto f (𝓝[>] L) (𝓝 (f L)) from hf.continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin] with R (hR : L < R)
  obtain ⟨r, hr, h⟩ := exists_between (hL.trans_lt hR)
  obtain ⟨t, ht, hs'⟩ := exists_chernoff o p hr
  have hs := chernoff_nonneg o p r t
  obtain ⟨k, m, hk, hm, hM, hk'⟩ := rates h
    ((p.entropy_nonneg.trans (o.le_joint p)).trans hr.le)
    (show (1 : ℝ) < q by exact_mod_cast hq) hs hs'
  apply amplify hk (c * (m * (8 * √(log q))))
  intro n
  refine finite_estimate D hq o p ho hp ha hb hc (k * n) m n r R t hr.le ?_ ?_ ht ?_
  · push_cast
    linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) n)]
  · push_cast
    linarith [mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (α := ℝ) n)]
  · rw [pow_mul, ← pow_mul (q : ℝ), mul_comm n, pow_mul, ← mul_pow]
    exact pow_le_one₀ (by positivity) hk'

variable {o p : Obs α}

theorem entropy_distance (hq : 1 < q) (ho : o.Digits q i) (hp : p.Digits q j) :
    (D.read o).d₂ (D.read p) ≤
      √(o.joint p - o.entropy) + √(o.joint p - p.entropy) := by
  have simple (H L) : leg 1 1 H L = √(L-H) := by unfold leg; congr 1; ring
  simpa [simple, cost] using estimate D hq o p ho hp
    zero_le_one zero_le_one zero_le_one _ le_rfl

private lemma invleg {H L : ℝ} (h : 0 < H) (hl : 0 < L) :
    leg H⁻¹ L⁻¹ H L = √(H⁻¹ - L⁻¹) := by
  unfold leg
  congr 1
  field_simp
  ring

/-- Divide by variance. Pairing lower bound (before rationalization),
as in P7 covariance proof; take `L` joint entropy or larger. -/
theorem pairing_lower (hq : 1 < q) (ho : o.Digits q i) (hp : p.Digits q j)
    (h : 0 < o.entropy) (k : 0 < p.entropy) {L} (hl : o.joint p ≤ L) :
    L⁻¹ - √(o.entropy⁻¹ - L⁻¹)*√(p.entropy⁻¹ - L⁻¹) ≤
      o.entropy⁻¹ * p.entropy⁻¹ * (D.read o).inner (D.read p) := by
  have ko := (p.le_joint o).trans ((joint_comm ..).le.trans hl)
  have kp := (o.le_joint p).trans hl
  have kl := h.trans_le ko
  have w := estimate D hq o p ho hp (inv_nonneg.mpr h.le)
    (inv_nonneg.mpr k.le) (inv_nonneg.mpr kl.le) L hl
  have sq {x : ℝ} (hx : 0 < x) : x⁻¹ ^ 2 * x = x⁻¹ := by rw [pow_two, inv_mul_cancel_right₀ hx.ne']
  rw [cost_eq _ _ _ (by positivity) (by positivity), invleg h kl, invleg k kl, sq h, sq k] at w
  have w := (sqrt_le_iff.mp w).2
  rw [add_sq, sq_sqrt (sub_nonneg.mpr (inv_anti₀ h ko)),
    sq_sqrt (sub_nonneg.mpr (inv_anti₀ k kp))] at w
  linarith

private lemma independent_rate {H K : ℝ} (h : 0 < H) (k : 0 < K) :
    √(H⁻¹ - (H + K)⁻¹) * √(K⁻¹ - (H + K)⁻¹) = (H + K)⁻¹ := by
  rw [← sqrt_mul (sub_nonneg.mpr (inv_anti₀ h (by linarith)))]
  conv_rhs => rw [← sqrt_sq (by positivity : 0 ≤ (H + K)⁻¹)]
  congr 1; field_simp; ring

omit [Fintype α] in
private lemma read_zero (h : 0 = o.entropy) : D.read o = 0 :=
  eq_of_inner (D.read_l2 _) L2.zero (by simp [← h])

omit [Fintype α] in
theorem pairing_nonneg (hq : 1 < q) (ho : o.Digits q i) (hp : p.Digits q j) :
    0 ≤ (D.read o).inner (D.read p) := by
  rcases o.entropy_nonneg.eq_or_lt with h | h
  · simp [D.read_zero h]
  rcases p.entropy_nonneg.eq_or_lt with k | k
  · simp [D.read_zero k]
  have : Finite α := FinAlphabet.finite
  let := Fintype.ofFinite α
  have w := D.pairing_lower hq ho hp h k (joint_le ..)
  rw [independent_rate h k, sub_self] at w
  exact nonneg_of_mul_nonneg_right w (by positivity)

omit [Fintype α]

variable {l : ℕ}

private lemma complement (hq : 1 < q) (ha : Nat.card α = q ^ l) (hp : p.Digits q j) :
    ∃ w : Obs α, w.Digits q (l-j) ∧ D.read p + D.read w = D.read full := by
  obtain ⟨U, V, _, _, e, rfl⟩ := p.exists_split
  have hu := ((digits_full (pow_one (Nat.card U)).symm).fst).comap e
  rw [digits_iff, pow_one] at hu
  rw [digits_iff, hu] at hp
  rw [Nat.card_congr e, Nat.card_prod, hp] at ha
  have hj : j ≤ l :=
    (Nat.pow_le_pow_iff_right hq).mp (by rw [← ha]; exact Nat.le_mul_of_pos_right _ (FinAlphabet.card_pos V))
  have hv : Nat.card V = q ^ (l-j) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q ^ j from pow_pos (by omega) _)
    rw [ha, ← pow_add, Nat.add_sub_of_le hj]
  have d := ((digits_blank q).prod (digits_full hv)).comap e
  rw [zero_add] at d
  refine ⟨_, d, ?_⟩
  rw [read_comap, read_comap, ← slideIso_add, ← prod_blank, read_prod, read_prod,
    ← slideIso_add, ← boxtimes_add_add, read_blank, read_blank, add_zero, zero_add, ← read_full_prod, move_full]

/-- Preliminary upper bound from P7. -/
theorem pairing_upper (hq : 1 < q) (ha : Nat.card α = q ^ l)
    (ho : o.Digits q i) (hp : p.Digits q j) :
    (D.read o).inner (D.read p) ≤ o.entropy := by
  obtain ⟨w, d, e⟩ := D.complement hq ha hp
  have h := inner_add (D.read_l2 o) (D.read_l2 p) (D.read_l2 w)
  rw [e, inner_full] at h
  exact (le_add_of_nonneg_right (D.pairing_nonneg hq ho d)).trans h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BitDeck
