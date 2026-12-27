module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Variation

/-!
The jet calculation, through bounds on primitive variation.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule

open Common Common.Hodge Finset

/-! ## Logarithm jets -/

variable (p : Nat.Primes) (t : ℕ)

/-- Cyclotomic ratio with Teich denominator. -/
private def ratio (N : ℕ) (ζ : Ω) (a : ℚ_[p]) : J p t :=
  (1 - emb p t ζ * ex t N a) * Ring.inverse (den p t ζ)

/-- Negative logarithm in the jet ring. -/
private def F (N : ℕ) (ζ : Ω) (a : ℚ_[p]) : J p t :=
  - logJet (t+1) (ratio p t N ζ a)

private lemma exists_coeff (N : ℕ) (ζ : Ω) :
    ∃ c : ℕ → J p t, ∀ a : ℚ_[p], ∑ i ∈ range (t+1), a^i • c i = F p t N ζ a := by
  obtain ⟨c,h⟩ := expand_term (ration p t) (nil (θ_scale N)) (emb p t ζ)
    (Ring.inverse (den p t ζ))
  exact ⟨c, fun a => by
    simp only [F, ratio, ex_eq, Algebra.smul_def, map_pow]
    exact h _⟩

/-- Coefficients through degree t. -/
def coeff (N : ℕ) (ζ : Ω) : ℕ → J p t :=
  (exists_coeff p t N ζ).choose

private lemma sum_coeff (N : ℕ) (ζ : Ω) (a : ℚ_[p]) :
    ∑ i ∈ range (t+1), a^i • coeff p t N ζ i = F p t N ζ a :=
  (exists_coeff p t N ζ).choose_spec a

variable {p t}

private lemma ext (c d : ℕ → J p t)
    (h : ∀ a : ℚ_[p], ∑ i ∈ range (t+1), a^i • c i = ∑ i ∈ range (t+1), a^i • d i)
    {i} (hi : i ≤ t) : c i = d i := by
  refine coeff_ext (nat_u p t) c d (fun a => ?_) hi
  simpa only [Algebra.smul_def, map_pow, map_natCast] using h (a : ℚ_[p])

variable (t) {ζ : Ω}

private lemma den_ratio (h : Good ζ) (N : ℕ) (a : ℚ_[p]) :
    den p t ζ * ratio p t N ζ a = 1 - emb p t ζ * ex t N a := by
  rw [ratio, mul_left_comm, Ring.mul_inverse_cancel _ (den_unit h), mul_one]

private lemma θ_ratio (h : Good ζ) (N : ℕ) (a : ℚ_[p]) :
    Jet.θ (ratio p t N ζ a) = 1 := by
  apply mul_left_cancel₀ (ne_θ_den (p := p) (t := t) h)
  rw [← map_mul, den_ratio t h, map_sub, map_one, map_mul, θ_emb, θ_ex, mul_one, mul_one,
    θ_den h]

private lemma prod_ratio (h : Good ζ) (N : ℕ) (a : ℚ_[p]) :
    ∏ ξ ∈ kids p ζ, ratio p t (N * p.val) ξ a = ratio p t N ζ a := by
  apply (den_unit (p := p) (t := t) h).mul_left_cancel
  rw [den_ratio t h, ← ex_next N, ← prod_kids p _ h.ne_zero,
    ← prod_den h, ← prod_mul_distrib]
  exact prod_congr rfl fun ξ hξ => den_ratio t (h.kid p hξ) _ _

private lemma sum_F (h : Good ζ) (N : ℕ) (a : ℚ_[p]) :
    ∑ ξ ∈ kids p ζ, F p t (N * p.val) ξ a = F p t N ζ a := by
  unfold F
  rw [sum_neg_distrib, ← prod_ratio t h, log_prod _ _ (fun ξ hξ => θ_ratio t (h.kid p hξ) _ _)]

private lemma sum_kids (h : Good ζ) (N : ℕ) {i : ℕ} (hi : i ≤ t) :
    ∑ ξ ∈ kids p ζ, coeff p t (N * p.val) ξ i = coeff p t N ζ i := by
  refine ext (fun i => ∑ ξ ∈ kids p ζ, coeff p t (N * p.val) ξ i) _ (fun a => ?_) hi
  rw [sum_coeff, ← sum_F t h]
  simp_rw [smul_sum]
  rw [sum_comm]
  simp_rw [sum_coeff]

/-! ## Galois identity -/

private lemma σ_F (h : Good ζ) (N : ℕ) (a : ℚ_[p]) (g : Gp p) :
    σ t g (F p t N ζ a) =
      F p t N (glob g ζ) (arg p (glob g)*a) +
        (kum p (glob g) (glob g ζ) : ℚ_[p]) • τ p t := by
  have e : ratio p t N (glob g ζ) (arg p (glob g)*a) =
      twist t (kum p (glob g) (glob g ζ)) * σ t g (ratio p t N ζ a) := by
    apply (den_unit (p := p) (t := t) (h.map (glob g))).mul_left_cancel
    rw [den_ratio t (h.map _), ← mul_assoc, ← σ_den h, ← map_mul, den_ratio t h,
      map_sub, map_one, map_mul, σ_emb, σ_ex]
  have hr : Jet.θ (σ t g (ratio p t N ζ a)) = 1 := by
    rw [σ_eq, Jet.θ_smul, θ_ratio t h, smul_one]
  rw [F, F, map_neg, map_logJet (nat_u p t), e, log_mul (θ_twist _) hr, log_twist]
  abel

private lemma sum_deg_zero (a : ℚ_[p]) (C : J p t) :
    ∑ i ∈ range (t+1), a^i • (if i=0 then C else 0) = C := by
  simp [smul_ite]

private lemma σ_coeff (h : Good ζ) (N : ℕ) (g : Gp p) {i : ℕ} (hi : i ≤ t) :
    σ t g (coeff p t N ζ i) =
      arg p (glob g)^i • coeff p t N (glob g ζ) i +
        if i=0 then (kum p (glob g) (glob g ζ) : ℚ_[p]) • τ p t else 0 := by
  refine ext (fun i => σ t g (coeff p t N ζ i))
    (fun i => arg p (glob g)^i • coeff p t N (glob g ζ) i +
      if i=0 then (kum p (glob g) (glob g ζ) : ℚ_[p]) • τ p t else 0) (fun a => ?_) hi
  simp_rw [← map_smul, smul_add]
  rw [← map_sum, sum_coeff, σ_F t h, sum_add_distrib, sum_deg_zero, ← sum_coeff]
  simp_rw [mul_pow, mul_comm (arg _ _ ^ _) (a ^ _), mul_smul]

/-! ## Leading coefficient -/

variable (p)

private lemma first_F (a : ℚ_[p]) :
    ∑ ζ ∈ level p.val, F p t p.val ζ a =
      (∑ ζ ∈ level p.val, F p t p.val ζ 0) -
        logJet (t+1) (Ring.inverse (p.val : J p t) * ∑ i ∈ range p.val, ex t p.val a ^ i) := by
  let D := ∏ ζ ∈ level p.val, den p t ζ
  let R (b : ℚ_[p]) := ∏ ζ ∈ level p.val, ratio p t p.val ζ b
  let M := Ring.inverse (p.val : J p t) * ∑ i ∈ range p.val, ex t p.val a ^ i
  have u : IsUnit D := by
    apply unit
    unfold D
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun ζ hζ => ne_θ_den (good p.prop.one_lt hζ)
  have r (b : ℚ_[p]) : D * R b = ∑ i ∈ range p.val, ex t p.val b ^ i := by
    rw [← prod_first p (emb p t)]
    unfold D R
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun ζ hζ => den_ratio t (good p.prop.one_lt hζ) _ _
  have e : R a = R 0 * M := by
    apply u.mul_left_cancel
    rw [r, ← mul_assoc, r, ex_zero]
    unfold M
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (nat_u p t _ p.prop.ne_zero), one_mul]
  have h (b) (ζ) (hζ : ζ ∈ level p.val) : Jet.θ (ratio p t p.val ζ b) = 1 :=
    θ_ratio t (good p.prop.one_lt hζ) _ _
  have θR (b) : Jet.θ (R b) = 1 := by
    unfold R
    rw [map_prod]
    exact prod_eq_one (h b)
  have θM : Jet.θ M = 1 := by
    have ha := θR a
    rwa [e, map_mul, θR, one_mul] at ha
  have s (b) : ∑ ζ ∈ level p.val, F p t p.val ζ b = - logJet (t+1) (R b) := by
    unfold F R
    rw [sum_neg_distrib, log_prod _ _ (h b)]
  rw [s, s, e, log_mul (θR 0) θM, neg_add, sub_eq_add_neg]

private lemma first_top (ht : 2 ≤ t) :
    t * ∑ ζ ∈ level p.val, coeff p t p.val ζ t =
      ration p t (Split.pValue p false t) * τ p t ^ t := by
  obtain ⟨c,hc,expansion⟩ := expand_mean (ration p t) (nil (θ_scale p.val)) p ht
  rw [scale_cancel p.prop.ne_zero] at hc
  let K := ∑ ζ ∈ level p.val, F p t p.val ζ 0
  have e : ∑ ζ ∈ level p.val, coeff p t p.val ζ t = (if t = 0 then K else 0) - c t := by
    refine ext (fun i => ∑ ζ ∈ level p.val, coeff p t p.val ζ i)
      (fun i => (if i=0 then K else 0) - c i) (fun a => ?_) le_rfl
    simp_rw [smul_sum, smul_sub]
    rw [sum_comm]
    simp_rw [sum_coeff]
    rw [first_F, sum_sub_distrib, sum_deg_zero]
    simp_rw [ex_eq, Algebra.smul_def, map_pow, expansion]
    rfl
  rw [e, _root_.ite_eq_right (by omega), zero_sub, mul_neg, hc, map_neg, neg_mul, neg_neg]

private lemma F_eq (h : Good ζ) (N : ℕ) (a : ℚ_[p]) :
    F p t N ζ a = F p t N ζ 0 -
      logJet (t+1) ((1 - emb p t ζ * ex t N a) * emb p t ((1-ζ)⁻¹)) := by
  let r := (1 - emb p t ζ * ex t N a) * emb p t ((1-ζ)⁻¹)
  have e : ratio p t N ζ a = ratio p t N ζ 0 * r := by
    apply (den_unit (p := p) (t := t) h).mul_left_cancel
    unfold r
    rw [den_ratio t h, ← mul_assoc, den_ratio t h, ex_zero, mul_one, mul_left_comm,
      ← map_one (emb p t), ← map_sub, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr h.ne_one.symm),
      map_one, mul_one]
  have hr : Jet.θ r = 1 := by
    have hr₁ := θ_ratio t h N a
    rwa [e, map_mul, θ_ratio t h, one_mul] at hr₁
  rw [F, F, e, log_mul (θ_ratio t h N 0) hr, neg_add, sub_eq_add_neg]

private lemma four_top (ht : 2 ≤ t) :
    t * ∑ ζ ∈ level 4, emb p t (-ζ) * coeff p t 4 ζ t =
      ration p t (Split.archValue true t) * τ p t ^ t := by
  obtain ⟨c,hc,expansion⟩ :=
    expand_both (ration p t) (nil (θ_scale 4)) iQbar iQbar_sq (emb p t)
  have e₄ : (4 : J p t) * scale p t 4 = τ p t := by
    simpa using scale_cancel (p := p) (t := t) (N := 4) (by decide)
  have hi : Good iQbar := good (by decide) (level_four.mpr (.inl rfl))
  have hj : Good (-iQbar) := good (by decide) (level_four.mpr (.inr rfl))
  let K := emb p t iQbar * (F p t 4 (-iQbar) 0 - F p t 4 iQbar 0)
  have e : ∑ ζ ∈ level 4, emb p t (-ζ) * coeff p t 4 ζ t =
      (if t = 0 then K else 0) + c t := by
    refine ext (fun i => ∑ ζ ∈ level 4, emb p t (-ζ) * coeff p t 4 ζ i)
      (fun i => (if i=0 then K else 0) + c i) (fun a => ?_) le_rfl
    simp_rw [smul_sum, smul_add]
    rw [sum_add_distrib, sum_deg_zero, sum_comm]
    simp_rw [← mul_smul_comm, ← mul_sum, sum_coeff]
    rw [sum_four, F_eq p t hi, F_eq p t hj, neg_neg]
    simp_rw [ex_eq, Algebra.smul_def, map_pow, expansion, map_neg]
    unfold K
    ring
  rw [e, _root_.ite_eq_right (by omega), zero_add, hc, e₄]

private lemma old_coeff (N : ℕ) (ζ : Ω) :
    coeff p t (N * p.val) ζ t =
      ration p t (((p.val : ℚ)^t)⁻¹) * coeff p t N ζ t := by
  rw [ration_eq]
  push_cast
  rw [← inv_pow, ← Algebra.smul_def]
  refine ext _ (fun i => (p.val : ℚ_[p])⁻¹ ^ i • coeff p t N ζ i) (fun a => ?_) le_rfl
  simp_rw [← mul_smul, ← mul_pow, sum_coeff]
  rw [F, ratio, ex_old]
  rfl

/-- Weighted sum of t-coefficients. -/
private def total (d : Bool) (n : ℕ) : J p t :=
  ∑ ζ ∈ level (tower p d n), emb p t (flag p d n ζ) * coeff p t (tower p d n) ζ t

private lemma dist_total (d : Bool) (n : ℕ) (h : 1 < tower p d n) :
    total p t d (n+1) +
      (if p.val ∣ tower p d n then 0 else ∑ ζ ∈ level (tower p d n),
        emb p t (flag p d (n+1) ζ) * coeff p t (tower p d (n+1)) ζ t)
      = total p t d n := by
  unfold total
  rw [tower_next, ← sum_down p pos]
  refine sum_congr rfl fun ζ hζ => ?_
  rw [← sum_kids t (good h hζ) _ le_rfl, mul_sum]
  exact sum_congr rfl fun ξ hξ => by rw [flag_next, (kids_iff p).mp hξ]

private lemma gaussian_step :
    total p t true 1 =
      ration p t (1 - (ZMod.χ₄ p.val : ℚ) * ((p.val : ℚ)^t)⁻¹) * total p t true 0 := by
  have zero : tower p true 0 = 4 := by simp [tower, modulus]
  have step := dist_total p t true 0 (by rw [zero]; decide)
  rw [tower_next, zero] at step
  rw [map_sub, map_one, sub_mul, one_mul, eq_sub_iff_add_eq]
  refine Eq.trans (congrArg (_ + ·) ?_) step
  split
  next hp =>
    have two := p.prop.dvd_of_dvd_pow (show p.val ∣ 2 ^ 2 from hp)
    rw [(Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp two,
      show ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 by decide]
    simp
  next hp =>
    rw [total, zero, mul_sum, map_mul, map_intCast]
    refine sum_congr rfl fun ζ hζ => ?_
    rw [flag_next, flag_zero, flag_zero, four_old hp hζ, old_coeff, map_neg, map_neg, map_mul,
      map_intCast]
    ring

private lemma total_one (d : Bool) (ht : 2 ≤ t) :
    t * total p t d 1 = ration p t (Split.pValue p d t) * τ p t ^ t := by
  cases d
  · simpa [total, tower, modulus, flag_false] using first_top p t ht
  · have top₀ : t * total p t true 0 =
        ration p t (Split.archValue true t) * τ p t ^ t := by
      simpa [total, tower, modulus, flag_zero] using four_top p t ht
    rw [gaussian_step, mul_left_comm, top₀, ← mul_assoc, ← map_mul]
    rfl

lemma sum_top (d : Bool) (ht : 2 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    ∑ ζ ∈ level (tower p d n),
      emb p t (flag p d n ζ) * ((t : ℚ_[p]) • coeff p t (tower p d n) ζ t) =
        (Split.pValue p d t : ℚ_[p]) • τ p t ^ t := by
  have e : total p t d n = total p t d 1 := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have h := dist_total p t d n (high hn)
      rwa [_root_.ite_eq_left (p_tower hn), add_zero, ih] at h
  simp_rw [mul_smul_comm, ← smul_sum]
  rw [Algebra.smul_def, map_natCast, ← total, e, total_one p t d ht, Algebra.smul_def,
    ration_eq]

/-! ## Estimates -/

private lemma log_bound (C : ℝ) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : J p t, ‖x‖ ≤ C → ‖logJet (t+1) x‖ ≤ M := by
  let k (i : ℕ) : J p t := (-1) ^ (i+1) * Ring.inverse (i : J p t)
  refine ⟨∑ i ∈ range (t+1), ‖k i‖ * (C+1)^i, by positivity, fun x hx =>
    (norm_sum_le ..).trans (sum_le_sum fun i _ =>
      (norm_mul_le (k i) _).trans (mul_le_mul_of_nonneg_left
        ((norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le ..).trans (by simpa using hx)) i)) (norm_nonneg _)))⟩

private lemma F_bound (d : Bool) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (n : ℕ) (g : ΓQ) (ζ : Ω), ζ ∈ level (tower p d (n+1)) →
        g (bettiRoot (tower p d n)) = ζ ^ p.val →
        ‖F p t (tower p d (n+1)) ζ (arg p g)‖ ≤ M := by
  obtain ⟨C,hC,c⟩ := den_bound p t d
  obtain ⟨D,hD,d⟩ := ex_bound p t d
  obtain ⟨M,hM,m⟩ := log_bound p t ((1+D)*C) (by positivity)
  refine ⟨M,hM,fun n g ζ hζ hg => ?_⟩
  rw [F, norm_neg, ratio]
  exact m _ ((norm_mul_le ..).trans
    (mul_le_mul ((norm_sub_le ..).trans (by rw [norm_one]; gcongr; exact d _ _ _ hg))
      (c _ (by omega) _ hζ) (norm_nonneg _) (by positivity)))

/-! ## The primitives -/

/-- Primitive evaluated at a cyclotomic label. -/
def B (N : ℕ) (ζ : Ω) (r : ΓQ) : J p t :=
  primitive p t (coeff p t N ζ) (arg p r)

variable {p t}

lemma B_sum (h : Good ζ) (N : ℕ) (r : ΓQ) :
    ∑ ξ ∈ kids p ζ, B p t (N * p.val) ξ r = B p t N ζ r := by
  simp_rw [B, primitive_eq]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by
    rw [← smul_sum, sum_kids t h N (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma B_galois (ht : 2 ≤ t) (h : Good ζ) (N : ℕ) (r : ΓQ) (g : Gp p) :
    arg p (glob g) ^ (-(t:ℤ)) •
        σ t g (B p t N ((glob g)⁻¹ ζ) ((glob g)⁻¹ * r)) =
      B p t N ζ r +
        (arg p r ^ (-(t:ℤ)) * (kum p (glob g) ζ : ℚ_[p])) • τ p t +
        ulog p (arg p (glob g)) • (t : ℚ_[p]) • coeff p t N ζ t := by
  have e := equivariance t (arg_norm p ((glob g)⁻¹ * r)) (arg_norm p (glob g)) (by omega)
    (coeff p t N ((glob g)⁻¹ ζ)) _ _ (σ t g).toLinearMap
    (fun i hi => σ_coeff t (h.map _) N g hi)
  rw [show glob g ((glob g)⁻¹ ζ) = ζ from (glob g).apply_symm_apply _, ← arg_mul,
    mul_inv_cancel_left] at e
  rw [mul_smul]
  exact e

open Filter Topology

lemma B_var (p : Nat.Primes) (t : ℕ) (d : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ζ ∈ level (tower p d (n+1)), ∀ f g : ΓQ,
      f (bettiRoot (tower p d n)) = ζ ^ p.val →
      g (bettiRoot (tower p d n)) = ζ ^ p.val →
      ‖B p t (tower p d (n+1)) ζ g - B p t (tower p d (n+1)) ζ f‖ ≤ ε := by
  obtain ⟨M,hM,m⟩ := F_bound p t d
  have small' := ((small p).mul_const M).const_mul ((p.val : ℝ) ^ (t+1))
  rw [zero_mul, mul_zero] at small'
  have hp : 0 < (p.val : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr p.prop.pos)
  filter_upwards [(small p).eventually_lt_const hp, small'.eventually_lt_const hε]
    with n hn hn'
  intro ζ hζ f g hf hg
  let h := f⁻¹ * g
  have he : f * h = g := mul_inv_cancel_left ..
  have fix : h (bettiRoot (tower p d n)) = bettiRoot (tower p d n) := by
    apply f.injective
    change (f * h) _ = _
    rw [he, hg, hf]
  have hdist : ‖arg p h - 1‖ ≤ (p.val : ℝ) ^ (-(n:ℤ)) := by
    have eq : h (bettiRoot (p.val ^ n)) = (1:ΓQ) (bettiRoot (p.val ^ n)) :=
      agree_dvd (dvd_mul_right ..) pos fix
    have d : dist (cyc ℚ p h).val (cyc ℚ p 1).val ≤ (p.val : ℝ) ^ (-(n:ℤ)) :=
      (eps_iff p n _ _).mp (by rw [eps_cyc, eps_cyc, eq])
    rw [map_one, dist_eq_norm] at d
    rw [arg_eq, ← PadicInt.coe_one, ← PadicInt.coe_sub]
    exact d
  have label (j : ℕ) : (f * h^j) (bettiRoot (tower p d n)) = ζ ^ p.val := by
    induction j with
    | zero => rwa [pow_zero, mul_one]
    | succ j ih =>
      rw [pow_succ, ← mul_assoc]
      change (f * h^j) (h _) = _
      rwa [fix]
  rw [← he, B, B, arg_mul]
  refine (variation t (arg_norm p f) (arg_norm p h) (hdist.trans_lt hn) _ M hM
    (fun j => ?_)).trans (le_trans ?_ hn'.le)
  · have : arg p (h^j) = arg p h ^ j := by simp [arg_eq]
    rw [sum_coeff, ← this, ← arg_mul]
    exact m _ _ _ hζ (label j)
  · gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule
