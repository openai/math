module

public import OAI.NumberTheory.Langlands.Cyc.CycloBasic

/-! The unit-power action and its continuity. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cyc

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {z t : K p}

theorem Disk.norm_one_add (h : Disk z) : ‖1+z‖ = 1 := by
  exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (show ‖(1:K p)‖ ≠ ‖z‖ by simpa using h.norm_lt.ne')).trans
    (by rw [norm_one, max_eq_left h.norm_lt.le])

private def g (z : K p) (n : ℕ) := (1+z)^n - 1

private theorem dist_g (hz : Disk z) (ht : Disk t) (n : ℕ) :
    dist (g z n) (g t n) ≤ dist z t := by
  rw [g, g, dist_sub_right]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine (dist_triangle_max _ ((1+z)^n * (1+t)) _).trans (max_le ?_ ?_)
    · rw [dist_eq_norm, ← mul_sub, norm_mul,  norm_pow, hz.norm_one_add, one_pow, one_mul,
        ← dist_eq_norm, dist_add_left]
    · rw [dist_eq_norm, ← sub_mul, norm_mul, ht.norm_one_add, mul_one, ← dist_eq_norm]
      exact ih

private theorem norm_g (hz : Disk z) (n : ℕ) : ‖g z n‖ ≤ ‖z‖ := by
  simpa [g] using dist_g hz disk_zero n

private theorem congr_g_le (hz : Disk z) (k m n : ℕ)
    (he : PadicInt.toZModPow k (m : ℤ_[p]) = PadicInt.toZModPow k (n : ℤ_[p])) :
    dist (g z m) (g z n) ≤ ‖z‖ ^ p ^ k := by
  wlog hm : m ≤ n generalizing m n
  · rw [dist_comm]
    exact this _ _ he.symm (le_of_not_ge hm)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [map_natCast, map_natCast, Nat.cast_add] at he
  obtain ⟨j, rfl⟩ := (CharP.cast_eq_zero_iff (ZMod (p^k)) (p^k) d).mp
    (add_left_cancel (he.symm.trans (add_zero _).symm))
  rw [dist_comm, g, g, dist_sub_right, pow_add, dist_eq_norm,
    ← mul_sub_one, norm_mul, norm_pow, hz.norm_one_add, one_pow, one_mul,
    mul_comm (p^k), pow_mul]
  rw [← one_pow (p^k), ← sub_pow_char_pow, one_pow, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_g hz j) _

theorem apprmod (a : ℤ_[p]) {k m : ℕ} (hk : k ≤ m) :
    PadicInt.toZModPow k (a.appr m : ℤ_[p]) = PadicInt.toZModPow k a := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ hk).trans (Ideal.mem_span_singleton.mp (PadicInt.appr_spec _ a))

private theorem small (hz : Disk z) {ε : ℝ} (h : 0 < ε) :
    ∃ k : ℕ, ‖z‖ ^ p ^ k < ε :=
  (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hz.norm_lt).comp
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.Prime.one_lt Fact.out))).eventually
      (gt_mem_nhds h)).exists

theorem tendsto_action (a : ℤ_[p]) (hz : Disk z) :
    Tendsto (fun n => (1+z)^a.appr n - 1) atTop (𝓝 (action a z)) := by
  have hf : CauchySeq (fun n => g z (a.appr n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨k, hk⟩ := small hz hε
    exact ⟨k, fun m hm n hn => lt_of_le_of_lt
      (congr_g_le hz k _ _ ((apprmod a hm).trans (apprmod a hn).symm)) hk⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hf
  rw [action, ite_eq_left hz.norm_lt]
  unfold g at hy
  rwa [hy.limUnder_eq]

theorem action_approx (a : ℤ_[p]) (hz : Disk z) (k n : ℕ)
    (he : PadicInt.toZModPow k a = PadicInt.toZModPow k (n : ℤ_[p])) :
    dist (action a z) ((1+z)^n-1) ≤ ‖z‖ ^ p ^ k := by
  refine le_of_tendsto ((tendsto_action a hz).dist tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop k] with m hm using
    congr_g_le hz k _ _ ((apprmod a hm).trans he)

theorem action_nat (n : ℕ) (hz : Disk z) : action (n : ℤ_[p]) z = (1+z)^n-1 := by
  by_contra h
  obtain ⟨k, hk⟩ := small hz (dist_pos.mpr h)
  exact hk.not_ge (action_approx _ hz k n rfl)

theorem action_out (a : ℤ_[p]) (h : ¬Disk z) : action a z = z := ite_eq_right h

theorem norm_action_le (a : ℤ_[p]) (z : K p) : ‖action a z‖ ≤ ‖z‖ := by
  by_cases h : Disk z
  · exact le_of_tendsto (tendsto_action a h).norm (.of_forall fun _ => norm_g h _)
  · rw [action_out a h]

private theorem dist_mix (a : ℤ_[p]) (hz : Disk z) (ht : ¬Disk t) :
    dist (action a z) (action a t) ≤ dist z t := by
  rw [action_out _ ht]
  have hlt : ‖z‖ < ‖t‖ := hz.norm_lt.trans_le (le_of_not_gt ht)
  have aux (w : K p) (hw : ‖w‖ < ‖t‖) : dist w t = ‖t‖ := by
    rw [dist_eq_norm, sub_eq_add_neg,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hw.ne), norm_neg,
      max_eq_right hw.le]
  rw [aux z hlt, aux _ ((norm_action_le ..).trans_lt hlt)]

theorem dist_action (a : ℤ_[p]) (z t : K p) :
    dist (action a z) (action a t) ≤ dist z t := by
  by_cases hz : Disk z <;> by_cases ht : Disk t
  · exact le_of_tendsto ((tendsto_action a hz).dist (tendsto_action a ht))
      (.of_forall fun _ => dist_g hz ht _)
  · exact dist_mix a hz ht
  · rw [dist_comm, dist_comm z]; exact dist_mix a ht hz
  · rw [action_out _ hz, action_out _ ht]

theorem Disk.action (hz : Disk z) (a : ℤ_[p]) : Disk (action a z) :=
  (norm_action_le ..).trans_lt hz

private theorem mod_eq (a b : ℤ_[p]) {k : ℕ}
    (h : dist a b ≤ (p : ℝ) ^ (-(k : ℤ))) :
    PadicInt.toZModPow k a = PadicInt.toZModPow k b := by
  rwa [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]

theorem dist_action_coset (a b : ℤ_[p]) (hz : Disk z) (k : ℕ)
    (he : PadicInt.toZModPow k a = PadicInt.toZModPow k b) :
    dist (action a z) (action b z) ≤ ‖z‖ ^ p ^ k := by
  refine le_of_tendsto ((tendsto_action a hz).dist (tendsto_action b hz)) ?_
  filter_upwards [eventually_ge_atTop k] with m hm using
    congr_g_le hz k _ _ (by rw [apprmod a hm, apprmod b hm, he])

variable (p) in
@[fun_prop] theorem continuous_action :
    Continuous (fun x : ℤ_[p] × K p => action x.1 x.2) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨a, z⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : ∀ᶠ b in 𝓝 a, dist (action b z) (action a z) < ε := by
    by_cases hz : Disk z
    · obtain ⟨k, hk⟩ := small hz hε
      filter_upwards [Metric.ball_mem_nhds a (zpow_pos (ppos p) (- (k : ℤ)))] with b hb using
        (dist_action_coset b a hz k (mod_eq b a (Metric.mem_ball.mp hb).le)).trans_lt hk
    · exact .of_forall fun _ => by rw [action_out _ hz, action_out _ hz, dist_self]; exact hε
  filter_upwards [continuous_fst.continuousAt.eventually h,
    continuous_snd.continuousAt (Metric.ball_mem_nhds z hε)] with x hx hz using
    (dist_triangle_max _ (action x.1 z) _).trans_lt
      (max_lt ((dist_action ..).trans_lt hz) hx)

@[simp] theorem action_one (z : K p) : action (1:ℤ_[p]) z = z := by
  by_cases hz : Disk z
  · simpa using action_nat 1 hz
  · exact action_out _ hz

theorem action_mul (a b : ℤ_[p]) (z : K p) :
    action (a*b) z = action a (action b z) := by
  by_cases hz : Disk z
  · refine PadicInt.denseRange_natCast.induction_on₂ ?_ ?_ a b
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro m n
      rw [← Nat.cast_mul, action_nat _ hz, action_nat _ (hz.action _), action_nat _ hz,
        add_sub_cancel, ← pow_mul, Nat.mul_comm]
  · rw [action_out _ hz, action_out b hz, action_out _ hz]

theorem action_add (a b : ℤ_[p]) (hz : Disk z) :
    1 + action (a+b) z = (1 + action a z) * (1 + action b z) := by
  refine PadicInt.denseRange_natCast.induction_on₂ ?_ ?_ a b
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intros
    rw [← Nat.cast_add, action_nat _ hz, action_nat _ hz, action_nat _ hz]
    simp [pow_add]

variable (a b : ℤ_[p]ˣ)

@[simp] theorem pow_one_apply (z : K p) : pow (1:ℤ_[p]ˣ) z = z := action_one z

theorem pow_mul_apply (z : K p) : pow (a*b) z = pow a (pow b z) := action_mul ..

@[simp] theorem pow_inv_pow (z : K p) : pow a⁻¹ (pow a z) = z := by
  rw [← pow_mul_apply, inv_mul_cancel, pow_one_apply]

@[simp] theorem pow_pow_inv (z : K p) : pow a (pow a⁻¹ z) = z := by
  rw [← pow_mul_apply, mul_inv_cancel, pow_one_apply]

@[simp] theorem pow_at_zero : pow a 0 = 0 := by
  apply norm_le_zero_iff.mp
  exact (norm_action_le a.val 0).trans_eq norm_zero

@[simp] theorem dist_pow_eq (z t : K p) : dist (pow a z) (pow a t) = dist z t := by
  refine le_antisymm (dist_action ..) ?_
  have h : dist (pow a⁻¹ (pow a z)) (pow a⁻¹ (pow a t)) ≤ dist (pow a z) (pow a t) :=
    dist_action ..
  simpa using h

@[simp] theorem pow_norm (z : K p) : ‖pow a z‖ = ‖z‖ := by
  simpa using dist_pow_eq a z 0

@[simp] theorem v_pow (z : K p) : v (pow a z) = v z := by simp [v]

theorem Good.pow (h : Good z) (a : ℤ_[p]ˣ) : Good (pow a z) :=
  vpos_good (by rw [v_pow]; exact h.vpos)

@[expose] def powIso : K p ≃ᵢ K p where
  toFun := pow a
  invFun := pow a⁻¹
  left_inv := pow_inv_pow a
  right_inv := pow_pow_inv a
  isometry_toFun := Isometry.of_dist_eq (dist_pow_eq a)

variable (p) in
@[fun_prop] theorem continuous_pow_pair :
    Continuous (fun x : ℤ_[p]ˣ × K p => pow x.1 x.2) := by
  unfold pow
  fun_prop

theorem pow_step (k : ℤ) (z : K p) :
    pow a (step k z) = step k (pow a z) := by
  have base (t : K p) : pow a (step 1 t) = step 1 (pow a t) := by
    by_cases ht : Disk t
    · unfold pow
      rw [step_one, step_one]
      refine PadicInt.denseRange_natCast.induction_on a.val
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun n => ?_)
      have ht' := ht.step 1
      rw [step_one] at ht'
      rw [action_nat _ ht', action_nat _ ht, sub_pow_char, pow_right_comm,
        add_pow_char _ _ p, one_pow]
    · have ht' : ¬Disk (step 1 t) := by
        intro h
        have h' := h.step (-1)
        rw [← step_add, neg_add_cancel, step_zero] at h'
        exact ht h'
      unfold pow
      rw [action_out _ ht, action_out _ ht']
  induction k using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [add_comm, step_add, step_add, base, ih]
  | pred _ ih =>
    apply (step 1).injective
    rw [← base, ← step_add, ← step_add, add_comm, sub_add_cancel, ih]

end OAI.NumberTheory.Langlands.Cyc
