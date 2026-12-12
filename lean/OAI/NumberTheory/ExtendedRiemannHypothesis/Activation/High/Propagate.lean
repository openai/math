module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Schedule
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Repeat

/-!
# Propagation using an installed pool

Given a pool of installed batches at the previous stage, we can use the union of
their half-cores as a boost band. The two density bounds then guarantee a surplus
for adding an individual batch, whenever sufficiently far out (center sufficiently
negative). Importantly, this works given any intervening history containing the
installed pool. This step requires no uniformity in the band's density bound and
no uniform bound on the budget as the history grows.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {r : Radius} {cap : ℝ} {stage stage' : Stage} {hist : Hist} {centers : Finset ℝ}
variable {q : ℕ} {P : ScaleParams}

private def halfPair (r : Radius) (z : ℝ) : ℝ × ℝ :=
  (exp (z - r.inner / 2), exp (z + r.inner / 2))

private lemma halfPair_injective (r : Radius) : Function.Injective (halfPair r) := by
  intro x y he
  exact sub_left_inj.mp (exp_injective (congrArg Prod.fst he))

private def boostBand (hp : Pool r cap stage hist centers) : Band where
  intervals := centers.image (halfPair r)
  pos i hi := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    exact exp_pos _
  lt i hi := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    exact exp_lt_exp.mpr (by linarith [r.inner_pos])
  separated i hi j hj hne := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    have hap := hp.apart hz hy (fun e => hne (congrArg _ e))
    rcases le_abs.mp hap with h | h
    · exact Or.inr (exp_le_exp.mpr (by linarith [r.inner_pos]))
    · exact Or.inl (exp_le_exp.mpr (by linarith [r.inner_pos]))

private lemma Pool.boost (hp : Pool r cap stage hist centers) (hnext : stage.CanBack stage') :
    ∃ B : Band, B.logLength = r.inner * centers.card ∧
      ∀ t ∈ B.carrier, t ≤ exp cap ∧ backed r hist stage' t := by
  refine ⟨boostBand hp, ?_, ?_⟩
  · simp only [Band.logLength, boostBand, Finset.sum_image (halfPair_injective r).injOn]
    simp only [halfPair, log_exp, show ∀ z : ℝ, z + r.inner / 2 - (z - r.inner / 2) = r.inner
      by intros; ring]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · intro t ht
    obtain ⟨i, hi, ht⟩ := (boostBand hp).mem_carrier.mp ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    refine ⟨ht.2.trans ?_, _, hp.used z hz, hnext, ht⟩
    exact exp_le_exp.mpr (by linarith [hp.bound z hz, r.inner_pos])

private lemma cutoff_small (B : Band) (m : ℕ) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ p ∈ B.primes x, m < p.val := by
  rcases Set.eq_empty_or_nonempty B.carrier with he | hne
  · simp [Band.mem_primes, he]
  obtain ⟨a, ha, hmin⟩ := B.isCompact.exists_isLeast hne
  have ev : ∀ᶠ x : ℝ in 𝓝 0, x * m < a :=
    (continuous_id'.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using B.pos_of_mem ha))
  filter_upwards [self_mem_nhdsWithin, ev.filter_mono nhdsWithin_le_nhds] with x hx hx' p hp
  exact_mod_cast (mul_lt_mul_iff_right₀ (show 0 < x from hx)).mp
    (hx'.trans_le (hmin (B.mem_primes.mp hp)))

private lemma eventually_window {M : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] 0, M x)
    (r : Radius) (stage : Stage) :
    ∀ᶠ z in atBot, ∀ x ∈ (Batch.mk stage z).window r, M x := by
  obtain ⟨a, ha, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [eventually_lt_atBot (log a - r.outer)] with z hz x hx
  refine hsub ⟨(Batch.mem_window.mp hx).1, hx.2.trans_lt ?_⟩
  exact (lt_log_iff_exp_lt ha).mp (lt_sub_iff_add_lt.mp hz)

variable {d : ℕ} {C gain : ℝ} {wa wb : Nat.Primes → ℝ}

private lemma enough_small (s : Scale q P) (B : Band)
    (hd : 0 < d) (ha : Density d wa) (hb : Density d wb)
    (hh : C * √(log s.m) + gain + 2 ≤ B.logLength / d) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), height s d C + gain ≤
      s.m * s.core.weight x wa + B.weight x wb := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : 1 < (s.m : ℝ) := one_lt_two.trans_le (by exact_mod_cast s.m_ge)
  have hd0 := one_pos.trans_le hd'
  have hm0 := one_pos.trans hm
  have hcore : log q / d - 1 / s.m < s.core.logLength / d := calc
    _ < (log q - 1 / (s.m : ℝ) ^ 3) / d := by
      rw [sub_div, sub_lt_sub_iff_left, div_div]
      exact one_div_lt_one_div_of_lt hm0 ((lt_self_pow₀ hm (by decide)).trans_le
        (le_mul_of_one_le_right (by positivity) hd'))
    _ ≤ _ := div_le_div_of_nonneg_right s.regL.core_length hd0.le
  filter_upwards [ha _ _ hcore, hb B (B.logLength / d - 1) (by linarith)] with x hxa hxb
  have hxa' := mul_le_mul_of_nonneg_left hxa hm0.le
  rw [mul_sub, mul_one_div_cancel hm0.ne'] at hxa'
  unfold height
  linarith

/-- A batch of the next stage can be added cheaply given enough half-cores.
Thus the one-by-one `Grow` lemmas apply with cost increment `9 * exp(-gain/2)`. -/
public lemma Pool.propagate (s : Scale q P)
    (hp : Pool (radius P) cap stage hist centers) (hcap : exp cap < 1 / s.b)
    (hd : 0 < d) (ha : Density d wa) (hb : Density d wb)
    {cost : Hist → ℝ} (hstep : Step s wa wb (height s d C) cost)
    (hnext : stage.CanBack stage') (hg : 2 ≤ gain)
    (hh : C * √(log s.m) + gain + 2 ≤ (radius P).inner * centers.card / d) :
    Grow cost hist stage' (9 * exp (-gain / 2)) := by
  intro hist' hsub
  obtain ⟨U, _, hcost⟩ := hstep hist'
  -- The boost band and the two weight lower bounds are fixed before sending
  -- the center of the new batch toward minus infinity.
  have hp' : Pool (radius P) cap stage hist' centers :=
    ⟨hp.apart, hp.bound, fun z hz => hsub (hp.used z hz)⟩
  obtain ⟨B, hlen, hB⟩ := hp'.boost hnext
  have dis : Disjoint s.core.carrier B.carrier :=
    Set.disjoint_left.mpr fun t ht ht' =>
      ((hB t ht').1.trans_lt hcap).not_ge (s.regL.subset (s.regL.core_subset ht)).1
  have good := (enough_small s B hd ha hb (by rw [hlen]; exact hh)).and
    ((cutoff_small s.core s.m).and (cutoff_small B s.m))
  have cheap : ∀ᶠ z in atBot, exp z * U ≤ exp (-gain / 2) :=
    (tendsto_exp_atBot.mul_const U).eventually
      (ge_mem_nhds (by rw [zero_mul]; exact exp_pos _))
  filter_upwards [eventually_window good (radius P) stage', cheap] with z hz hcheap
  have hsur : Surplus s wa wb (height s d C) hist' [⟨stage', z⟩] B gain (exp z) (exp z) := by
    refine ⟨hg, exp_pos _, exp_pos _, ?_, dis, ?_, ?_, ?_⟩ <;>
      simp only [List.mem_singleton, forall_eq]
    · exact ⟨le_rfl, le_rfl⟩
    · exact fun t ht => (hB t ht).2
    · intro x hx p hp
      exact hp.elim ((hz x hx).2.1 p) ((hz x hx).2.2 p)
    · exact fun x hx => (hz x hx).1
  refine (hcost hsur).trans ?_
  rw [List.length_singleton, Nat.cast_one, div_self (exp_pos _).ne', mul_one, mul_one]
  linarith only [hcheap]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
