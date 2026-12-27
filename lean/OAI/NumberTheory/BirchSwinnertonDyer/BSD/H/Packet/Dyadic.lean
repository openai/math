module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Compare

@[expose] public section
noncomputable section

/-!
Telescoping payment.

The target bill F (integrated over wave) at the scheduled surcharge s is covered
by m times the corresponding pair of integrated slot bills G, plus an error allowance
(all at suitable or limiting widths).
Slot bills are bounded independently of the surcharge and width.

First, telescope the low steps at *fixed* width: allowance 4wage/z,
and for arbitrarily large z the surcharge is so low that zero packet
suffices. This funds the start of the first high step.

High steps change width; here we let the width go to infinity.
Slot bill integral has a limit (side narrowing); a target bound
uniform at large width translates back to any fixed width.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

/-- Admissible surcharge up to exp(8 m^{1/3}). -/
def DyadicLimit (m : ℕ) (s : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → m ≤ x^3 → s ≤ Real.exp (8*x)

namespace Schedule

open Real Filter Topology

private lemma doubling {f : ℕ → Prop} (e : ∀ᶠ z in atTop, f z)
    (h : ∀ z, 0 < z → f (2*z) → f z) : f 1 := by
  by_contra k
  have bad (i : ℕ) : ¬f (2^i) := by
    induction i with
    | zero => exact k
    | succ i ih =>
      rw [pow_succ']
      exact mt (h _ (by positivity)) ih
  obtain ⟨i,good⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).eventually e).exists
  exact bad i good

variable (p : Schedule)

lemma side_limit (o : ℕ) : Tendsto (fun v => p.side (v+o)) atTop atTop :=
  tendsto_atTop_mono (f := fun v : ℕ => 2^v)
    (fun _ => Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.le_add_right ..) (Nat.le_mul_of_pos_left _ p.pos)))
    (tendsto_pow_atTop_atTop_of_one_lt (by decide))

lemma low {v : ℕ} (hv : 0 < v) :
    p.F (p.side v) p.P ≤ p.m * p.G v p.P + 4 * p.wage := by
  let s (z : ℕ) := p.P / (z:ℝ)^2
  let f (z : ℕ) := p.F (p.side v) (s z) ≤ p.m * p.G v (s z) + 4 * (p.wage / z)
  suffices f 1 by simpa [f,s]
  have nn z : 0 ≤ s z := div_nonneg p.P_pos.le (by positivity)
  apply doubling
  · let A := p.S.d * log (p.side v)
    filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2*p.P*A/(4*p.wage)))] with z hz big
    dsimp only [f]
    refine le_trans ?_ (le_add_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg _) (p.G_nonneg (nn _) _)))
    have trivial := p.w.total_upper p.S two (nn z) p.pos (p.side_pos v)
      (p.w.upper p.S (nn z) _ (p.side_pos v))
    apply trivial.trans
    have wage := p.wage_pos
    have k := (div_le_iff₀ (by positivity)).mp big
    change 2 * (p.P / (z:ℝ)^2 * A) ≤ _
    field_simp
    linarith only [k]
  · intro z hz hi
    have eq : s (2*z) = s z / 4 := by unfold s; push_cast; ring
    have step : p.Step z v 0 0 (s (2*z)) (s z) :=
      ⟨hz,hv,by linarith [nn z],Or.inl ⟨by rw [eq]; unfold s; ring,rfl,rfl,rfl⟩⟩
    have t := step.transfer
    rw [Nat.add_zero] at t
    unfold f at *
    push_cast at hi
    linear_combination hi + t

/-- Covered by limiting slot bills, plus wage allowance. -/
def Paid (z : ℕ) (s : ℝ) : Prop :=
  ∀ n, 0 < n → p.F n s ≤ p.m * p.cap s + (8*p.wage - 4*(p.wage/z))

lemma start : p.Paid 1 p.P := by
  intro n hn
  rw [Nat.cast_one,div_one,show 8*p.wage - 4*p.wage = 4*p.wage by ring]
  exact p.w.total_close p.S two p.P_pos.le p.pos (p.side_limit 0)
    (((p.G_tendsto p.P_pos.le).const_mul _).add_const _)
    ((eventually_gt_atTop 0).mono fun _ => p.low) n hn

lemma high {z : ℕ} (hz : 0 < z) (small : z^3 ≤ p.m)
    (paid : p.Paid z (p.P*z))
    {t : ℝ} (low : 2 * (p.P*z) ≤ t) (hi : t ≤ p.P * exp (16*z)) :
    p.Paid (2*z) t := by
  let s := p.P*z
  have hs : 0 ≤ s := mul_nonneg p.P_pos.le (by positivity)
  have ht : 0 ≤ t := le_trans (mul_nonneg (by norm_num) hs) low
  let limit := p.m * p.cap t + (8*p.wage - 4*(p.wage / ((2*z:ℕ):ℝ)))
  have k := (((p.G_tendsto ht).sub (p.G_tendsto hs)).sub_const
    (p.cap t - p.cap s)).const_mul (p.m : ℝ)
  have l := k.const_add limit
  rw [sub_self,mul_zero,add_zero] at l
  refine p.w.total_close p.S two ht p.pos (p.side_limit (p.b z)) l ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (p.C * p.r z)] with v hv w
  have step : p.Step z v (p.b z) (p.m * p.b z + p.r z) s t :=
    ⟨hz,hv,low,Or.inr ⟨rfl,hi,rfl,rfl,small,w⟩⟩
  change p.F _ _ ≤ _
  dsimp only [limit]
  push_cast
  linear_combination step.transfer + paid _ (p.side_pos (v+p.b z))

lemma finish {s : ℝ} (limit : DyadicLimit p.m s) : ∃ z t, s ≤ t ∧ p.Paid z t := by
  let f (z : ℕ) := z^3 ≤ p.m → p.Paid z (p.P*z) → ∃ z t, s ≤ t ∧ p.Paid z t
  suffices f 1 by exact this p.pos (by simpa using p.start)
  apply doubling
  · filter_upwards [eventually_gt_atTop p.m] with z hz small
    exact (hz.not_ge ((Nat.le_self_pow (by decide : 3 ≠ 0) z).trans small)).elim
  · intro z hz ih small paid
    have mid : 2*(p.P*z) ≤ p.P*exp (16*z) := by
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ p.P_pos.le
      linarith [add_one_le_exp (16*z), Nat.cast_nonneg (α := ℝ) z]
    by_cases next : (2*z)^3 ≤ p.m
    · apply ih next
      rw [Nat.cast_mul,Nat.cast_ofNat,mul_left_comm]
      exact p.high hz small paid le_rfl mid
    · refine ⟨_,_,?_,p.high hz small paid mid le_rfl⟩
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by linarith [p.P_big]))
      rw [show 16*(z:ℝ) = 8*(2*z) by ring]
      apply limit _ (by positivity)
      exact_mod_cast (not_le.mp next).le

end Schedule

/-- Absolute cost coefficient for dyadic waves over rigs of cost index C. -/
def dyadicCost (C : ℕ) := 84 + 56320 * (C : ℝ)^4

lemma dyadicCost_pos (C) : 0 < dyadicCost C := by unfold dyadicCost; positivity

lemma Schedule.bound (p : Schedule) {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s)
    (limit : DyadicLimit p.m s) :
    p.F n s ≤ dyadicCost p.C * p.S.d * (p.R + p.w.L) * p.m := by
  obtain ⟨z,t,hi,paid⟩ := p.finish limit
  apply (p.w.total_mono p.S Schedule.two hs p.pos hn hi).trans
  apply (paid n hn).trans
  have w := p.wage_pos
  have c := p.cap_le (hs.trans hi)
  calc
    _ ≤ p.m * (84 * (p.S.d * (p.R+p.w.L))) + 8 * p.wage := by
      refine add_le_add (mul_le_mul_of_nonneg_left (c.trans ?_) (by positivity))
        (sub_le_self _ (by positivity))
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact le_trans (by linarith [p.w.one]) (le_mul_of_one_le_left (by linarith [p.span]) p.S.one_le_d)
    _ = _ := by rw [dyadicCost,wage,W,P]; ring

variable {S : Surface} {C : ℕ} {R : ℝ} {m : ℕ}

theorem Rig.dyadic (h : Rig S C R) (w : Wave) (power : ∃ k : ℕ, m = 2^k)
    {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) (limit : DyadicLimit m s) :
    w.total S 2 m n s ≤ dyadicCost C * S.d * (R+w.L) * m :=
  Schedule.bound ⟨w,S,C,R,h,m,power⟩ hn hs limit

/-! ### Shared endpoint parameter for any finite family -/

open Filter MeasureTheory Topology intervalIntegral

private lemma frequently_low {A : ℝ} (ha : 0 < A) (f : ℕ → ℝ → ℝ)
    (nonneg : ∀ n, 0 < n → ∀ x, 0 ≤ f n x)
    (hi : ∀ n, 0 < n → IntervalIntegrable (f n) volume 0 2)
    (hu : ∀ n, 0 < n → (∫ x in (0:ℝ)..2, f n x) ≤ A) :
    ∃ x ∈ Set.Icc 0 2, ∃ᶠ n in atTop, f n x < A := by
  by_contra! h
  let g n x := min (f n x) A
  have ig {n} (hn : 0 < n) : IntervalIntegrable (g n) volume 0 2 :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp (hi n hn)).inf
      (intervalIntegrable_iff.mp intervalIntegrable_const))
  have t : Tendsto (fun n => ∫ x in (0:ℝ)..2, g n x) atTop (𝓝 (∫ _x in (0:ℝ)..2, A)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => A) _ _ intervalIntegrable_const
    · refine .of_forall fun x hx => ?_
      rw [Set.uIoc_of_le (by norm_num)] at hx
      apply tendsto_const_nhds.congr'
      filter_upwards [h x ⟨hx.1.le,hx.2⟩] with n hn
      exact (min_eq_right hn).symm
    · exact (eventually_gt_atTop 0).mono fun n hn =>
        (intervalIntegrable_iff.mp (ig hn)).1
    · refine (eventually_gt_atTop 0).mono fun n hn => .of_forall fun x _ => ?_
      rw [Real.norm_of_nonneg (le_min (nonneg n hn x) ha.le)]
      exact min_le_right ..
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at t
  have k : 2 * A ≤ A := le_of_tendsto t ((eventually_gt_atTop 0).mono fun n hn =>
    (integral_mono (by norm_num) (ig hn) (hi n hn) (fun _ => min_le_left ..)).trans (hu n hn))
  linarith

theorem Wave.shared {ι : Type} [Fintype ι] (w : Wave)
    (S : ι → Surface) (rig : ∀ i, Rig (S i) C R)
    (power : ∃ k : ℕ, m = 2^k) {A : ℝ} (ha : 0 < A)
    {s : ℝ} (hs : 0 ≤ s) (limit : DyadicLimit m s)
    (budget : dyadicCost C * (∑ i, (S i).d) * (R+w.L) * m ≤ A) :
    ∃ x ∈ Set.Icc 0 2, ∀ i n, 0 < n →
      ∃ q, (S i).feasible (w.req m n x) q ∧
        w.a * (w.req m n x).X (S i).d q ≤ 3 * A ∧
        s * (w.req m n x).D (S i).d q ≤ 3 * A := by
  have hm : 0 < m := by obtain ⟨k,e⟩ := power; rw [e]; positivity
  let f n x := ∑ i, w.B (S i) m n s x
  have hi i {n} (hn : 0 < n) := w.integral' (S i) Schedule.two hs hm hn
  have nng {n} (hn : 0 < n) x i := w.nonneg (S i) hs m hn x
  have nn n (hn : 0 < n) x : 0 ≤ f n x := Finset.sum_nonneg fun i _ => nng hn x i
  have int n (hn : 0 < n) : IntervalIntegrable (f n) volume 0 2 := by
    simpa [f,← Finset.sum_apply] using IntervalIntegrable.sum Finset.univ (fun i _ => hi i hn)
  have hu n (hn : 0 < n) : (∫ x in (0:ℝ)..2, f n x) ≤ A := by
    unfold f
    rw [integral_finsetSum (fun i _ => hi i hn)]
    apply le_trans _ budget
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (rig i).dyadic w power hn hs limit
  obtain ⟨x,hx,low⟩ := frequently_low ha f nn int hu
  refine ⟨x,hx,fun i n hn => ?_⟩
  obtain ⟨k,kf,kp,kb⟩ := (low.and_eventually ((eventually_gt_atTop 0).and
    (w.persistent (S i) hs m hn ha))).exists
  have u : w.B (S i) m k s x ≤ A :=
    (Finset.single_le_sum (fun j _ => nng kp x j) (Finset.mem_univ i)).trans kf.le
  obtain ⟨q,hq,b⟩ := (S i).near_bill (r := w.req m n x) w.a s hn ha
  have low : (S i).cost (w.req m n x) w.a s q ≤ 3*A := b.trans (by
    change w.B _ _ _ _ _ + A ≤ _
    linarith only [kb x,u])
  refine ⟨q,hq,(LE.le.trans ?_ low), (LE.le.trans ?_ low)⟩
  · exact le_add_of_nonneg_right (mul_nonneg hs (posPart_nonneg _))
  · exact le_add_of_nonneg_of_le (mul_nonneg w.pos.le ((S i).X_nonneg hq))
      (mul_le_mul_of_nonneg_left (le_max_left ..) hs)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
