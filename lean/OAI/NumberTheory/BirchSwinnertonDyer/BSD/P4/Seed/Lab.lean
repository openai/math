module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Couple
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open Filter Topology

/-- Recovery primes. -/
def bad (d : ℕ) : Finset Nat.Primes := d.primeFactors.subtype Nat.Prime

/-- Precision offset for exponent `a`. -/
def offset (d a : ℕ) (p : Nat.Primes) : ℕ := a * d.factorization p

theorem mem_bad (d : ℕ) (p : Nat.Primes) (hd : 0 < d) :
    p ∈ bad d ↔ (p : ℕ) ∣ d :=
  Finset.mem_subtype.trans (Nat.mem_primeFactors.trans
    ⟨fun h => h.2.1, fun h => ⟨p.2, h, hd.ne'⟩⟩)

theorem offset_le (d a : ℕ) (p : Nat.Primes) : offset d a p ≤ a*d :=
  Nat.mul_le_mul_left _ (Nat.factorization_le_of_le_pow
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left p.2.two_le _)))

/-- Setup: endomorphism rank; tests on reduction at p^m, including
m=0 (trivial test); faithful set of denominator lengths. -/
structure Lab (R : Type*) [Ring R] [Algebra ℚ R]
    extends Chart R, Rk R, Flag R where
  nonneg : ∀ x, 0 ≤ r x
  faithful : ∀ {x}, r x ≤ 0 → x = 0

  test : Nat.Primes → ℕ → Test toChart
  proj_le : ∀ p m {x}, x ∈ A → (test p m).ξ.f x ≤ (test p m).ρ.f x
  sub_le : ∀ p m {x}, x ∈ A → (test p m).η.f x ≤ (test p m).ρ.f x
  rank_bound : ∀ p m {x}, x ∈ A →
      (test p m).ρ.f x ≤ m * Real.log (p : ℕ) * r x
  residue : ∀ (p : Nat.Primes) m {x : R} {b c : ℕ}, x ∈ A →
      b ≡ c [MOD (p : ℕ)^m] → (test p m).ρ.f (b • x - c • x) ≤ 0
  strip : ∀ p m (a : ℕ) {x}, x ∈ A →
      (test p m).ρ.f x ≤ (test p (m + offset d a p)).ρ.f (toChart.dil a x)

  den : Set (R → ℝ)
  den_add : ∀ D ∈ den, ∀ x y, D (x+y) ≤ D x + D y
  den_integral : ∀ x, x ∈ A ↔ ∀ D ∈ den, D x ≤ 0
  den_clear : ∀ D ∈ den, ∀ (a : ℕ) {x}, toChart.Clears a x →
      D x ≤ ∑ p ∈ bad d, (test p (offset d a p)).ρ.f (toChart.dil a x)

variable {R : Type*} [Ring R] [Algebra ℚ R]

theorem Gauge.bound_zero_iff {c : Chart R} {g : Gauge c} {x : R} {ε : ℝ} :
    g.Bound 0 x ε ↔ x ∈ c.A ∧ g.f x ≤ ε := by
  rw [← c.zero_clears]
  constructor
  · intro h
    exact ⟨h.clears, by simpa only [c.zero_dil] using h.le⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, by simpa only [c.zero_dil] using h⟩

theorem Test.Pass.of_tendsto {c : Chart R} {t : Test c} {a : ℤ} {x s : R}
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, t.Pass a x s (ε n)) : t.Pass a x s 0 := by
  obtain ⟨_, h₁⟩ := h.exists
  exact ⟨⟨h₁.clears, ge_of_tendsto he (h.mono fun _ h => h.proj.le)⟩,
    ⟨h₁.at_sub.clears, ge_of_tendsto he (h.mono fun _ h => h.at_sub.le)⟩⟩

namespace Lab

variable (L : Lab R) {x y s : R} {p : Nat.Primes} {m : ℕ} {a : ℤ} {ε δ : ℝ}

private theorem r_dil_le (a : ℤ) (x : R) : L.r (L.dil a x) ≤ L.r x := by
  have h := L.mul_right (L.dil a 1) x
  unfold Chart.dil at *
  rw [smul_mul_assoc, one_mul] at h
  exact h

theorem r_dil (a : ℤ) (x : R) : L.r (L.dil a x) = L.r x := by
  refine le_antisymm (L.r_dil_le a x) ?_
  simpa only [L.dil_dil, neg_add_cancel, L.zero_dil] using L.r_dil_le (-a) (L.dil a x)

theorem log_nn (p : Nat.Primes) : 0 ≤ Real.log (p : ℕ) := by
  apply Real.log_nonneg
  exact_mod_cast p.2.one_le

theorem rank_small (p : Nat.Primes) {K : ℕ} (hm : m ≤ K) (hx : L.Clears a x) :
    (L.test p m).ρ.Bound a x (K * Real.log (p : ℕ) * L.r x) := by
  refine ⟨hx, (L.rank_bound p m hx).trans ?_⟩
  rw [L.r_dil]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (log_nn _)) (L.nonneg _)

theorem pass_move (h : (L.test p m).ρ.Bound a (x-y) ε)
    (hy : (L.test p m).Pass a y s δ) : (L.test p m).Pass a x s (ε+δ) := by
  constructor
  · rw [← sub_add_cancel x y]
    exact Gauge.Bound.add ⟨h.clears, (L.proj_le _ _ h.clears).trans h.le⟩ hy.proj
  · rw [← sub_add_sub_cancel x y s]
    exact Gauge.Bound.add ⟨h.clears, (L.sub_le _ _ h.clears).trans h.le⟩ hy.at_sub

theorem strip_bound {a : ℕ} (hx : x ∈ L.A)
    (h : (L.test p (m+offset L.d a p)).ρ.Bound a x ε) : (L.test p m).ρ.Bound 0 x ε :=
  Gauge.bound_zero_iff.mpr ⟨hx, (L.strip _ _ _ hx).trans h.le⟩

private theorem unit_bound {g : Gauge L.toChart} {a : ℕ}
    (hg : ∀ {z}, z ∈ L.A → g.f z ≤ (L.test p m).ρ.f z)
    (hp : p ∉ bad L.d) (hx : x ∈ L.A) (h : g.Bound a x ε) :
    g.Bound 0 x ε := by
  have hc : (p : ℕ).Coprime L.d :=
    p.2.coprime_iff_not_dvd.mpr (fun hd => hp ((mem_bad _ _ L.pos).mpr hd))
  obtain ⟨b, hb, hb'⟩ := Nat.chineseRemainder (hc.pow m a) 1 0
  obtain ⟨z, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hb'
  have hr := L.residue p m hx hb.symm
  rw [one_smul, mul_comm, mul_smul, ← L.dil_nat] at hr
  let y := z • L.dil a x
  have hy : y ∈ L.A := nsmul_mem h.clears _
  refine Gauge.bound_zero_iff.mpr ⟨hx, ?_⟩
  rw [← sub_add_cancel x y]
  have hu := L.A.sub_mem hx hy
  exact (g.add hu hy).trans ((add_le_add ((hg hu).trans hr)
    ((g.nsmul z h.clears).trans h.le)).trans (zero_add ε).le)

theorem unit_pass {a : ℕ} (hp : p ∉ bad L.d) (hx : x ∈ L.A)
    (h : (L.test p m).Pass a x 1 ε) : (L.test p m).Pass 0 x 1 ε :=
  ⟨L.unit_bound (L.proj_le _ _) hp hx h.proj,
    L.unit_bound (L.sub_le _ _) hp (L.A.sub_mem hx L.A.one_mem) h.at_sub⟩

theorem divisible {a : ℕ} (hx : L.Clears 0 x)
    (h : ∀ p ∈ bad L.d, (L.test p (offset L.d a p)).ρ.Bound 0 x 0) :
    L.Clears (-(a:ℤ)) x := by
  have hc : L.Clears a (L.dil (-(a:ℤ)) x) := by
    rw [Chart.Clears, L.dil_dil, add_neg_cancel]
    exact hx
  refine (L.den_integral _).mpr (fun D hD => (L.den_clear D hD a hc).trans ?_)
  refine Finset.sum_nonpos (fun p hp => ?_)
  rw [L.dil_dil, add_neg_cancel]
  exact (h p hp).le

theorem den_small {a : ℕ} (hx : L.Clears a x) (hy : L.Clears 0 y)
    (h : ∀ p ∈ bad L.d, (L.test p (offset L.d a p)).ρ.Bound a (x-y) ε) :
    ∀ D ∈ L.den, D x ≤ (bad L.d).card * ε := by
  intro D hD
  have hyn := (L.den_integral y).mp ((L.zero_clears y).mp hy) D hD
  rw [← sub_add_cancel x y]
  refine (L.den_add D hD _ _).trans ((add_le_of_nonpos_right hyn).trans ?_)
  refine (L.den_clear D hD a (hx.sub (hy.mono (by omega)))).trans ?_
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (h p hp).le

theorem flag_limit (x : ℕ → R) (y : R)
    (h : Tendsto (fun n => L.r (y - x n)) atTop (𝓝 0))
    (hx : ∀ n, L.Holds (x n) 1) : L.Holds y 1 := by
  constructor
  · rw [← sub_eq_zero]
    refine L.faithful (ge_of_tendsto h (Eventually.of_forall fun n => ?_))
    rw [← (hx n).head, ← mul_sub]
    exact L.mul_right _ _
  · refine L.faithful (ge_of_tendsto h (Eventually.of_forall fun n => ?_))
    have t := L.mul_left (y - x n) L.u
    rw [sub_mul, (hx n).tail, sub_zero] at t
    exact t

end Lab


/-! ## Pointwise trials, recoveries and their coupling -/

/-- Sensors requested at trial scale v. -/
structure Ask (v : ℝ) (p : Nat.Primes) (m : ℕ) : Prop where
  prime : ((p : ℕ) : ℝ) ≤ v+2
  power : m ≤ ⌈Real.exp v⌉₊

theorem Ask.mono {v w : ℝ} {p : Nat.Primes} {m : ℕ} (h : Ask v p m)
    (hvw : v ≤ w) : Ask w p m :=
  ⟨h.prime.trans (add_le_add_left hvw _), h.power.trans (Nat.ceil_mono (Real.exp_le_exp.mpr hvw))⟩

structure Trial (L : Lab R) (v : ℕ → ℝ) where
  x : ℕ → R
  b : ℕ → ℕ
  clears : ∀ n, L.Clears (b n) (x n)
  flag : ∀ n, L.Holds (x n) 1
  pass : ∀ {n p m}, Ask (v n) p m →
    (L.test p m).Pass (b n) (x n) 1 (Real.exp (-v n))

structure Recovery (L : Lab R) where
  x : ℕ → R
  clears : ∀ n, L.Clears 0 (x n)
  flag : ∀ n, L.Holds (x n) 1
  pass : ∀ {n p m}, p ∈ bad L.d → m ≤ n →
    (L.test p m).Pass 0 (x n) 1 0

namespace Trial

variable {L : Lab R} {v : ℕ → ℝ} (T : Trial L v) (B : Recovery L)

def M (n : ℕ) : ℕ := 4*exps T.b n

/-- Recovery precision. -/
def kappa (n : ℕ) : ℕ := n + 1 + T.M (n+1)*L.d

theorem M_mono : Monotone T.M :=
  fun _ _ h => Nat.mul_le_mul_left _ (exps_monotone _ h)

theorem kappa_mono : Monotone T.kappa := fun _ _ h =>
  Nat.add_le_add (Nat.add_le_add_right h _)
    (Nat.mul_le_mul_right _ (T.M_mono (Nat.add_le_add_right h _)))

def localAt (n : ℕ) := B.x (T.kappa n)

def pair : Couple R := ⟨prep T.x, prep (T.localAt B)⟩

theorem holds_G (n : ℕ) : L.Holds ((T.pair B).G n) 1 :=
  (T.pair B).holds_G _ (L.holds_prep _ T.flag) (L.holds_prep _ fun _ => B.flag _) _

private theorem clears_local (n : ℕ) : L.Clears 0 (T.localAt B n) := B.clears _

private theorem pass_H {n : ℕ} {p : Nat.Primes} {m : ℕ}
    (hp : p ∈ bad L.d) (hm : m ≤ T.kappa n) :
    (L.test p m).Pass 0 ((T.pair B).H n) 1 0 := by
  have h := pass_prep (a := fun _ => 0) (n := n) (T.clears_local B) (B.pass hp hm)
  rw [exps_zero] at h
  exact h

theorem steps : (T.pair B).Steps L.toChart (exps T.b) := by
  have hh (n : ℕ) : L.Clears 0 ((T.pair B).H n) := by
    have h := clears_prep (a := fun _ => 0) (T.clears_local B) n
    rw [exps_zero] at h
    exact h
  refine ⟨exps_monotone _, clears_prep T.clears, hh, fun n => ?_⟩
  have ha : (4:ℤ)*exps T.b (n+1) = T.M (n+1) := by unfold M; simp
  rw [ha]
  refine L.divisible ((hh _).sub (hh _)) (fun p hp => ?_)
  have hm : offset L.d (T.M (n+1)) p ≤ T.kappa n :=
    (offset_le ..).trans (Nat.le_add_left _ _)
  have h := prep_diff (a := fun _ => 0) (n := n) (T.clears_local B)
    (B.pass hp hm) (B.pass hp (hm.trans (T.kappa_mono (Nat.le_succ n))))
  rw [exps_zero, add_zero, mul_zero] at h
  exact h

variable {n : ℕ} {p : Nat.Primes} {m : ℕ}

private theorem compare_G_J (h : Ask (v n) p m)
    (hp : p ∈ bad L.d) (hm : m ≤ T.kappa n) :
    (L.test p m).ρ.Bound (T.M n) ((T.pair B).G n - (T.pair B).J n)
      (4*Real.exp (-v n)) :=
  (T.steps B).compare_G_J (pass_prep T.clears (T.pass h)) (T.pass_H B hp hm)

private theorem hi_le (hm : m ≤ n) (p : Nat.Primes) :
    m + offset L.d (T.M n) p ≤ T.kappa n :=
  Nat.add_le_add (Nat.le_succ_of_le hm) ((offset_le ..).trans
    (Nat.mul_le_mul_right _ (T.M_mono (Nat.le_succ n))))

private theorem test_bound {y : R} (hy : y ∈ L.A)
    (h : Ask (v n) p (T.kappa n)) (hm : m ≤ n) :
    (L.test p m).Pass 0 y 1
      (T.kappa n * Real.log (p : ℕ) * L.r (y - (T.pair B).G n) + 4*Real.exp (-v n)) := by
  have steps := T.steps B
  have i := T.hi_le hm p
  have j : m ≤ T.kappa n := (Nat.le_add_right ..).trans i
  have cd : L.Clears (T.M n) (y - (T.pair B).G n) :=
    (((L.zero_clears y).mpr hy).mono (by omega)).sub (steps.clears_G n)
  by_cases hp : p ∈ bad L.d
  · have c := T.compare_G_J B ⟨h.prime, i.trans h.power⟩ hp i
    have b := (L.rank_small p i cd).add c
    rw [sub_add_sub_cancel] at b
    have yi := L.A.sub_mem hy ((L.zero_clears _).mp (steps.clears_J n))
    have bj := steps.pass_J (T.pass_H B hp j)
    simpa only [add_zero] using L.pass_move (L.strip_bound yi b) bj
  · have a : Ask (v n) p m := ⟨h.prime, j.trans h.power⟩
    have c := steps.pass_G (pass_prep T.clears (T.pass a))
    exact L.unit_pass hp hy (L.pass_move (L.rank_small p j cd)
      (c.weaken (by linarith [Real.exp_pos (-v n)])))

/-- Verification of the pointwise limit, assuming rank convergence fast
enough and convergence in each denominator gauge. -/
theorem limit {y : R} (hv : Tendsto v atTop atTop)
    (hk : ∀ᶠ n in atTop, T.kappa n ≤ ⌈Real.exp (v n)⌉₊)
    (hr : Tendsto (fun n => L.r (y - (T.pair B).G n)) atTop (𝓝 0))
    (hrk : Tendsto (fun n => T.kappa n * L.r (y - (T.pair B).G n)) atTop (𝓝 0))
    (hd : ∀ D ∈ L.den, Tendsto (fun n => D (y - (T.pair B).G n)) atTop (𝓝 0)) :
    y ∈ L.A ∧ L.Holds y 1 ∧ ∀ p' m', (L.test p' m').Pass 0 y 1 0 := by
  have ask (p' : Nat.Primes) : ∀ᶠ n in atTop, Ask (v n) p' (T.kappa n) := by
    filter_upwards [hk, hv.eventually (eventually_ge_atTop ((p' : ℕ) : ℝ))] with n h₁ h₂
    exact ⟨h₂.trans (le_add_of_nonneg_right (by norm_num)), h₁⟩
  have he : Tendsto (fun n => 4*Real.exp (-v n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hv).const_mul 4
  have all : ∀ᶠ n in atTop, ∀ p' ∈ bad L.d, Ask (v n) p' (T.kappa n) :=
    Finset.eventually_all _ |>.mpr (fun p' _ => ask p')
  have hy : y ∈ L.A := by
    refine (L.den_integral y).mpr (fun D hD => ?_)
    have bound := (hd D hD).add (he.const_mul ((bad L.d).card : ℝ))
    rw [mul_zero, add_zero] at bound
    refine ge_of_tendsto bound (all.mono fun n hn => ?_)
    have step := L.den_add D hD (y - (T.pair B).G n) ((T.pair B).G n)
    rw [sub_add_cancel] at step
    have hG : L.Clears (T.M n) _ := (T.steps B).clears_G n
    refine step.trans (add_le_add le_rfl (L.den_small hG ((T.steps B).clears_J n) ?_ D hD))
    intro p' hp
    have i := T.hi_le (Nat.zero_le n) p'
    rw [zero_add] at i
    exact T.compare_G_J B ⟨(hn p' hp).prime, i.trans (hn p' hp).power⟩ hp i
  refine ⟨hy, L.flag_limit _ _ hr (T.holds_G B), fun p' m' => ?_⟩
  have bound := (hrk.const_mul (Real.log (p' : ℕ))).add he
  rw [mul_zero, add_zero] at bound
  refine Test.Pass.of_tendsto bound ?_
  filter_upwards [ask p', eventually_ge_atTop m'] with n h hm
  rw [← mul_assoc, mul_comm (Real.log _)]
  exact T.test_bound B hy h hm

end Trial
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
