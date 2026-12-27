module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Time

/-!
# The phase circle

Given two different bearings we can choose ordered speeds whose ratio
is non-integral (by primality), and a prism of intervals.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology Set

open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

open Phase Topology

abbrev Wheel (p : Nat.Primes) := AddCircle (period p)

def turn (p : Nat.Primes) : ℝ → Wheel p := fun x => (x : AddCircle (period p))


scoped instance wheel_pos (p : Nat.Primes) : Fact (0 < period p) := ⟨period_pos p⟩

def rep (p : Nat.Primes) : Wheel p → ℝ :=
  fun x => AddCircle.measurableEquivIco (period p) 0 x

lemma measurable_rep (p) : Measurable (rep p) :=
  (AddCircle.measurableEquivIco (period p) 0).measurable.subtype_val

lemma turn_rep (x : Wheel p) : turn p (rep p x) = x :=
  (AddCircle.equivIco _ 0).symm_apply_apply x

lemma rep_range (x : Wheel p) : rep p x ∈ Ico 0 (period p) := by
  simpa using! (AddCircle.equivIco _ 0 x).property

def bearing (p : Nat.Primes) (q : ℝ) := turn p (-Real.log q)


lemma turn_eq (p : Nat.Primes) (x y) :
    turn p x = turn p y ↔ ∃ n : ℤ, n * (period p : ℝ) = x-y := by
  rw [turn,turn,←sub_eq_zero,←AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  simp

lemma bearing_eq {q s} (hq : 0 < q) (hs : 0 < s) :
    bearing p q = bearing p s ↔ ∃ j : ℤ, (p:ℝ)^j*q = s := by
  rw [bearing,bearing,turn_eq]
  refine exists_congr fun j => ?_
  have hd := zpow_pos (prime_pos p) j
  rw [← (Real.log_injOn_pos.eq_iff (mem_Ioi.mpr (mul_pos hd hq)) (mem_Ioi.mpr hs)),
    Real.log_mul hd.ne' hq.ne',Real.log_zpow,period]
  constructor <;> intro h <;> linarith

lemma bearing_wave (p : Nat.Primes) (j x) : bearing p (wave p j x) = turn p x := by
  rw [bearing,wave,Real.log_mul (zpow_pos (prime_pos p) j).ne' (Real.exp_pos _).ne',
    Real.log_zpow,Real.log_exp,turn_eq]
  exact ⟨-j, by simp [period]⟩


lemma bearing_shift {q} (hq : 0 < q) (j : ℤ) :
    bearing p ((p:ℝ)^j*q) = bearing p q :=
  ((bearing_eq hq (mul_pos (zpow_pos (prime_pos p) _) hq)).mpr ⟨j,rfl⟩).symm

def station (p : Nat.Primes) (l r) := bearing p '' Icc l r

lemma closed_station {l r} (hl : 0 < l) : IsClosed (station p l r) := by
  refine (isCompact_Icc.image_of_continuousOn ?_).isClosed
  exact (AddCircle.continuous_mk' _).comp_continuousOn
    ((continuousOn_id.log (fun _ hx => (hl.trans_le hx.1).ne')).neg)

lemma interior_station {l r} (hl : 0 < l) {q} (hq : q ∈ Ioo l r) :
    bearing p q ∈ interior (station p l r) := by
  let f := fun x : ℝ => Real.exp (-x)
  have hg : Icc l r ∈ 𝓝 (f (-Real.log q)) := by
    simpa [f,Real.exp_log (hl.trans hq.1)] using Icc_mem_nhds hq.1 hq.2
  rw [mem_interior_iff_mem_nhds,bearing]
  have h : IsOpenMap (turn p) := QuotientAddGroup.isOpenMap_coe
  refine mem_of_superset (h.image_mem_nhds
    ((show Continuous f by fun_prop).continuousAt.preimage_mem_nhds hg)) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨f x,hx,by simp [bearing,f]⟩


lemma exists_bearing (x : Wheel p) : ∃ q, 0 < q ∧ bearing p q = x :=
  ⟨_,wave_pos p 0 _,(bearing_wave ..).trans (turn_rep x)⟩

/-- Ordered pair of speeds with a large nonintegral gap. -/
def Gap (cap : ℝ) (x y : Wheel p) :=
  ∃ q r : ℝ, ∃ m : ℕ, bearing p q = x ∧ bearing p r = y ∧
  0 < q ∧ q < r ∧ m*q < r ∧ r - m*q < q-cap

private lemma gap_of {q r : ℝ} (hq : 0 < q) (hr : q < r)
    (h : ∀ m : ℕ, m*q ≠ r) (cap) : Gap cap (bearing p q) (bearing p r) := by
  let m := ⌊r/q⌋₊
  have hr0 := hq.trans hr
  have hl : m*q < r :=
    lt_of_le_of_ne ((le_div_iff₀ hq).mp (Nat.floor_le (by positivity))) (h m)
  have hu : r < (m+1)*q := (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (cap/((m+1)*q-r)) (prime_large p)
  have hk' := (div_lt_iff₀ (by linarith)).mp hk
  have hd := pow_pos (prime_pos p) k

  refine ⟨p^k*q,p^k*r,m,by simpa using bearing_shift hq k,by simpa using bearing_shift hr0 k,
    by positivity,by gcongr,?_,by linarith⟩
  rw [mul_left_comm]; gcongr

private lemma order_pair {q r : ℝ} (hq : 0 < q) (hr : q < r) (hp : r < p*q)
    (cap) : Gap cap (bearing p q) (bearing p r) ∨ Gap cap (bearing p r) (bearing p q) := by
  by_cases h : ∃ m : ℕ, m*q = r
  · right
    rw [← bearing_shift hq 1,zpow_one]
    refine gap_of (hq.trans hr) hp ?_ cap
    obtain ⟨m,rfl⟩ := h
    intro n hn
    have e : (p:ℝ) = m*n := mul_right_cancel₀ hq.ne' (by rw [← hn];ring)
    rcases p.prop.eq_one_or_self_of_dvd m ⟨n, by exact_mod_cast e⟩ with rfl | rfl
    · simp at hr
    · simp at hp
  exact .inl (gap_of hq hr (not_exists.mp h) cap)

lemma gap_pair {x y : Wheel p} (ne : x ≠ y) (cap) : Gap cap x y ∨ Gap cap y x := by
  obtain ⟨q,hq,rfl⟩ := exists_bearing x
  obtain ⟨r,hr,rfl⟩ := exists_bearing y
  obtain ⟨n,hl,hu⟩ := exists_mem_Ico_zpow (div_pos hr hq) (prime_large p)
  rw [← bearing_shift hq n] at *
  refine order_pair (mul_pos (zpow_pos (prime_pos p) _) hq)
    (lt_of_le_of_ne ((le_div_iff₀ hq).mp hl) (ne_of_apply_ne _ ne)) ?_ cap
  simpa [zpow_add_one₀ (prime_pos p).ne',mul_left_comm,mul_assoc] using (div_lt_iff₀ hq).mp hu


structure Prism (cap : ℝ) where
  q : ℝ
  r : ℝ
  m : ℕ
  d : ℝ
  positive : 0 < d
  small : d < q
  order : q < r
  gap : m*(q+d)+d < r-d
  width : (r+d+d) - (m*(q-d)) < q-cap

lemma Gap.prism {x y : Wheel p} {cap} (h : Gap cap x y) :
    ∃ P : Prism cap, bearing p P.q = x ∧ bearing p P.r = y := by
  obtain ⟨q,r,m,rfl,rfl,hq,hr,hg,hw⟩ := h
  have hi : ∀ᶠ d : ℝ in 𝓝 0, m*(q+d)+d < r-d :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  have hi' : ∀ᶠ d : ℝ in 𝓝 0, r+d+d-m*(q-d) < q-cap :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  obtain ⟨d,⟨hd,hd'⟩,h1,h2⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo 0 q from
    Ioo_mem_nhdsGT hq).and ((hi.and hi').filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨⟨q,r,m,d,hd,hd',hr,h1,h2⟩,rfl,rfl⟩


namespace Prism

variable {cap : ℝ} (P : Prism cap)

def lane (n : ℕ) : NonemptyInterval ℝ :=
  ⟨(n*(P.q-P.d),n*(P.q+P.d)+P.d), by
    nlinarith [P.positive,Nat.cast_nonneg (α := ℝ) n]⟩


def left := P.lane P.m

def right : NonemptyInterval ℝ :=
  ⟨(P.r-P.d,P.r+P.d+P.d), by linarith [P.positive]⟩

def goal : NonemptyInterval ℝ :=
  ⟨(P.left.fst,P.right.snd), P.left.fst_le_snd.trans (P.gap.le.trans P.right.fst_le_snd)⟩

lemma left_le : P.left ≤ P.goal := ⟨le_rfl,P.gap.le.trans P.right.fst_le_snd⟩
lemma right_le : P.right ≤ P.goal := ⟨P.left.fst_le_snd.trans P.gap.le,le_rfl⟩

lemma q_pos : 0 < P.q := P.positive.trans P.small
lemma r_pos : 0 < P.r := P.q_pos.trans P.order

lemma floor_lane (n) : 0 ≤ (P.lane n).fst :=
  mul_nonneg (by positivity) (sub_nonneg.mpr P.small.le)

lemma lane_length (n) : (P.lane n).length = n*(2*P.d)+P.d := by
  simp [NonemptyInterval.length,lane]; ring

lemma lane_ok {n} (hn : n ≤ P.m) : (P.lane n).length ≤ P.goal.length := by
  refine le_trans ?_ (length_mono P.left_le)
  have := P.positive
  rw [left,lane_length,lane_length]; gcongr

variable {u : Pitch}

lemma fits (hu : P.goal.snd ≤ u.aperture) : P.goal ≤ u.span :=
  ⟨P.floor_lane P.m,hu⟩


lemma lane_le (hu : P.goal ≤ u.span) {n} (hn : n ≤ P.m) : P.lane n ≤ u.span := by
  refine ⟨P.floor_lane n, le_trans ?_ (P.left_le.trans hu).2⟩
  have := P.q_pos
  have := P.positive
  change _*(_+_) + _ ≤ _*(_+_) + _
  gcongr

lemma lane_zero (hu : P.goal ≤ u.span) : P.lane 0 = u.head P.d := by
  have hd : P.d ≤ u.aperture := by
    simpa [lane] using (P.lane_le hu (Nat.zero_le _)).2
  ext <;> simp [lane,u.clip_eq P.positive.le hd]

end Prism
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
