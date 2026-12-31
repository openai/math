module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Operands
public import OAI.MathematicalPhysics.NewtonianGravity.Level
import OAI.MathematicalPhysics.NewtonianGravity.Four.Metric
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Scheduler

open OAI.MathematicalPhysics.NewtonianGravity.One NC Filter Set
noncomputable section

@[expose] public section

variable {N : ℕ}

/-- Relevant inputs for a fixed oracle construction. -/
def good {d : ℕ} : Level d → Set ℝ
  | .joint E J => {centeredInput E J}
  | _ => univ

/-- A quota schedule `q` for each initial index `n`. Its increments are supported
on the active slots for tempo `t`. On slots tagged `w`, they sum to `u w`. -/
structure Pays {d : ℕ} (m : Mass (Fin N)) (l : Level d) (t : Tempo)
    (u : ℕ → ℝ) (q : ℕ → ℕ → ℝ) : Prop where
  quota (n : ℕ) : Quota (q n)
  mute (n k : ℕ) : t.band (n+k) = 0 → q n (k+1) = q n k
  tag (n w : ℕ) :
    HasSum (fun k => if t.tag (n+k) = w then q n (k+1) - q n k else 0) (u w)
  comp : Comp (volumeOracle m l) q
  robust : RobustCut m (good l) (fun _ => q)

end

attribute [local effective] comp_row

section

variable {N d : ℕ} {α : Type} {C : Ctx α}

variable {m : Mass (Fin N)}

/-! ## Tape on fixed operands -/

/-- At fixed oracle, we can work with a single true input having no dyadics.
The samples need not determine its long tape prefixes exactly. -/
structure Fixed (m : Mass (Fin N)) (l : Level d) (x : Input N) : Prop where
  non_dyadic (i) : ¬Dyadic (x i)
  comp : Comp (volumeOracle m l) x
  sample {α : Type} {C : Ctx α} {z : α → ℝ} :
    Sample C m (good l) z → ∀ i, HasSample C (fun _ => x i)
  trial {p : ℕ → Prop} :
    Comp (volumeOracle m l) p →
    ∃ T : Trial, ∀ n, p n ↔ ∃ s, T.accepts (tape x) n s

namespace FixedInput

theorem non_dyadic_third : ¬Dyadic (1/3) := by
  rintro ⟨n, z, h⟩
  rw [one_div, inv_mul_eq_iff_eq_mul₀ (by norm_num : (3 : ℝ) ≠ 0)] at h
  have h' : (2 : ℤ)^n = 3 * z := by exact_mod_cast h
  have hp : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have : (3 : ℤ) ∣ 2 := hp.dvd_of_dvd_pow ⟨z, h'⟩
  revert this
  decide

theorem offset (r : ℝ) : ∃ q : ℚ, ¬Dyadic (r + q) := by
  by_cases h : Dyadic r
  · obtain ⟨q, rfl⟩ := h.rational
    refine ⟨1/3 - q, ?_⟩
    rw [Rat.cast_sub, add_sub_cancel, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact non_dyadic_third
  · exact ⟨0, by rwa [Rat.cast_zero, add_zero]⟩

def extra : Level d → ℝ
  | .joint E J => E * ‖J‖ ^ 2
  | _ => 0

def raw (m : Mass (Fin N)) (l : Level d) : Input N :=
  Fin.cons (extra l) m

variable {l : Level d}

theorem comp_extra : Comp (volumeOracle m l) (extra l) := by
  cases l
  case joint => exact Comp.volumeOracle_Z ..
  all_goals change Comp _ (0 : ℝ); effective

theorem comp_raw (i) : Comp (volumeOracle m l) (raw m l i) := by
  cases i using Fin.cases with
  | zero => rw [raw, Fin.cons_zero]; exact comp_extra
  | succ i =>
    rw [raw, Fin.cons_succ]
    exact Comp.pi_iff.mp (Comp.volumeOracle_masses ..) i

theorem const_oracle [Rep α] (h : ∀ i, Comp 0 (fun _ : α => raw m l i)) :
    Comp 0 (fun _ : α => volumeOracle m l) := by
  have hm (i) : Comp 0 (fun _ : α => m i) := by
    simpa only [raw, Fin.cons_succ] using h i.succ
  cases l
  case joint E J =>
    have he : Comp 0 (fun _ : α => E * ‖J‖ ^ 2) := h 0
    exact (Comp.ojoin_op.comp (const_massOracle hm)).apply (const_code he)
  all_goals exact const_massOracle hm

theorem sample_shift {x : α → ℝ} (hx : HasSample C x) (q : ℚ) :
    HasSample C (fun a => x a + q) := by
  obtain ⟨p, hp, he⟩ := hx
  exact ⟨_, hp.add (.ratCast q), by simpa only [add_sub_add_right_eq_sub] using he⟩

theorem sample_extra {z : α → ℝ} (h : Sample C m (good l) z) :
    HasSample C (fun _ => extra l) := by
  cases l
  case joint E J =>
    obtain ⟨q, hq, he⟩ := h.invariant
    refine ⟨_, hq.sub (.ofNat 2), ?_⟩
    filter_upwards [h.good, he] with a ha he
    rw [show z a = centeredInput E J from ha, centeredInput] at he
    rw [extra, sub_sub_eq_add_sub]
    exact he
  all_goals
    change HasSample _ (fun _ => 0)
    rw [← Rat.cast_zero]
    exact sample_rational _

theorem sample_raw {z : α → ℝ} (h : Sample C m (good l) z) (i) :
    HasSample C (fun _ => raw m l i) := by
  cases i using Fin.cases with
  | zero => rw [raw, Fin.cons_zero]; exact sample_extra h
  | succ i => rw [raw, Fin.cons_succ]; exact h.mass i

end FixedInput

open FixedInput in
theorem fixed (m : Mass (Fin N)) (l : Level d) : ∃ x, Fixed m l x := by
  choose q hq using fun i => offset (raw m l i)
  let x : Input N := fun i => raw m l i + q i
  refine ⟨x, hq, ?_, ?_, ?_⟩
  · refine Comp.pi_iff.mpr fun i => ?_
    unfold x
    have := comp_raw (m := m) (l := l) i
    effective
  · intro _ _ _ h i
    exact sample_shift (sample_raw h i) _
  · intro p hp
    let D : Set Ghost := {tape x}
    have hraw (i) : Comp 0 (fun _ : D => raw m l i) := by
      -- Read the shifted coordinate with integer-part advice.
      let a := ⌊x i⌋
      have hc : Comp 0 (fun t : D => a + fraction (row i t.val) - q i) := by effective
      refine hc.congr fun t => ?_
      rw [show t.val = tape x from t.property, row_tape, fraction_binary]
      dsimp only [a, x]
      rw [Int.floor_add_fract, add_sub_cancel_right]
    obtain ⟨T, hT⟩ := trial (discharge hp (const_oracle hraw))
    exact ⟨T, hT ⟨tape x, rfl⟩⟩

end

namespace Payment

open Finset
open scoped Topology

variable {N D : ℕ}

/-! ## Lower thresholds -/

/-- Enumerate nonnegative rational tests. -/
def value (d : ℕ) : ℚ := d.unpair.1 / (d.unpair.2 : ℚ)

theorem value_nonneg (d : ℕ) : 0 ≤ value d := by unfold value; positivity

theorem exists_value (r : ℚ) (hr : 0 ≤ r) : ∃ d, value d = r := by
  refine ⟨Nat.pair r.num.toNat r.den, ?_⟩
  rw [value, Nat.unpair_pair, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr),
    Rat.num_div_den]

variable (T : Trial)

section
variable (x : Input N)

section
variable (w : ℕ)

def margin (s : ℕ) : ℝ :=
  univ.inf' univ_nonempty (fun i => Grid.margin (x i) s)

open Classical in
def test (d s : ℕ) : ℝ :=
  if T.accepts (tape x) (Nat.pair w d) s then (value d : ℝ) else 0

/-- A bid based on one test. To cope with the inexact operands, we cap by
`k * margin` at exactly the precision of the trial used. -/
def bid (k d s : ℕ) : ℝ :=
  min (test T x w d s) (k * margin x s)

/-- Best available threshold at stage `k`. -/
def high (k : ℕ) : ℝ :=
  (range (k+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    (fun p => bid T x w k p.unpair.1 p.unpair.2)

theorem margin_nn (s : ℕ) : 0 ≤ margin x s := le_inf' _ _ (fun _ _ => Grid.nonneg ..)

open Classical in
theorem test_nn (d s) : 0 ≤ test T x w d s :=
  ite_nonneg (Rat.cast_nonneg.mpr (value_nonneg d)) le_rfl

theorem bid_nn (k d s) : 0 ≤ bid T x w k d s :=
  le_min (test_nn ..) (mul_nonneg (Nat.cast_nonneg k) (margin_nn ..))

theorem le_high {k p : ℕ} (hp : p ∈ range (k+1)) :
    bid T x w k p.unpair.1 p.unpair.2 ≤ high T x w k :=
  le_sup' (fun p : ℕ => bid T x w k p.unpair.1 p.unpair.2) hp

theorem high_nn (k) : 0 ≤ high T x w k :=
  (bid_nn ..).trans (le_high _ _ _ (mem_range.mpr (Nat.zero_lt_succ k)))

theorem high_zero : high T x w 0 = 0 :=
  le_antisymm (sup'_le _ _ fun _ _ =>
    min_le_of_right_le (by rw [Nat.cast_zero, zero_mul])) (high_nn ..)

theorem high_mono : Monotone (high T x w) :=
  fun _ _ h => sup'_le _ _ fun _ hp =>
    (min_le_min le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (margin_nn ..))).trans
        (le_high _ _ _ (range_mono (Nat.succ_le_succ h) hp))

end

/-- Correctness is only required on the true input. -/
structure Sound (T : Trial) (x : Input N) (u : ℕ → ℝ) : Prop where
  margin_pos : ∀ s, 0 < margin x s
  nonneg : ∀ w, 0 ≤ u w
  spec : ∀ w d, (value d : ℝ) < u w ↔ ∃ s, T.accepts (tape x) (Nat.pair w d) s

variable {u : ℕ → ℝ}
variable {T x}

theorem Sound.high_le (h : Sound T x u) (w k) : high T x w k ≤ u w := by
  refine sup'_le _ _ fun p _ => min_le_of_left_le ?_
  unfold test
  split
  · rename_i he
    exact ((h.spec _ _).mpr ⟨_, he⟩).le
  · exact h.nonneg _

theorem Sound.limit (h : Sound T x u) (w) : Tendsto (high T x w) atTop (𝓝 (u w)) := by
  refine tendsto_order.mpr ⟨?_, fun _ hb => Eventually.of_forall fun _ =>
    (h.high_le _ _).trans_lt hb⟩
  intro a ha
  rcases lt_or_ge a 0 with ha'|ha'
  · exact Eventually.of_forall fun _ => ha'.trans_le (high_nn ..)
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn ha
  obtain ⟨d, rfl⟩ := exists_value r (Rat.cast_nonneg.mp (ha'.trans hr.le))
  obtain ⟨s, hs⟩ := (h.spec w d).mp hr'
  have hm : Tendsto (fun k : ℕ => k * margin x s) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (h.margin_pos s)
  filter_upwards [eventually_ge_atTop (Nat.pair d s), hm.eventually (eventually_gt_atTop a)]
    with k hk hm
  apply lt_of_lt_of_le _ (le_high T x w (mem_range.mpr (Nat.lt_succ_of_le hk)))
  rw [Nat.unpair_pair, bid, test, ite_eq_left hs]
  exact lt_min hr hm

/-! ## Variation of bids -/

theorem margin_le (x : Input N) (s i) : margin x s ≤ Grid.margin (x i) s :=
  inf'_le _ (mem_univ i)

variable (T) {y : Input N} {δ : ℝ}

theorem margin_close (h : ∀ i, |x i - y i| ≤ δ) (s) :
    margin x s ≤ margin y s + δ := by
  refine sub_le_iff_le_add.mp (le_inf' _ _ fun i _ => sub_le_iff_le_add.mpr ?_)
  exact (margin_le _ _ i).trans (sub_le_iff_le_add'.mp
    ((le_abs_self _).trans ((Grid.variation ..).trans (h i))))

open Classical in
theorem bid_close (h : ∀ i, |x i - y i| ≤ δ) (w k d s) :
    bid T x w k d s ≤ bid T y w k d s + k * δ := by
  rcases le_or_gt (margin x s) δ with hlo|hhi
  · exact min_le_of_right_le ((mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_left (bid_nn ..)))
  · have bits := tape_agree (fun i => (h i).trans_lt (hhi.trans_le (margin_le _ _ i)))
    have same : test T x w d s = test T y w d s :=
      if_congr (T.congr bits) rfl rfl
    rw [bid, bid, ← min_add_add_right, same, ← mul_add]
    have hδ := (abs_nonneg _).trans (h 0)
    exact min_le_min (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ))
      (mul_le_mul_of_nonneg_left (margin_close h s) (Nat.cast_nonneg _))

theorem high_close (h : ∀ i, |x i - y i| ≤ δ) (w k) :
    high T x w k ≤ high T y w k + k * δ :=
  sup'_le _ _ fun _ hp =>
    (bid_close T h ..).trans (add_le_add (le_high _ _ _ hp) le_rfl)

/-! ## Paying according to tempo -/

variable (x) (t : Tempo)

/-- Visits for tag `w`. Only count visits from stage `w` on. -/
def visits (n w k : ℕ) : ℕ :=
  ∑ i ∈ range k, if t.band (n+i) ≠ 0 ∧ t.tag (n+i) = w ∧ w ≤ i then 1 else 0

theorem visits_succ (n w k) : visits t n w (k+1) = visits t n w k +
    (if t.band (n+k) ≠ 0 ∧ t.tag (n+k) = w ∧ w ≤ k then 1 else 0) :=
  sum_range_succ _ _

theorem visits_zero (n w k) (h : k ≤ w) : visits t n w k = 0 :=
  sum_eq_zero fun _ hi => ite_eq_right fun ha => ((mem_range.mp hi).trans_le h).not_ge ha.2.2

theorem visits_mono (n w) : Monotone (visits t n w) :=
  monotone_nat_of_le_succ fun k => by rw [visits_succ]; exact Nat.le_add_right ..

theorem visits_le (n w k) : visits t n w k ≤ k := by
  refine (sum_le_card_nsmul _ _ 1 ?_).trans (by simp)
  intros
  split
  · exact le_rfl
  · exact zero_le_one

theorem visits_limit (n w) : Tendsto (visits t n w) atTop atTop := by
  apply (visits_mono ..).tendsto_atTop_atTop
  intro b
  induction b with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨i, hi, he, hl⟩ := frequently_atTop.mp (t.frequently_tag w) (n + max k w)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right n _).trans hi)
    obtain ⟨hk', hw⟩ := max_le_iff.mp (Nat.le_of_add_le_add_left hi)
    refine ⟨j+1, ?_⟩
    rw [visits_succ, ite_eq_left ⟨he.ne', hl, hw⟩]
    exact Nat.succ_le_succ (hk.trans (visits_mono _ _ _ hk'))

def pay (n w k : ℕ) : ℝ :=
  high T x w (visits t n w k)

/-- Total paid so far. -/
def total (n k : ℕ) : ℝ := ∑ w ∈ range k, pay T x t n w k

theorem pay_zero (n w k) (h : k ≤ w) : pay T x t n w k = 0 := by
  rw [pay, visits_zero _ _ _ _ h, high_zero]

theorem pay_mono (n w) : Monotone (pay T x t n w) :=
  (high_mono ..).comp (visits_mono ..)

theorem across (n k) : HasSum (fun w => pay T x t n w k) (total T x t n k) :=
  hasSum_sum_of_ne_finset_zero (fun _ hw => pay_zero _ _ _ _ _ _
    (le_of_not_gt (fun h => hw (mem_range.mpr h))))

theorem dormant (n k w) (h : t.band (n+k) = 0 ∨ t.tag (n+k) ≠ w) :
    pay T x t n w (k+1) - pay T x t n w k = 0 := by
  unfold pay
  rw [visits_succ, ite_eq_right, add_zero, sub_self]
  exact fun ha => h.elim ha.1 (fun h => h ha.2.1)

theorem diff (n k w) :
    (if t.tag (n+k) = w then total T x t n (k+1) - total T x t n k else 0) =
      pay T x t n w (k+1) - pay T x t n w k := by
  split
  · subst w
    apply ((across ..).sub (across ..)).unique
    exact hasSum_single _ (fun _ hw => dormant _ _ _ _ _ _ (.inr hw.symm))
  · rename_i h
    exact (dormant _ _ _ _ _ _ (.inr h)).symm

theorem mute (n k) (h : t.band (n+k) = 0) :
    total T x t n (k+1) = total T x t n k := by
  have e := diff T x t n k (t.tag (n+k))
  rw [ite_eq_left rfl, dormant _ _ _ _ _ _ (.inl h)] at e
  exact sub_eq_zero.mp e

variable {T x}

theorem Sound.quota (h : Sound T x u) {s : ℝ} (hs : s ≤ 1) (hu : HasSum u s) (n) :
    Quota (total T x t n) where
  mono _ _ hk := hasSum_le (fun _ => pay_mono _ _ _ _ _ hk) (across ..) (across ..)
  le_one _ := (hasSum_le (fun _ => h.high_le ..) (across ..) hu).trans hs
  zero := sum_range_zero _

theorem Sound.tag (h : Sound T x u) (n w) :
    HasSum (fun k => if t.tag (n+k) = w then total T x t n (k+1) - total T x t n k else 0)
      (u w) := by
  simp only [diff]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ =>
    sub_nonneg.mpr (pay_mono _ _ _ _ _ (Nat.le_succ _)))]
  simp only [sum_range_sub, pay_zero _ _ _ _ _ _ (Nat.zero_le _), sub_zero]
  exact (h.limit w).comp (visits_limit t n w)

variable (T)

theorem total_close (h : ∀ i, |x i - y i| ≤ δ) (n k) :
    |total T x t n k - total T y t n k| ≤ (k * k) * δ := by
  have hδ := (abs_nonneg _).trans (h 0)
  rw [total, total, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (k * δ) ?_).trans ?_)
  · intro w _
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (visits_le t n w k)) hδ)
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (high_close T h ..),
      sub_le_iff_le_add'.mpr (high_close T (fun i => (abs_sub_comm ..).trans_le (h i)) ..)⟩
  · rw [card_range, nsmul_eq_mul, mul_assoc]

/-! ## Computability on true inputs -/

variable {o : Oracle} {α : Type}

section
variable [Rep α] {ι : Type} [Rep ι] [Disc ι] {s : α → Finset ι} {f : α → ι → ℝ}

theorem comp_sup (hs : Comp o s) (hf : Comp o f)
    (hne : ∀ a, (s a).Nonempty) :
    Comp o (fun a => (s a).sup' (hne a) (f a)) :=
  Comp.of_cuts
    (Comp.of_iff₂ (fun _ _ => real_lower.trans (lt_sup'_iff _)) (by effective))
    (Comp.of_iff₂ (fun _ _ => real_upper.trans (sup'_lt_iff _)) (by effective))

theorem comp_inf (hs : Comp o s) (hf : Comp o f)
    (hne : ∀ a, (s a).Nonempty) :
    Comp o (fun a => (s a).inf' (hne a) (f a)) :=
  Comp.of_cuts
    (Comp.of_iff₂ (fun _ _ => real_lower.trans (lt_inf'_iff _)) (by effective))
    (Comp.of_iff₂ (fun _ _ => real_upper.trans (inf'_lt_iff _)) (by effective))
end

@[local effective] theorem comp_value : Comp o value := by unfold value; effective

attribute [local effective] comp_sup comp_inf

theorem comp_margin (hx : Comp o x) (hd : ∀ i, ¬Dyadic (x i)) :
    Comp o (margin x) := by
  have : Comp o (fun (s : ℕ) i => ⌊x i * 2 ^ s⌋) :=
    Comp.curry (Comp.comp_floor (by effective) (fun a z he => hd a.2 ⟨a.1, z, he⟩))
  unfold margin Grid.margin
  effective
  all_goals exact fun _ => pow_ne_zero _ two_ne_zero

theorem comp_total (hx : Comp o x) (hd : ∀ i, ¬Dyadic (x i)) :
    Comp o (total T x t) := by
  have htape := tape_comp hx
  have hT := T.comp.lift (o := o)
  have hm := comp_margin hx hd
  have hb : Comp o (bid T x) := by unfold bid test; effective
  unfold total pay high visits
  effective

variable {m : Mass (Fin N)} {l : Level D}

theorem obtain_trial (h : Fixed m l x) (hn : ∀ w, 0 ≤ u w)
    (hu : Comp (volumeOracle m l) (fun w => lower (u w))) : ∃ T, Sound T x u := by
  have hp : Comp (volumeOracle m l)
      (fun i : ℕ => lower (u i.unpair.1) (value i.unpair.2)) := by effective
  obtain ⟨T, hT⟩ := h.trial hp
  refine ⟨T, ?_, hn, ?_⟩
  · exact fun _ => (lt_inf'_iff _).mpr (fun _ _ => Grid.pos (h.non_dyadic _) _)
  · intro w d
    simpa only [Nat.unpair_pair, real_lower] using hT (Nat.pair w d)

end

/-! ## NC on sampled inputs -/

variable (t : Tempo) {α : Type} {C : Ctx α} {n k : α → ℕ}

section
variable {x : α → Input N} {d w s : α → ℕ}

attribute [local nc] runs_pair Trial.runs

@[local nc] theorem runs_unpair (hn : Runs .nc C n) (bn : C.Poly n) :
    Runs .nc C (fun a => (n a).unpair) := by
  have hs : Runs .nc C (fun a => (n a).sqrt) :=
    hn.succ.of_unique bn.succ (p := fun a i => i*i ≤ n a ∧ n a < (i+1)*(i+1)) (by nc)
      (Eventually.of_forall fun _ => ⟨Nat.lt_succ_of_le (Nat.sqrt_le_self _),
        Nat.eq_sqrt.mp rfl, fun _ _ => Nat.eq_sqrt.mpr⟩)
  unfold Nat.unpair
  nc

theorem runs_bid (hx : ∀ i, RunsQ .nc C (fun a => x a i))
    (hw : Runs .nc C w) (hk : Runs .nc C k)
    (hd : Runs .nc C d) (bd : C.Poly d) (hs : Runs .nc C s) (bs : C.Poly s) :
    RunsQ .nc C (fun a => bid T (x a) (w a) (k a) (d a) (s a)) := by
  have ht : Each .nc C s (fun a => tape (x a)) := tape_each hx bs
  unfold bid test value margin Grid.margin
  simp only [Rat.cast_div, Rat.cast_natCast]
  nc

theorem runs_high (hx : ∀ i, RunsQ .nc C (fun a => x a i))
    (hw : Runs .nc C w) (hk : Runs .nc C k) (bk : C.Poly k) :
    RunsQ .nc C (fun a => high T (x a) (w a) (k a)) := by
  apply RunsQ.sup'_range hk.succ bk.succ
  intro _ _ _ e p hp hb
  have bp := (e.poly bk).mono (hb.mono fun _ => Nat.le_of_lt_succ)
  have h := runs_unpair hp bp
  exact runs_bid T (fun i => (hx i).lift e) (hw.lift e) (hk.lift e)
    h.fst (bp.mono (Eventually.of_forall fun _ => Nat.unpair_left_le _))
    h.snd (bp.mono (Eventually.of_forall fun _ => Nat.unpair_right_le _))

theorem runs_visits (hn : Runs .nc C n) (hw : Runs .nc C w)
    (hk : Runs .nc C k) (bk : C.Poly k) :
    Runs .nc C (fun a => visits t (n a) (w a) (k a)) := by
  unfold visits
  nc

theorem runs_total (hx : ∀ i, RunsQ .nc C (fun a => x a i))
    (hn : Runs .nc C n) (hk : Runs .nc C k) (bk : C.Poly k) :
    RunsQ .nc C (fun a => total T (x a) t (n a) (k a)) := by
  apply RunsQ.sum_range hk bk
  intro _ _ _ e w hw _
  exact runs_high T (fun i => (hx i).lift e) hw
    (runs_visits t (hn.lift e) hw (hk.lift e) (e.poly bk))
    ((e.poly bk).mono (Eventually.of_forall fun _ => visits_le ..))

end

/-! ## Robustness and final assembly -/

theorem tolerance (hn : C.Poly n) (hk : C.Poly k) (ht : Tendsto C.n C.l atTop) :
    ∀ᶠ a in C.l, ((k a : ℝ) * k a) * (2 ^ (C.n a).sqrt)⁻¹ ≤
      (((n a : ℝ) + k a + 1) ^ 100)⁻¹ := by
  have hb : C.Poly (fun a => (k a * k a) * (n a + k a + 1)^100) := by nc
  filter_upwards [polylog_le_sqrt hb.size_polylog ht] with a ha
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos zero_lt_two _) (by positivity),
    one_mul]
  exact_mod_cast (Nat.size_le.mp ha).le

theorem robust {m : Mass (Fin N)} {l : Level D} {x : Input N} (h : Fixed m l x) :
    RobustCut m (good l) (fun _ => total T x t) := by
  intro α C z n k hsample hn hk
  obtain ⟨y, hy, he⟩ := sample_all (h.sample hsample)
  refine ⟨_, runs_total T t hy hn.runs hk.runs hk.poly, ?_⟩
  filter_upwards [he, tolerance hn.poly hk.poly hsample.tendsto] with a he hb
  exact (total_close T t he ..).trans hb

end Payment
end

open Payment in
/-- Realize tag masses computably exhausted from below at fixed oracle. -/
public theorem cuts {N d : ℕ} {m : Mass (Fin N)} (l : Level d) (t : Tempo) (u : ℕ → ℝ)
    (hn : ∀ w, 0 ≤ u w) (hsum : ∃ s ≤ 1, HasSum u s)
    (hu : Comp (volumeOracle m l) (fun w => lower (u w))) :
    ∃ q, Pays m l t u q := by
  obtain ⟨s, hs, hsum⟩ := hsum
  obtain ⟨x, hx⟩ := fixed m l
  obtain ⟨T, h⟩ := obtain_trial hx hn hu
  exact ⟨total T x t, h.quota t hs hsum, mute T x t, h.tag t,
    comp_total T t hx.comp hx.non_dyadic, robust T t hx⟩

end OAI.MathematicalPhysics.NewtonianGravity.Four.Scheduler
