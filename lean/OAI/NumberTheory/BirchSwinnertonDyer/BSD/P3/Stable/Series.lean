module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Excision
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Profile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Result
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Filter Topology Common Raw SharedCat P4

variable (C : Context) {S : Finset Nat.Primes} (M : FRep (GalS ℚ S))

/-- Alternating partial sum in degrees 0..m-1. -/
def alternation (m : ℕ) :=
  ∑ i ∈ Finset.range m, (-1 : ℝ)^i * load C M i

/-- Rate for the Euler series (zero rate means entire convergence).
And it vanishes at -1. We use the stronger formulation with the rate
also bounding the partial sums. -/
structure Drops (r : ℝ) : Prop where
  nn : 0 ≤ r
  lt : r < 1
  tail (ε : ℝ) (h : ε ∈ Set.Ioo r 1) :
    ∀ᶠ m in atTop, |alternation C M m| ≤ ε^m

variable {C M} {r : ℝ}

lemma Drops.coeff (h : Drops C M r) {ε : ℝ} (e : ε ∈ Set.Ioo r 1) :
    ∀ᶠ m : ℕ in atTop, |load C M m| ≤ 2*ε^m := by
  filter_upwards [h.tail _ e,(tendsto_add_atTop_nat 1).eventually (h.tail _ e)] with m x y

  have d : (-1 : ℝ)^m * load C M m = alternation C M (m+1) - alternation C M m := by
    simp [alternation,Finset.sum_range_succ]
  have b := (abs_sub _ _).trans (add_le_add y x)
  rw [← d, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at b
  exact b.trans (by
    have : 0 ≤ ε := h.nn.trans e.1.le
    rw [two_mul,pow_succ]
    gcongr
    exact mul_le_of_le_one_right (by positivity) e.2.le)

/-- Absolute convergence bound (take x=|z|). -/
lemma Drops.summable (h : Drops C M r) (x : ℝ) (hx : |x| * r < 1) :
    Summable (fun n : ℕ => x^n * load C M n) := by
  obtain ⟨ε,e,le⟩ : ∃ ε ∈ Set.Ioo r 1, |x| * ε < 1 := by
    apply Filter.Eventually.exists (f := 𝓝[>] r)
    exact (eventually_mem_set.mpr (Ioo_mem_nhdsGT h.lt)).and
      ((continuousWithinAt_const.mul continuousWithinAt_id).tendsto.eventually
        (gt_mem_nhds hx))
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (mul_nonneg (abs_nonneg _) (h.nn.trans e.1.le)) le).mul_left 2)
  filter_upwards [h.coeff e] with n u
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left u (by positivity)

theorem Drops.euler (h : Drops C M r) :
    HasSum (fun n : ℕ => (-1:ℝ)^n * load C M n) 0 := by
  obtain ⟨ε,a,b⟩ := exists_between h.lt
  rw [(h.summable _ (by simpa using h.lt)).hasSum_iff_tendsto_nat]
  exact squeeze_zero_norm' (by simpa [alternation] using h.tail ε ⟨a,b⟩)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (h.nn.trans a.le) b)


private lemma rate_pos (P : Pocket.Profile) : 0 ≤ 10 * Real.exp 1 / P.b := by
  have := P.b_pos; positivity

open scoped Formal.Lengths in
theorem drops (P : Pocket.Profile) (s : P.T + 20 ≤ Node.reach S) :
    Drops C M (10 * Real.exp 1 / P.b) := by
  refine ⟨rate_pos P,(div_lt_one P.b_pos).mpr
    (by linarith [P.b_ge,P.T_ge,Real.exp_one_lt_d9]),?_⟩
  intro ε e
  have h := Pocket.fixed_decay P s M C e.1
  filter_upwards [(tendsto_add_atTop_nat 2).eventually h, eventually_gt_atTop 0] with m g pos
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨J,l,_,j⟩ := fresh_axes C ∅ (m+1+2)
  obtain ⟨D,d⟩ := exists_width J l (fun _ => P.b) (fun _ _ => P.b_pos)
  specialize g J j l D d
  rw [show m.succ+2-3 = m by omega] at g
  refine le_trans ?_ (pow_le_pow_of_le_one ((rate_pos P).trans e.1.le) e.2.le (show m.succ ≤ m.succ+2 by omega))
  rw [alternation, Finset.sum_range_succ', Nat.cast_zero, load_low C M le_rfl,
    mul_zero, add_zero, ← abs_neg, ← Finset.sum_neg_distrib]

  refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl (fun i hi => ?_))) g
  have w : Wide C J (i+1) := ⟨l, by rw [Finset.mem_range] at hi; omega⟩
  rw [pow_succ,mul_neg_one,neg_mul,neg_neg,Nat.cast_add,Nat.cast_one,
    (compact_size D M rfl w).2, load_scale _ _ w,
    mul_div_cancel_right₀ _ D.volume_pos.ne']


lemma Rise.alternation_eq {T : Finset Nat.Primes} {N : FRep (GalS ℚ T)} {c : ℝ}
    (h : Rise C M N c) {m : ℕ} (hm : 3 ≤ m) : alternation C N m = alternation C M m := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num [alternation, Finset.sum_range_succ, load_low C M le_rfl, load_low C N le_rfl]
    rw [sub_eq_iff_eq_add.mp h.one, sub_eq_iff_eq_add.mp h.two]
    ring
  | succ m hm ih =>
    rw [alternation, alternation, Finset.sum_range_succ,Finset.sum_range_succ,h.high _ (by omega)]
    exact congrArg (· + _) ih

theorem Discs.entire (h : Discs C M) : Drops C M 0 where
  nn := le_rfl
  lt := zero_lt_one
  tail ε p := by
    obtain ⟨T,t⟩ := exists_gt (max 64 (2*(10*Real.exp 1/ε)))
    obtain ⟨P,rfl⟩ := Pocket.exists_profile T ((le_max_left ..).trans t.le)
    obtain ⟨U,e,s⟩ := Node.exists_reach S (P.T + 20)
    have r : 10 * Real.exp 1 / P.b < ε := by
      rw [div_lt_iff₀ P.b_pos,mul_comm ε,← div_lt_iff₀ p.1]
      linarith [P.b_ge, lt_of_le_of_lt (le_max_right ..) t]
    have d := drops (M := inflateRep e M) (C := C) P s
    obtain ⟨c,up⟩ := h.enlarge e
    filter_upwards [d.tail ε ⟨r,p.2⟩, eventually_ge_atTop 3] with m w hm
    rwa [up.alternation_eq hm] at w

lemma charge_formula (h : Admissible S M.obj) :
    chargeH M 0 = 0 ∧ chargeH M 1 + chargeH M 3 = chargeH M 2 := by
  unfold chargeH
  constructor
  · have := M.obj.subsingleton_Hc (rational S).ref h 0 (by decide)
    rw [Nat.card_unique, Nat.cast_one, Real.log_one]
  have hf (i : ℤ) : (Nat.card (M.obj.Hc (rational S).ref i) : ℝ) ≠ 0 := by
    have := M.obj.finite_Hc (rational S).ref h i
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← Real.log_mul (hf 1) (hf 3), ← Nat.cast_mul, M.obj.euler_compact _ h]

lemma Drops.score_euler (h : Drops C M r) (a : Admissible S M.obj)
    (v : ∀ i : ℤ, 3 ≤ i → score C M i = 0) :
    score C M 0 - score C M 1 + score C M 2 = 0 := by
  have eq : alternation C M 4 = 0 := by
    refine HasSum.unique (hasSum_sum_of_ne_finset_zero (fun i hi => ?_)) h.euler
    simp only [Finset.mem_range, not_lt] at hi
    have d : (3:ℤ) < i := by omega
    rw [load, flen_of_isZero (van_compact _ a (wide_bulk C i) d (v i d.le)), mul_zero]

  norm_num [alternation, Finset.sum_range_succ] at eq
  obtain ⟨f,g⟩ := charge_formula a
  have b (i j : ℤ) (e : i+1 = j) : chargeH M i + score C M i =
      load C M i + loss C M i + loss C M j := e ▸ balance C a i
  have x : loss C M 0 = 0 := loss_van C a (by decide)
  have y : loss C M 4 = 0 := loss_van C a (by decide)
  linear_combination b 0 1 rfl - b 1 2 rfl + b 2 3 rfl - b 3 4 rfl +
    v 3 le_rfl - f + g + eq + x - y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
