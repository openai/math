module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Levels

/-!
# Power-law comparison budgets

In asymptotic analysis frequently we have a positive large scale `H`, and consider

* Polynomial losses (`Budget.poly k H`), and
* Losses dominated by every positive power (`Budget.subpow k H`).

Here all exponents are standard of level `k`. The intended use case is `Huge k H`
(`H` itself beyond level `k`); if not, both budgets are simply level-boundedness.
Some API, e.g. closure under standard (level-`k`) powers, doesn't require
the size hypothesis. The scale is one-sided (negative `H` not considered huge).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

open Budget

/-- Greater than all standard (level-`k`) reals. -/
def Huge (k : ℕ) (H : Hy ℝ) : Prop := ∀ x : Hy ℝ, Std k x → Ev (x < H)

variable {k : ℕ} {H x y a b : Hy ℝ}

namespace Huge

variable (h : Huge k H)
include h

theorem const_lt (c : ℝ) : Ev (c < H) := h c (.const _)

theorem pos : Ev (0 < H) := h.const_lt 0
theorem one_lt : Ev (1 < H) := h.const_lt 1

theorem rpow_pos (a : Hy ℝ) : Ev (0 < H ^ a) :=
  h.pos.mono fun h => Real.rpow_pos_of_pos h _

theorem mono (h' : Ev (H ≤ x)) : Huge k x := by
  intro y hy
  filter_upwards [h y hy, h'] with i h h' using h.trans_le h'

theorem of_level {l : ℕ} (hl : l ≤ k) : Huge l H := fun x hx => h x (hx.mono hl)

theorem log : Huge k (Real.log H) := by
  intro x hx
  filter_upwards [h _ (hx.map Real.exp), h.pos] with i lt pos
  exact (Real.lt_log_iff_exp_lt pos).mpr lt

theorem exp : Huge k (Real.exp H) :=
  h.mono (.of_forall ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

theorem rpow (ha : Std k a) (hp : Ev (0 < a)) : Huge k (H ^ a) := by
  intro x hx
  filter_upwards [h (|x| ^ a⁻¹) (by ustd [hx, ha]), hp] with i lt hp
  have lt := Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg x) _) lt hp
  rw [Real.rpow_inv_rpow (abs_nonneg x) hp.ne'] at lt
  exact (le_abs_self x).trans_lt lt

private theorem max_eq : Ev (max 2 H = H) :=
  (h.const_lt 2).mono fun h => max_eq_right h.le

end Huge

theorem huge_natCast_iff {n : Hy ℕ} : Huge k ↑n ↔ ¬ Std k n := by
  constructor
  · intro h hn
    obtain ⟨_, h⟩ := (h ↑n (by ustd [hn])).exists_point
    exact (lt_irrefl _ h).elim
  · intro hn x hx
    filter_upwards [not_std_iff.mp hn _ (hx.map (⌈·⌉₊))] with i h
    exact (Nat.le_ceil x).trans_lt (Nat.cast_lt.mpr h)

theorem huge_fresh : Huge k ↑(fresh k) := huge_natCast_iff.mpr not_std_fresh

/-! ## Polynomial budget -/

private theorem max_two_pos (x : ℝ) : 0 < max 2 x :=
  lt_max_of_lt_left zero_lt_two

private theorem polyStd (H : Hy ℝ) (hx : Std k x) :
    ∃ d : Hy ℝ, Std k d ∧ Ev (|x| ≤ max 2 H ^ d) := by
  obtain ⟨n, hn, h⟩ := (hx.map (fun x (n : ℕ) => |x| < 2 ^ n)).ev_exists.mp
    (.of_forall (pow_unbounded_of_one_lt _ one_lt_two))
  refine ⟨↑n, by ustd [hn], h.mono fun lt => ?_⟩
  rw [Real.rpow_natCast]
  exact lt.le.trans (pow_le_pow_left₀ zero_lt_two.le (le_max_left _ _) _)

/-- Budget of losses polynomial in `max 2 H`, standard (level-`k`) degrees. -/
def Budget.poly (k : ℕ) (H : Hy ℝ) : Budget where
  ok x := ∃ d : Hy ℝ, Std k d ∧ Ev (|x| ≤ max 2 H ^ d)
  const _ := by exact polyStd H (.const _)
  down h := by
    rintro ⟨d, hd, hy⟩
    exact ⟨d, hd, (h.and hy).mono fun e => e.1.trans e.2⟩
  mul := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a + b, by ustd [ha, hb], ?_⟩
    filter_upwards [hx, hy] with i hx hy
    rw [abs_mul, Real.rpow_add (max_two_pos _)]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  proper := by
    refine ⟨max 2 H ^ (fresh k : ℝ), ?_⟩
    rintro ⟨d, hd, h⟩
    obtain ⟨_, h, lt⟩ := (h.and (huge_fresh d hd)).exists_point
    exact (Real.rpow_lt_rpow_of_exponent_lt
      (lt_max_of_lt_left one_lt_two) lt).not_ge ((le_abs_self _).trans h)

theorem Std.poly_ok (hx : Std k x) (H : Hy ℝ) : (poly k H).ok x := polyStd H hx

theorem Budget.poly_mono {l : ℕ} (h : k ≤ l) (H : Hy ℝ) : poly k H ≤ poly l H := by
  rintro _ ⟨d, hd, e⟩
  exact ⟨d, hd.mono h, e⟩

namespace Huge

variable (h : Huge k H)
include h

theorem poly_ok_iff :
    (poly k H).ok x ↔ ∃ d : Hy ℝ, Std k d ∧ Ev (|x| ≤ H ^ d) := by
  change (∃ d : Hy ℝ, Std k d ∧ Ev (|x| ≤ max 2 H ^ d)) ↔ _
  refine exists_congr fun d => and_congr_right fun _ => ev_iff.mp ?_
  filter_upwards [h.max_eq] with i e
  rw [e]

theorem poly_ok_rpow (ha : Std k a) : (poly k H).ok (H ^ a) :=
  h.poly_ok_iff.mpr ⟨a, ha, (h.rpow_pos _).mono fun p => (abs_of_pos p).le⟩

theorem bound_poly_iff :
    x ≲[poly k H] y ↔ ∃ d : Hy ℝ, Std k d ∧ Ev (|x| ≤ H ^ d * |y|) := by
  constructor
  · rintro ⟨C, hC, -, g⟩
    obtain ⟨d, hd, e⟩ := h.poly_ok_iff.mp hC
    refine ⟨d, hd, ?_⟩
    filter_upwards [e, g] with i e g
    exact g.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans e) (abs_nonneg _))
  · rintro ⟨d, hd, g⟩
    exact Budget.of_at _ (h.poly_ok_rpow hd) g

theorem strict_poly_iff :
    x ≺[poly k H] y ↔ ∀ d : Hy ℝ, Std k d → Ev (H ^ d * |x| < |y|) := by
  rw [Budget.StrictBound, h.bound_poly_iff]
  simp only [not_exists, not_and, ← ev_not, not_le]

theorem same_poly_rpow (ha : Std k a) : H ^ a ≐[poly k H] 1 := by
  refine ⟨(Budget.bound_one _).mpr (h.poly_ok_rpow ha), h.bound_poly_iff.mpr ?_⟩
  refine ⟨-a, by ustd [ha], ?_⟩
  filter_upwards [h.pos, h.rpow_pos a] with i hp ha
  rw [abs_of_pos ha, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, abs_one]

end Huge

/-! ## Subpower budget -/

private theorem subStd (hx : Std k x) (h : Huge k H)
    (ε : Hy ℝ) (hε : Std k ε) (hp : Ev (0 < ε)) : Ev (|x| ≤ H ^ ε) :=
  (h.rpow hε hp |x| (by ustd [hx])).mono le_of_lt

/-- Budget of losses smaller than every standard (level-`k`) positive power of
`H`, if `Huge k H`; otherwise level boundedness. -/
def Budget.subpow (k : ℕ) (H : Hy ℝ) : Budget where
  ok x := (poly k H).ok x ∧ (Huge k H →
    ∀ ε : Hy ℝ, Std k ε → Ev (0 < ε) → Ev (|x| ≤ H ^ ε))
  const _ := by exact ⟨Budget.const _ _, subStd (.const _)⟩
  down h := by
    rintro ⟨b, g⟩
    refine ⟨Budget.down _ h b, fun hH ε hε p => ?_⟩
    exact (h.and (g hH ε hε p)).mono fun e => e.1.trans e.2
  mul := by
    rintro x y ⟨hx, fx⟩ ⟨hy, fy⟩
    refine ⟨Budget.mul _ hx hy, fun h ε hε p => ?_⟩
    have hs : Std k (ε / 2) := by ustd [hε]
    have hp : Ev (0 < ε / 2) := p.mono half_pos
    filter_upwards [h.pos, fx h _ hs hp, fy h _ hs hp] with i pos hx hy
    have t := mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
    rw [← Real.rpow_add pos, add_halves, ← abs_mul] at t
    exact t
  proper := (poly k H).proper.imp fun _ h g => h g.1

theorem Std.subpow_ok (hx : Std k x) (H : Hy ℝ) : (subpow k H).ok x :=
  ⟨hx.poly_ok H, subStd hx⟩

theorem Budget.subpow_le_poly (k : ℕ) (H : Hy ℝ) : subpow k H ≤ poly k H :=
  fun _ h => h.1

namespace Huge

variable (h : Huge k H)
include h

theorem subpow_ok_iff :
    (subpow k H).ok x ↔
      ∀ ε : Hy ℝ, Std k ε → Ev (0 < ε) → Ev (|x| ≤ H ^ ε) :=
  ⟨fun b => b.2 h, fun g =>
    ⟨h.poly_ok_iff.mpr ⟨1, .const _, g 1 (.const _) (.of_forall one_pos)⟩, fun _ => g⟩⟩

theorem bound_subpow_iff :
    x ≲[subpow k H] y ↔
      ∀ ε : Hy ℝ, Std k ε → Ev (0 < ε) → Ev (|x| ≤ H ^ ε * |y|) := by
  constructor
  · rintro ⟨C, hC, -, g⟩ ε hε p
    filter_upwards [hC.2 h ε hε p, g] with i e g
    exact g.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans e) (abs_nonneg _))
  · intro g
    refine Budget.of_at _ (C := |x| / |y|) (h.subpow_ok_iff.mpr ?_) ?_
    · intro ε hε p
      filter_upwards [g ε hε p, h.rpow_pos ε] with i g pos
      rw [abs_of_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact div_le_of_le_mul₀ (abs_nonneg _) pos.le g
    · filter_upwards [g 1 (.const _) (.of_forall one_pos)] with i g
      by_cases e : |y| = 0
      · rwa [e, mul_zero] at g ⊢
      · exact (div_mul_cancel₀ _ e).ge

theorem strict_subpow_iff :
    x ≺[subpow k H] y ↔
      ∃ ε : Hy ℝ, Std k ε ∧ Ev (0 < ε) ∧ Ev (H ^ ε * |x| < |y|) := by
  rw [Budget.StrictBound, h.bound_subpow_iff]
  simp only [not_forall, exists_prop, ← ev_not, not_le]

theorem bound_subpow_rpow_iff :
    H ^ a ≲[subpow k H] H ^ b ↔
      ∀ ε : Hy ℝ, Std k ε → Ev (0 < ε) → Ev (a ≤ b + ε) := by
  rw [h.bound_subpow_iff]
  refine forall_congr' fun ε => imp_congr_right fun _ => imp_congr_right fun _ =>
    ev_iff.mp ?_
  filter_upwards [h.one_lt, h.rpow_pos a, h.rpow_pos b] with i lt pa pb
  rw [abs_of_pos pa, abs_of_pos pb, ← Real.rpow_add (one_pos.trans lt),
    Real.rpow_le_rpow_left_iff lt, add_comm]

theorem bound_subpow_rpow_iff' (hab : Std k (a - b)) :
    H ^ a ≲[subpow k H] H ^ b ↔ Ev (a ≤ b) := by
  rw [h.bound_subpow_rpow_iff]
  refine ⟨fun g => ?_, fun g ε _ p => ?_⟩
  · by_contra e
    have p : Ev (0 < (a - b) / 2) :=
      (ev_not.mpr e).mono fun e => half_pos (sub_pos.mpr (lt_of_not_ge e))
    obtain ⟨_, e, g⟩ := ((ev_not.mpr e).and (g _ (hab.map (· / 2)) p)).exists_point
    exact (half_lt_self (sub_pos.mpr (lt_of_not_ge e))).not_ge (sub_le_iff_le_add'.mpr g)
  · filter_upwards [g, p] with i g p
    exact g.trans (le_add_of_nonneg_right p.le)

theorem rpow_le_rpow (ha : Std k a) (hb : Std k b) :
    H ^ a ≲[subpow k H] H ^ b ↔ Ev (a ≤ b) :=
  h.bound_subpow_rpow_iff' (by ustd [ha, hb])

theorem rpow_lt_rpow (ha : Std k a) (hb : Std k b) :
    H ^ a ≺[subpow k H] H ^ b ↔ Ev (a < b) := by
  rw [Budget.StrictBound, h.rpow_le_rpow hb ha, ← ev_not]
  simp only [not_le]

theorem one_strict_rpow (ha : Std k a) (pos : Ev (0 < a)) :
    1 ≺[subpow k H] H ^ a := by
  simpa only [Real.rpow_zero] using (h.rpow_lt_rpow (.const 0) ha).mpr pos

theorem one_strict : 1 ≺[subpow k H] H := by
  simpa only [Real.rpow_one] using h.one_strict_rpow (.const 1) (.of_forall one_pos)

theorem log_subpow : Real.log H ≲[subpow k H] 1 := by
  refine (Budget.bound_one _).mpr (h.subpow_ok_iff.mpr fun ε hε p => ?_)
  have hpow : Huge k (H ^ (ε / 2)) := h.rpow (by ustd [hε]) (p.mono half_pos)
  filter_upwards [h.log.pos, h.pos, p, hpow (ε / 2)⁻¹ (by ustd [hε])] with i lp pos p g
  rw [abs_of_pos lp]
  calc Real.log H
      _ ≤ H ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div pos.le (half_pos p)
      _ = _ := div_eq_mul_inv ..
      _ ≤ H ^ (ε / 2) * H ^ (ε / 2) :=
        mul_le_mul_of_nonneg_left g.le (Real.rpow_nonneg pos.le _)
      _ = H ^ ε := by rw [← Real.rpow_add pos, add_halves]

end Huge

/-! ## Closure under powers -/

namespace Budget

/-- Closure under all standard powers, at level `k`. This is definitionally
`∀ ⦃d : Hy ℕ⦄, Std k d → u.PowClosed d`, cf. `Ultra.BudgetPow`. -/
def StdPowers (u : Budget) (k : ℕ) : Prop :=
  ∀ ⦃d : Hy ℕ⦄, Std k d → ∀ ⦃x : Hy ℝ⦄, x ≲[u] 1 → x ^ d ≲[u] 1

variable {u : Budget}

theorem StdPowers.pow_ok (hu : u.StdPowers k)
    {d : Hy ℕ} (hd : Std k d) (hx : u.ok x) : u.ok (x ^ d) :=
  u.bound_one.mp (hu hd (u.bound_one.mpr hx))

theorem StdPowers.rpow_ok' (hu : u.StdPowers k)
    (ha : Std k ⌈a⌉₊) (hp : Ev (0 ≤ a)) (hx : u.ok x) : u.ok (x ^ a) := by
  refine u.down ?_ (hu.pow_ok ha (u.max_ok (u.const 1) (u.abs_ok hx)))
  filter_upwards [hp] with i hp
  calc |x ^ a|
      _ ≤ |x| ^ a := Real.abs_rpow_le_abs_rpow ..
      _ ≤ max 1 |x| ^ a := Real.rpow_le_rpow (abs_nonneg _) (le_max_right ..) hp
      _ ≤ max 1 |x| ^ (⌈a⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_max_left ..) (Nat.le_ceil a)
      _ ≤ _ := by rw [Real.rpow_natCast]; exact le_abs_self _

theorem StdPowers.rpow_ok (hu : u.StdPowers k)
    (ha : Std k a) (hp : Ev (0 ≤ a)) (hx : u.ok x) : u.ok (x ^ a) :=
  hu.rpow_ok' (by ustd [ha]) hp hx

theorem Bound.rpow' (h : x ≲[u] y) (hu : u.StdPowers k)
    (ha : Std k ⌈a⌉₊) (hp : Ev (0 ≤ a)) (hy : Ev (0 ≤ y)) :
    x ^ a ≲[u] y ^ a := by
  obtain ⟨C, hC, pos, h⟩ := h
  refine u.of_at (hu.rpow_ok' ha hp hC) ?_
  filter_upwards [hp, hy, pos, h] with i hp hy pos h
  rw [abs_of_nonneg (Real.rpow_nonneg hy _), ← Real.mul_rpow pos.le hy]
  rw [abs_of_nonneg hy] at h
  exact (Real.abs_rpow_le_abs_rpow ..).trans (Real.rpow_le_rpow (abs_nonneg _) h hp)

theorem Bound.rpow (h : x ≲[u] y) (hu : u.StdPowers k)
    (ha : Std k a) (hp : Ev (0 ≤ a)) (hy : Ev (0 ≤ y)) :
    x ^ a ≲[u] y ^ a := h.rpow' hu (by ustd [ha]) hp hy

theorem Bound.rpow_of_nonpos' (h : x ≲[u] y) (hu : u.StdPowers k)
    (ha : Std k ⌈-a⌉₊) (hp : Ev (a ≤ 0))
    (hx : Ev (0 < x)) :
    y ^ a ≲[u] x ^ a := by
  obtain ⟨C, hC, pos, h⟩ := h
  refine u.of_at (hu.rpow_ok' ha (hp.mono neg_nonneg.mpr) hC) ?_
  filter_upwards [hp, hx, pos, h] with i hp hx pos h
  rw [abs_of_pos (Real.rpow_pos_of_pos hx _), Real.rpow_neg_eq_inv_rpow,
    ← Real.mul_rpow (inv_pos.mpr pos).le hx.le]
  refine (Real.abs_rpow_le_abs_rpow ..).trans
    (Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr pos) hx)
      ((inv_mul_le_iff₀ pos).mpr ((le_abs_self _).trans h)) hp)

theorem SameOrder.rpow' (h : x ≐[u] y) (hu : u.StdPowers k)
    (ha : Std k ⌈|a|⌉₊) (hx : Ev (0 < x)) (hy : Ev (0 < y)) :
    x ^ a ≐[u] y ^ a := by
  rcases ev_or.mp (show Ev (0 ≤ a ∨ a ≤ 0) from .of_forall (le_total _ _)) with p | p
  · have s : Std k ⌈a⌉₊ := ha.congr (p.mono fun p => by rw [abs_of_nonneg p])
    exact ⟨h.1.rpow' hu s p (hy.mono le_of_lt), h.2.rpow' hu s p (hx.mono le_of_lt)⟩
  · have s : Std k ⌈-a⌉₊ := ha.congr (p.mono fun p => by rw [abs_of_nonpos p])
    exact ⟨h.2.rpow_of_nonpos' hu s p hy, h.1.rpow_of_nonpos' hu s p hx⟩

theorem SameOrder.rpow (h : x ≐[u] y) (hu : u.StdPowers k)
    (ha : Std k a) (hx : Ev (0 < x)) (hy : Ev (0 < y)) :
    x ^ a ≐[u] y ^ a := h.rpow' hu (by ustd [ha]) hx hy

theorem bound_rpow_iff (hu : u.StdPowers k) (ha : Std k a) (hp : Ev (0 < a))
    (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y)) :
    x ^ a ≲[u] y ^ a ↔ x ≲[u] y := by
  refine ⟨fun h => ?_, fun h => h.rpow hu ha (hp.mono le_of_lt) hy⟩
  obtain ⟨C, hC, -, g⟩ := h.rpow hu (a := a⁻¹) (by ustd [ha])
    (hp.mono fun p => (inv_pos.mpr p).le) (hy.mono fun hy => Real.rpow_nonneg hy _)
  refine u.of_at hC ?_
  filter_upwards [g, hp, hx, hy] with i g p hx hy
  rwa [Real.rpow_rpow_inv hx p.ne', Real.rpow_rpow_inv hy p.ne'] at g

theorem poly_powers (k : ℕ) (H : Hy ℝ) : (poly k H).StdPowers k := by
  intro n hn x hx
  obtain ⟨d, hd, hx⟩ := (poly k H).bound_one.mp hx
  refine (poly k H).bound_one.mpr ⟨d * n, by ustd [hd, hn], ?_⟩
  filter_upwards [hx] with i hx
  rw [abs_pow, Real.rpow_mul_natCast (max_two_pos _).le]
  exact pow_le_pow_left₀ (abs_nonneg _) hx _

theorem subpow_powers (k : ℕ) (H : Hy ℝ) : (subpow k H).StdPowers k := by
  intro n hn x hx
  obtain ⟨poly_x, slow⟩ := (subpow k H).bound_one.mp hx
  refine (subpow k H).bound_one.mpr ⟨(poly_powers k H).pow_ok hn poly_x, fun h ε hε p => ?_⟩
  let δ : Hy ℝ := ε / (n + 1 : ℝ)
  have hd : Std k δ := by unfold δ; ustd [hn, hε]
  have pd : Ev (0 < δ) := p.mono fun p => div_pos p (by positivity)
  filter_upwards [h.one_lt, pd, slow h δ hd pd] with i h pd g
  rw [abs_pow]
  refine (pow_le_pow_left₀ (abs_nonneg _) g _).trans ?_
  rw [← Real.rpow_mul_natCast (one_pos.trans h).le]
  refine Real.rpow_le_rpow_of_exponent_le h.le ?_
  calc δ * n
      _ ≤ δ * (n + 1 : ℝ) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) pd.le
      _ = ε := div_mul_cancel₀ _ (by positivity)

end Budget

/-! ## Comparing scales

Among budgets closed under standard powers, for `Huge k H`, `poly` and
`subpow` are adjacent, with `H` separating them. -/

variable {u : Budget}

namespace Budget

theorem poly_le (hu : u.StdPowers k) (h : u.ok (max 2 H)) : poly k H ≤ u := by
  rintro x ⟨d, hd, g⟩
  refine u.down ?_ (hu.rpow_ok (hd.map abs) (.of_forall (abs_nonneg _)) h)
  filter_upwards [g] with i g
  have hm : (1 : ℝ) ≤ max 2 H := one_lt_two.le.trans (le_max_left ..)
  exact g.trans ((Real.rpow_le_rpow_of_exponent_le hm (le_abs_self _)).trans (le_abs_self _))

theorem StdPowers.std_ok (hu : u.StdPowers k) (hx : Std k x) : u.ok x :=
  poly_le (H := 2) hu (u.const _) (hx.poly_ok 2)

theorem poly_le_of_not_huge (h : ¬ Huge k H) (hu : u.StdPowers k) :
    poly k H ≤ u := by
  unfold Huge at h
  obtain ⟨x, h⟩ := not_forall.mp h
  obtain ⟨hx, h⟩ := Classical.not_imp.mp h
  refine poly_le hu (u.down ?_ (u.max_ok (u.const 2) (hu.std_ok hx)))
  filter_upwards [ev_not.mpr h] with i h
  rw [abs_of_pos (max_two_pos _), abs_of_pos (max_two_pos _)]
  exact max_le_max le_rfl (le_of_not_gt h)

end Budget

namespace Huge

variable (h : Huge k H)
include h

theorem same_poly : H ≐[poly k H] 1 := by
  simpa only [Real.rpow_one] using h.same_poly_rpow (.const 1)

/-- Least standard-power-closed budget absorbing `H`. -/
theorem poly_le_iff (hu : u.StdPowers k) : poly k H ≤ u ↔ H ≲[u] 1 :=
  ⟨fun e => h.same_poly.1.mono e, fun e =>
    Budget.poly_le hu (u.max_ok (u.const _) (u.bound_one.mp e))⟩

/-- Greatest standard-power-closed budget missing `H`. -/
theorem le_subpow_iff (hu : u.StdPowers k) : u ≤ subpow k H ↔ 1 ≺[u] H := by
  refine ⟨fun e g => h.one_strict (g.mono e), fun e x hx => ?_⟩
  refine h.subpow_ok_iff.mpr fun ε hε p => ?_
  have s : x ≺[u] H ^ ε := by
    intro g
    apply e
    rw [← bound_rpow_iff hu hε p (h.pos.mono le_of_lt) (.of_forall zero_le_one)]
    simp only [Real.one_rpow]
    exact g.trans (u.bound_one.mpr hx)
  filter_upwards [s.strict.lt, h.rpow_pos ε] with i g p
  exact g.le.trans (abs_of_pos p).le

theorem le_subpow_iff_not (hu : u.StdPowers k) : u ≤ subpow k H ↔ ¬ poly k H ≤ u := by
  rw [h.le_subpow_iff hu, h.poly_le_iff hu]
  rfl

theorem subpow_lt_poly : subpow k H < poly k H :=
  lt_of_le_not_ge (subpow_le_poly k H)
    (fun e => h.one_strict (h.same_poly.1.mono e))

theorem poly_log_le : poly k (Real.log H) ≤ subpow k H :=
  (h.log.poly_le_iff (subpow_powers _ _)).mpr h.log_subpow

theorem poly_le_iff_lt (hx : Huge k x) :
    poly k H ≤ poly k x ↔ 1 ≺[subpow k H] x := by
  rw [← hx.le_subpow_iff (subpow_powers _ _), hx.le_subpow_iff_not (subpow_powers _ _),
    h.le_subpow_iff_not (poly_powers _ _), not_not]

theorem subpow_le_iff_poly_le (hx : Huge k x) :
    subpow k H ≤ subpow k x ↔ poly k H ≤ poly k x :=
  (hx.le_subpow_iff (subpow_powers _ _)).trans (h.poly_le_iff_lt hx).symm

theorem scale_eq (hp : Ev (0 < x)) (h₁ : 1 ≺[subpow k H] x)
    (h₂ : x ≲[poly k H] 1) :
    Huge k x ∧ poly k x = poly k H ∧ subpow k x = subpow k H := by
  have hx : Huge k x := by
    intro y hy
    have s : y ≺[subpow k H] x := fun g =>
      h₁ (g.trans ((Budget.bound_one _).mpr (hy.subpow_ok _)))
    filter_upwards [s.strict.lt, hp] with i g p
    exact (le_abs_self _).trans_lt (g.trans_le (abs_of_pos p).le)
  have e := (h.poly_le_iff_lt hx).mpr h₁
  have g := (hx.poly_le_iff (poly_powers _ _)).mpr h₂
  exact ⟨hx, le_antisymm g e, le_antisymm ((hx.subpow_le_iff_poly_le h).mpr g)
    ((h.subpow_le_iff_poly_le hx).mpr e)⟩

theorem scale_eq_of_same (hp : Ev (0 < x)) (he : x ≐[subpow k H] H) :
    Huge k x ∧ poly k x = poly k H ∧ subpow k x = subpow k H :=
  h.scale_eq hp (fun g => h.one_strict (he.2.trans g))
    ((he.1.mono (subpow_le_poly _ _)).trans h.same_poly.1)

theorem scale_eq_rpow (ha : Std k a) (hp : Ev (0 < a)) :
    Huge k (H ^ a) ∧ poly k (H ^ a) = poly k H ∧ subpow k (H ^ a) = subpow k H :=
  h.scale_eq (h.rpow_pos a) (h.one_strict_rpow ha hp) (h.same_poly_rpow ha).1

theorem subpow_anti {l : ℕ} (hl : l ≤ k) : subpow k H ≤ subpow l H :=
  ((h.of_level hl).le_subpow_iff (fun _ hd => subpow_powers k H (hd.mono hl))).mpr h.one_strict

end Huge

/-! ## The value of the power exponent -/

namespace Huge

variable (h : Huge k H)
include h

/-- If neither super-polynomially small nor super-polynomially large,
there is an exact power order modulo subpower losses. -/
theorem exists_exponent (hx : x ≐[poly k H] 1) :
    ∃ a : Hy ℝ, Std k a ∧ x ≐[subpow k H] H ^ a := by
  -- The cut of lower bounds has a standard trace (disintegration).
  let P : Hy (ℝ → Prop) := condition k (fun t => H ^ t ≤ |x|)
  let S : Hy (Set ℝ) := {c | P c}
  have st : Std k S :=
    std_condition.map (fun p : ℝ → Prop => {c | p c})
  have mem {c : Hy ℝ} (hc : Std k c) : Ev (c ∈ S) ↔ Ev (H ^ c ≤ |x|) :=
    condition_iff (p := fun t => H ^ t ≤ |x|) hc
  have ne : Ev (S.Nonempty) := by
    obtain ⟨d, hd, g⟩ := h.bound_poly_iff.mp hx.2
    have hit : Ev (-d ∈ S) := by
      refine (mem (by ustd [hd])).mpr ?_
      filter_upwards [h.pos, g] with i p g
      rw [abs_one] at g
      rw [Real.rpow_neg p.le, inv_eq_one_div]
      exact (div_le_iff₀' (Real.rpow_pos_of_pos p d)).mpr g
    exact hit.mono fun hit => ⟨_, hit⟩
  have bd : Ev (BddAbove S) := by
    obtain ⟨d, hd, g⟩ := h.bound_poly_iff.mp hx.1
    have ub : Ev (∀ c ∈ S, c ≤ d) := by
      have std : Std k (fun c => c ∈ S → c ≤ d) := by ustd [st, hd]
      refine std.ev_forall.mpr fun c hc => ev_imp.mpr fun hm => ?_
      filter_upwards [h.one_lt, (mem hc).mp hm, g] with i p hm g
      rw [abs_one, mul_one] at g
      exact (Real.rpow_le_rpow_left_iff p).mp (hm.trans g)
    exact ub.mono fun ub => ⟨d, fun c hc => ub c hc⟩
  let a : Hy ℝ := sSup S
  have ha : Std k a := st.map sSup
  refine ⟨a, ha, h.bound_subpow_iff.mpr ?_, h.bound_subpow_iff.mpr ?_⟩
  · intro ε hε pos
    have miss : Ev (a + ε ∉ S) := by
      filter_upwards [pos, bd] with i pos bd hm
      exact (lt_add_of_pos_right a pos).not_ge (le_csSup bd hm)
    have g : Ev (¬ H ^ (a + ε) ≤ |x|) :=
      ev_not.mpr (mt (mem (by ustd [ha, hε])).mpr (ev_not.mp miss))
    filter_upwards [h.pos, h.rpow_pos a, g] with i p pa g
    rw [abs_of_pos pa, ← Real.rpow_add p, add_comm]
    exact (lt_of_not_ge g).le
  · intro ε hε pos
    have hit : Ev (∃ c ∈ S, a - ε < c) := by
      filter_upwards [ne, pos] with i ne pos
      exact exists_lt_of_lt_csSup ne (sub_lt_self a pos)
    have std : Std k (fun c => c ∈ S ∧ a - ε < c) := by ustd [ha, st, hε]
    obtain ⟨c, hc, g⟩ := std.ev_exists.mp hit
    filter_upwards [h.one_lt, h.rpow_pos a, g.right, (mem hc).mp g.left] with i p pa lt le
    have le' := (Real.rpow_le_rpow_of_exponent_le p.le lt.le).trans le
    rw [Real.rpow_sub (one_pos.trans p)] at le'
    rw [abs_of_pos pa]
    exact (div_le_iff₀' (Real.rpow_pos_of_pos (one_pos.trans p) _)).mp le'

theorem exponent_uniq (ha : Std k a) (hb : Std k b)
    (ga : x ≐[subpow k H] H ^ a) (gb : x ≐[subpow k H] H ^ b) : Ev (a = b) := by
  filter_upwards [(h.rpow_le_rpow ha hb).mp (ga.2.trans gb.1),
    (h.rpow_le_rpow hb ha).mp (gb.2.trans ga.1)] with i u v
  exact le_antisymm u v

end Huge

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
