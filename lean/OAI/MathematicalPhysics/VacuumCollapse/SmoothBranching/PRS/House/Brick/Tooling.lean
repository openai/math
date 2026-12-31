module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.BrickSpec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic

/-!
# Sizing sensors; macro selectors

The sensing criteria in `Brick.Spec` use smooth *standard* testers:
the actuator is itself standard (relative to level one), allowing us
to fix a standard finite set of tests. A conceivable pathology
would hide the input on just one channel, varying over that finite set;
but every such index choice is again standard (level one), so cannot
escape the testing. The same argument wouldn't apply to the slab number,
which is why we ask to test on all hyper-slabs.

The other part of this file allows checking the macro selector on a
`Wants` goal by producing any solution (not necessarily a definable
scheme). `mold` chooses a solution respecting a finite number of
smallness goals; exhibiting a solution means these depths include every
standard depth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick

set_option autoImplicit false

noncomputable section

section

open Ultra Cyl Set
open Render (VField)

section Sensors

variable {p : Hy ℕ} {B : Hy Box} {c : Hy VField} {A : Hy ℝ} {β : Budget}
  {rel : Hy ℝ → Hy ℝ → Prop} [hr : GRel rel β]
include hr

/-! The sensor estimates share a uniformization argument. -/

private theorem uniform_cost {I : Type*} [Nonempty I] (s : Hy (Bool → I → Prop))
    (f : Hy (Bool → I → ℝ))
    (h : ∀ (b : Bool) (i : Hy I), Ev (s b i) → rel (f b i) A) :
    ∃ C : Hy ℝ, rel C A ∧ Ev (0 ≤ C) ∧ Ev (∀ b i, s b i → |f b i| ≤ C) := by
  have h₁ (b : Bool) : ∃ C : Hy ℝ, rel C A ∧ Ev (0 ≤ C) ∧ Ev (∀ i, s b i → |f b i| ≤ C) := by
    obtain ⟨C, hC, cp, bd⟩ := GRel.uniform (s b) (f b) (fun _ => A) (h b)
    exact ⟨_, GRel.scale hC A, cp.mono fun hp => mul_nonneg hp.le (abs_nonneg _), bd⟩
  obtain ⟨C, hc, cp, bc⟩ := h₁ false
  obtain ⟨D, hd, dp, bd⟩ := h₁ true
  refine ⟨_, GRel.add hc hd, ?_, ?_⟩
  · filter_upwards [cp, dp] with i h g using add_nonneg h g
  filter_upwards [bc, bd, cp, dp] with i h g h₀ g₀ b x hx
  cases b
  · exact (h x hx).trans (le_add_of_nonneg_right g₀)
  · exact (g x hx).trans (le_add_of_nonneg_left h₀)

private theorem priceFoot (hB : Std 1 B) (h : Ev (B.Playing p))
    (hβ : Budget.level 1 ≤ β)
    (hc : Ev (∀ b, ContinuousOn c (B.footprint b)))
    (ha : ∀ (b : Bool) (x : Hy (V 4)), Ev (x ∈ B.footprint b) → rel ‖c x‖ A) (k : ℕ) :
    GBound rel (cdGauge k) (B.act c) A := by
  let good (B : Box) (C : ℝ) : Prop :=
    ∀ c, (∀ b, ContinuousOn c (B.footprint b)) → ∀ a, 0 ≤ a →
      (∀ b, ∀ x ∈ B.footprint b, ‖c x‖ ≤ a) → cdGauge k (B.act c) (C * a)
  obtain ⟨C, hC, cost⟩ := (hB.map good).ev_exists.mp (h.mono fun h => (h.price k).imp
    fun _ hc => hc.2)
  obtain ⟨a, ra, pos, ax⟩ :=
    uniform_cost (fun b x => x ∈ B.footprint b) (fun _ x => ‖c x‖) ha
  refine ⟨C * a, ?_, ?_⟩
  · filter_upwards [cost, hc, pos, ax] with i g w a₀ h
    exact g _ w _ a₀ fun b x hx => (le_abs_self _).trans (h b x hx)
  · simpa only [one_mul] using GRel.mul_right (hC.level_bound.mono hβ) ra

private theorem listen (hp : Std 1 p) (hB : Std 1 B) (h : Ev (B.Playing p))
    (hβ : Budget.level 1 ≤ β)
    (hc : Ev (∀ b, ContinuousOn c (B.footprint b)))
    (read : ∀ (b : Bool) (m : Hy ℤ) (τ : Hy VField), Std 1 τ → Ev (B.Tester p τ) →
      rel (Box.sample p τ c b m) A) (k : ℕ) :
    GBound rel (cdGauge k) (B.act c) A := by
  let good (B : Box) (p : ℕ) (q : Set VField × ℝ) : Prop :=
    q.1.Finite ∧ (∀ τ ∈ q.1, B.Tester p τ) ∧
      ∀ c, (∀ b, ContinuousOn c (B.footprint b)) → ∀ a, 0 ≤ a →
        (∀ τ ∈ q.1, ∀ b m, |Box.sample p τ c b m| ≤ a) → cdGauge k (B.act c) (q.2 * a)
  have ex : Ev (∃ q, good B p q) := by
    filter_upwards [h] with i hi
    obtain ⟨s, f, e, H⟩ := hi.senses
    obtain ⟨C, _, t⟩ := H k
    exact ⟨(s, C), f, e, t⟩
  obtain ⟨q, hq, cost⟩ := (hB.map₂ hp good).ev_exists.mp ex
  have fin : Ev q.1.Finite := cost.mono fun h => h.1
  -- Since the test set itself is standard and fiberwise finite, we
  -- can apply the weak bound to any sequence of choices from it.
  have step (b : Bool) (j : Hy (VField × ℤ)) (hj : Ev (j.1 ∈ q.1)) :
      rel (Box.sample p j.1 c b j.2) A := by
    refine read b _ _ ((hq.map Prod.fst).of_mem_finite fin hj) ?_
    filter_upwards [cost, hj] with i hi h using hi.2.1 _ h
  obtain ⟨a, ra, pos, ax⟩ :=
    uniform_cost (I := VField × ℤ) (fun _ j => j.1 ∈ q.1) (fun b j => Box.sample p j.1 c b j.2) step
  refine ⟨q.2 * a, ?_, ?_⟩
  · filter_upwards [cost, hc, pos, ax] with i g w a₀ h
    exact g.2.2 _ w _ a₀ fun τ ht b m => h b (τ, m) ht
  · simpa only [one_mul] using GRel.mul_right ((hq.map Prod.snd).level_bound.mono hβ) ra

end Sensors

private theorem level_poly {K : Hy ℝ} (h : Huge 1 K) : Budget.level 1 ≤ Budget.poly 0 K := by
  refine le_trans ?_ ((h.subpow_anti (Nat.zero_le 1)).trans (Budget.subpow_le_poly _ _))
  intro x hx
  obtain ⟨C, hc, he⟩ := Budget.ok_level_iff.mp hx
  exact (Budget.subpow 1 K).down (he.mono fun h => h.trans (le_abs_self _)) (hc.subpow_ok K)

public theorem makeSense : Sense where
  listen {p B} hp hb h {c a β rel} _ hβ hc hh k := listen hp hb h hβ hc hh k
  quiet {K} hK {p B} hp hb h {c} hc hh k := listen hp hb h (level_poly hK) hc hh k
  priceFoot {p B} _ hb h {c a β} hβ hc ha k := priceFoot hb h hβ hc ha k
  price {p B} _ hb h {c a β} hβ hc k := by
    obtain ⟨r, he, hr⟩ := hc
    refine priceFoot hb h hβ ?_ ?_ k
    · filter_upwards [he] with i hi b x hx
      obtain ⟨y, -, rfl⟩ := hx
      exact hi.isCd.continuousAt (into_ne b (taus y)) |>.continuousWithinAt
    · intro b x _
      exact (β.of_bound (Bound.of_le (.of_forall (norm_nonneg _))
        (he.mono fun hi => CdBall.eval hi x))).trans hr

/-! ## Two power criteria for saturation -/

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {q : Gauge E} {K : Hy ℝ} {f : Hy E}

public theorem slow_iff (h : Huge 0 K) (hq : q.Valid) :
    f ≲g[Budget.subpow 0 K, q] 1 ↔ ∀ m : ℕ, Ev (q f (K ^ ((m : ℝ) + 1)⁻¹)) := by
  rw [hq.evValid.iff, Budget.bound_one, h.subpow_ok_iff]
  constructor
  · rintro ⟨hm, hb⟩ m
    filter_upwards [hm, hb ((m : ℝ) + 1)⁻¹ (.const _) (ev_const.mpr (by positivity))]
      with i hm hb
    exact hq.mono (hq.self hm) ((le_abs_self _).trans hb)
  intro hb
  refine ⟨(hb 0).mono fun hi => ⟨_, hi⟩, fun e he hp => ?_⟩
  obtain ⟨ε, he⟩ := std_zero_iff.mp he
  have hε : 0 < ε := ev_const.mp ((hp.and he).mono fun ⟨h, g⟩ => h.trans_eq g)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [he, h.one_lt, hb m] with i he hk hi
  rw [he, abs_of_nonneg (hq.norm_nonneg _)]
  exact (hq.norm_le hi).trans (Real.rpow_le_rpow_of_exponent_le hk.le
    (by simpa only [one_div] using hm.le))

public theorem negl_iff (h : Huge 0 K) (hq : q.Valid) :
    f ≺₀g[Budget.poly 0 K, q] 1 ↔ ∀ m : ℕ, Ev (q f (K ^ (-(m : ℝ)))) := by
  rw [hq.evValid.iff]
  constructor
  · rintro ⟨hm, hz | hb⟩ m
    · filter_upwards [hm, hz, h.rpow_pos (-(m : ℝ))] with i hm hz hp
      exact hq.mono (hq.self hm) (hz.le.trans hp.le)
    filter_upwards [hm, h.pos, h.strict_poly_iff.mp hb _ (.const (m : ℝ))]
      with i hm hp hb
    refine hq.mono (hq.self hm) ((le_abs_self _).trans ?_)
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp (m : ℝ))
    simpa only [abs_one, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero] using hb.le
  intro hb
  refine ⟨(hb 0).mono fun hi => ⟨_, hi⟩, Or.inr (h.strict_poly_iff.mpr fun e he => ?_)⟩
  obtain ⟨d, he⟩ := std_zero_iff.mp he
  obtain ⟨m, hm⟩ := exists_nat_gt d
  filter_upwards [he, h.pos, h.one_lt, hb m] with i he hp hk hi
  rw [he, abs_of_nonneg (hq.norm_nonneg _), abs_one]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hq.norm_le hi) (Real.rpow_nonneg hp.le _))
  rw [← Real.rpow_add hp, ← sub_eq_add_neg]
  exact Real.rpow_lt_one_of_one_lt_of_neg hk (sub_neg.mpr hm)

end

/-! ## Selector proof -/

private theorem eps_depth (M : Brickwork → Prop) (K : ℝ) :
    ∃ w, ∀ n : ℕ, n ≤ ⌊K⌋₊ → (∃ y, M y ∧ depth K y n) → M w ∧ depth K w n := by
  suffices ∀ k : ℕ, ∃ w, ∀ n < k, (∃ y, M y ∧ depth K y n) → M w ∧ depth K w n by
    simpa only [Nat.lt_succ_iff] using this (⌊K⌋₊ + 1)
  intro k
  induction k with
  | zero => exact ⟨default, fun n hn => (Nat.not_lt_zero _ hn).elim⟩
  | succ k ih =>
    simp only [Nat.lt_succ_iff]
    by_cases h : ∃ y, M y ∧ depth K y k
    · obtain ⟨w, hm, hd⟩ := h
      exact ⟨w, fun _ hn _ => ⟨hm, fun i j hj m hm => hd i j (hj.trans hn) m (hm.trans hn)⟩⟩
    · obtain ⟨w, hw⟩ := ih
      refine ⟨w, fun n hn h' => ?_⟩
      have hne : n ≠ k := fun e => h (e ▸ h')
      exact hw _ (lt_of_le_of_ne hn hne) h'

variable {K : Hy ℝ} {p : Hy ℕ} {d : Hy VField} {g : Hy Fabric} {B : Hy Box}
  {b : Bool} {r : ℝ} {z : Hy Circle}
  {f : Hy (Fin 2 → Fabric)} {u : Hy (Fin 2 → VField)} {w : Hy Brickwork}

private theorem meetsSlow_iff (h : Huge 0 K) :
    MeetsSlow K p d g B b r z f u w ↔
      ∀ n : ℕ, Ev (Meets p d g B b r z f u w ∧ depth K w n) := by
  constructor
  · intro hw n
    refine hw.meets.and ?_
    apply Filter.eventually_all.mpr
    intro i
    apply (Filter.eventually_all_finite (finite_Iic n)).mpr
    intro j _
    apply (Filter.eventually_all_finite (finite_Iic n)).mpr
    intro m _
    exact ((slow_iff h (cdGauge_valid j)).mp (hw.h_slow i j) m).and <|
      ((slow_iff h (cdGauge_valid j)).mp (hw.v_slow i j) m).and <|
      ((slow_iff h (cdGauge_valid j)).mp (hw.c_slow i j) m).and <|
      (negl_iff h (cdGauge_valid j)).mp (hw.tape_negl i j) m
  intro hw
  refine ⟨(hw 0).mono fun h => h.1, ?_, ?_, ?_, ?_⟩
  · exact fun i j => (slow_iff h (cdGauge_valid j)).mpr fun m =>
      (hw (max j m)).mono fun g => (g.2 i j (le_max_left ..) m (le_max_right ..)).1
  · exact fun i j => (slow_iff h (cdGauge_valid j)).mpr fun m =>
      (hw (max j m)).mono fun g => (g.2 i j (le_max_left ..) m (le_max_right ..)).2.1
  · exact fun i j => (slow_iff h (cdGauge_valid j)).mpr fun m =>
      (hw (max j m)).mono fun g => (g.2 i j (le_max_left ..) m (le_max_right ..)).2.2.1
  · exact fun i j => (negl_iff h (cdGauge_valid j)).mpr fun m =>
      (hw (max j m)).mono fun g => (g.2 i j (le_max_left ..) m (le_max_right ..)).2.2.2

public theorem meetsSlow_mold (h : Huge 0 K) (hw : MeetsSlow K p d g B b r z f u w) :
    MeetsSlow K p d g B b r z f u (mold K p d g B b r z f u) := by
  refine (meetsSlow_iff h).mpr fun n => ?_
  filter_upwards [(meetsSlow_iff h).mp hw n, h.const_lt (n : ℝ)] with i hi hn
  rw [mold]
  exact Classical.epsilon_spec (eps_depth (Meets p d g B b r z f u) K) n
    (Nat.le_floor hn.le) ⟨_, hi⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.House.Brick.makeSense

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick
