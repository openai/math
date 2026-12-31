module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.ControllerNet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.CalcTiny
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import Mathlib.Analysis.Calculus.DSlope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniform path estimates

Tools for [V] I5–6. We use tests by infinitesimal mismatch, both
for designing scalar networks and for justifying the collapse from
their smooth realization.

* `NoLoss`: coercivity test on arbitrary initial windows.
* `Tiny.series`: handling exponential tails uniformly.
* `Net.Tracking`: test this way to prove success (`Net.success`).
* `Net.Success.open`: perturb the net (including diffuse transfer).
* `diagonalize`, `Net.Via`, `Net.Cut`: circuit rewrites.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section

open scoped EvRW

open Set Filter Topology
open scoped Accelerate FastAdditive

/-! For the basic bounded/infinitesimal calculus of the same namespace,
see `Calc.Tiny`. -/

@[ev_congr] lemma Tiny.equiv_ev {E : Type} [NormedAddCommGroup E]
    {x y : ℋ E} (he : Ev (x = y)) : Tiny x ↔ Tiny y :=
  ⟨fun h => h.congr he, fun h => h.congr (he.mono fun h => h.symm)⟩

derive_ev Close, Bound

lemma nat_split (k : ℋ ℕ) : Ev (k = 0) ∨ ∃ j : ℋ ℕ, Ev (k = j + 1) := by
  rw [← Ev.exists_iff (r := fun j => k = j + 1), ← Ev.or_iff]
  evt []
  cases k with
  | zero => exact .inl rfl
  | succ _ => exact .inr ⟨_, rfl⟩

lemma nat_cases (k : ℋ ℕ) : (∃ i : ℕ, Ev (k = i)) ∨ Follows k atTop := by
  by_cases h : ∀ i : ℕ, Ev (i ≤ k)
  · exact .inr (tendsto_atTop.2 h)
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hi' : Ev (k ∈ Iio i) := (Ev.not_iff.mpr hi).mono fun h => lt_of_not_ge h
  obtain ⟨n, _, hn⟩ := Ev.exists_mem_const (finite_Iio i) hi'
  exact .inl ⟨n, hn⟩

/-! ### Path test -/

section
variable {E : Type} [NormedAddCommGroup E]

/-- Bounded on a window (all indices below `N`, a hypernatural). -/
def Mild (N : ℋ ℕ) (z : ℋ (ℕ → E)) : Prop :=
  ∀ k : ℋ ℕ, Ev (k < N) → Bound (z k)

/-- Infinitesimal on a window. -/
def Quiet (N : ℋ ℕ) (z : ℋ (ℕ → E)) : Prop :=
  ∀ k : ℋ ℕ, Ev (k < N) → Tiny (z k)

/-- No nonzero approximate kernel on any window. -/
def NoLoss (err : ℋ ((ℕ → E) → ℕ → E)) : Prop :=
  ∀ (N : ℋ ℕ) (z : ℋ (ℕ → E)), Mild N z → Quiet N (err z) → Quiet N z

lemma prefix_max (z : ℕ → E) {N : ℕ} (h : 0 < N) :
    ∃ k < N, ∀ i < N, ‖z i‖ ≤ ‖z k‖ := by
  simpa only [Finset.mem_range] using
    Finset.exists_max_image (Finset.range N) (fun k => ‖z k‖)
      ⟨0, Finset.mem_range.mpr h⟩

variable {err : (ℕ → E) → ℕ → E} {N : ℋ ℕ} {z : ℋ (ℕ → E)}

/-- Coercivity of a fixed system implies the infinitesimal mismatch
test even without assuming `Mild`. -/
lemma Coercive.quiet (h : Coercive err) (hz : Quiet N (err z)) : Quiet N z := by
  obtain ⟨C, _, hC⟩ := h
  intro k hk
  obtain ⟨j, hj, hm⟩ := Ev.exists_and.mp
    (hk.mono (fun hk => prefix_max (err z) ((Nat.zero_le _).trans_lt hk)))
  apply ((Bound.const C).mul_tiny (hz j hj).norm).of_le
  evt [hk, hm]
  exact hC N z _ hm k hk

theorem Coercive.noLoss (h : Coercive err) : NoLoss err :=
  fun _ _ _ => h.quiet

variable [NormedSpace ℝ E]

/-- Homogeneity assumption (real scalings). -/
def Scales (err : (ℕ → E) → ℕ → E) : Prop :=
  ∀ (r : ℝ) (z : ℕ → E), err (r • z) = r • err z

private lemma escape (h : ¬ Coercive err) (s : Scales err) {C : ℝ} (hC : 0 < C) :
    ∃ (N : ℕ) (z : ℕ → E), (∃ k < N, ‖z k‖ = 1) ∧
      ∀ i < N, ‖z i‖ ≤ 1 ∧ ‖err z i‖ ≤ C⁻¹ := by
  unfold Coercive at h
  push Not at h
  obtain ⟨n, w, r, hw, j, hj, hwj⟩ := h C hC
  obtain ⟨k, hk, hm⟩ := prefix_max w ((Nat.zero_le _).trans_lt hj)
  let d := ‖w k‖
  have h₁ : C * r < d := hwj.trans_le (hm j hj)
  have hr := (norm_nonneg _).trans (hw k hk)
  have hd : 0 < d := (mul_nonneg hC.le hr).trans_lt h₁
  have sc (x : ℕ → E) (i : ℕ) :
      ‖(d⁻¹ • x) i‖ = d⁻¹ * ‖x i‖ := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le]
  refine ⟨n, d⁻¹ • w, ⟨k, hk, (sc ..).trans (inv_mul_cancel₀ hd.ne')⟩, ?_⟩
  intro i hi
  rw [s, sc, sc]
  refine ⟨(inv_mul_le_iff₀ hd).mpr ?_, (inv_mul_le_iff₀ hd).mpr ?_⟩
  · rw [mul_one]
    exact hm i hi
  · apply (hw i hi).trans
    rw [← div_eq_mul_inv, le_div_iff₀ hC, mul_comm]
    exact h₁.le

/-- To test for coercivity, may assume `Mild` by normalizing. -/
theorem NoLoss.ev_coercive {err : ℋ ((ℕ → E) → ℕ → E)} (h : NoLoss err)
    (s : Ev (Scales err)) : Ev (Coercive err) := by
  by_contra h'
  let C : ℋ ℝ := Cur.n
  have big : Follows C atTop := tendsto_natCast_atTop_atTop.comp follows_n
  have ti : Tiny (C⁻¹) := tendsto_inv_atTop_zero.comp big
  have b : Ev (0 < C) := big.ev (eventually_gt_atTop 0)
  obtain ⟨n, hn⟩ := Ev.exists_iff.mp
    (((Ev.not_iff.mpr h').and (s.and b)).mono (fun h => escape h.1 h.2.1 h.2.2))
  obtain ⟨z, he, ha⟩ := Ev.exists_and.mp hn
  obtain ⟨k, hk, hu⟩ := Ev.exists_and.mp he
  have tiny : Tiny (z k) := by
    refine h n z ?_ ?_ k hk
    · intro i hi
      apply (Bound.const 1).of_le
      evt [ha, hi]
      exact (ha i hi).1
    · intro i hi
      apply ti.of_le
      evt [ha, hi]
      exact (ha i hi).2
  exact Ev.const_iff.mp
    ((hu.and (tiny.lt zero_lt_one)).mono fun h => h.2.ne h.1)

theorem NoLoss.coercive (h : NoLoss err) (s : Scales err) : Coercive err :=
  Ev.const_iff.mp (h.ev_coercive (Ev.all s))

end

/-! ### Exponential tails

Sum test for finite histories at time `k` (lag `k-i`). An estimate for
the worst boosted term, boosted by `exp (a * (k-i))` for some `a > 0`,
gives the same type of estimate for the sum by geometric summation.
We also use a variant: bounded boosted terms, plus infinitesimal terms
at finite lag, suffice for the sum to be infinitesimal. Indeed, boost
at half the rate and now even at infinite lag they're infinitesimal.
-/

def boost (a : ℝ) (k : ℕ) := Real.exp (a*k)

lemma boost_pos (a : ℝ) (k : ℕ) : 0 < boost a k := Real.exp_pos _

lemma boost_mul (a b : ℝ) (k : ℕ) :
    boost a k * boost b k = boost (a+b) k := by
  rw [boost, boost, boost, add_mul, Real.exp_add]

lemma boost_zero (k : ℕ) : boost 0 k = 1 := by
  rw [boost, zero_mul, Real.exp_zero]

lemma boost_le {a : ℝ} (ha : a ≤ 0) (k : ℕ) : boost a k ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha (Nat.cast_nonneg _))

lemma boost_bound {a : ℝ} (ha : a ≤ 0) (k : ℋ ℕ) : Bound (boost a k) :=
  (Bound.const 1).of_le (Ev.all ((Real.norm_of_nonneg (boost_pos a k).le).trans_le
    (boost_le ha k)))

lemma boost_tiny {a : ℝ} (ha : a < 0) {k : ℋ ℕ} (hk : Follows k atTop) :
    Tiny (boost a k) :=
  Real.tendsto_exp_atBot.comp
    ((tendsto_natCast_atTop_atTop.comp hk).const_mul_atTop_of_neg ha)

lemma boost_sum {a : ℝ} (ha : a < 0) {r k : ℕ} (hr : r ≤ k) :
    ∑ i ∈ Finset.range r, boost a (k-i) ≤ ∑' i, boost a i := by
  have hi : InjOn (fun i => k - i) ↑(Finset.range r) := by
    intro i hi j hj e
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    dsimp only at e
    omega
  rw [← Finset.sum_image (f := boost a) hi]
  have hs : Summable (boost a) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr ha)).congr ?_
    intro n
    rw [← Real.exp_nat_mul, mul_comm, boost]
  exact hs.sum_le_tsum _ (fun _ _ => (boost_pos ..).le)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma spike {a : ℝ} (ha : 0 < a) {r k : ℕ} (hr : r ≤ k)
    (hr' : 0 < r) (x : ℕ → E) :
    ∃ i < r, ‖∑ j ∈ Finset.range r, x j‖ ≤
      (∑' j, boost (-a) j) * ‖boost a (k-i) • x i‖ := by
  obtain ⟨i, hi, hm⟩ := prefix_max (fun i => boost a (k-i) • x i) hr'
  refine ⟨i, hi, (norm_sum_le ..).trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (boost_sum (neg_lt_zero.mpr ha) hr) (norm_nonneg _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm j (Finset.mem_range.mp hj))
    (boost_pos ..).le)
  rw [norm_smul, Real.norm_of_nonneg (boost_pos ..).le, ← mul_assoc,
    boost_mul, neg_add_cancel, boost_zero, one_mul]

variable {a : ℝ} {r k : ℋ ℕ} {x : ℋ (ℕ → E)}

omit [NormedSpace ℝ E] in
private lemma empty_sum (hr : ¬ Ev (0 < r)) : Tiny (∑ i ∈ Finset.range r, x i) := by
  apply Tiny.of_eq
  evt [Ev.not_iff.mpr hr] with hr
  rw [Nat.eq_zero_of_not_pos hr, Finset.range_zero, Finset.sum_empty]

lemma Bound.series (ha : 0 < a) (hr : Ev (r ≤ k))
    (h : ∀ i : ℋ ℕ, Ev (i < r) → Bound (boost a (k-i) • x i)) :
    Bound (∑ i ∈ Finset.range r, x i) := by
  by_cases hp : Ev (0 < r)
  · obtain ⟨i, hir, he⟩ := Ev.exists_and.mp ((hr.and hp).mono fun h => spike ha h.1 h.2 x)
    exact ((Bound.const _).mul (h i hir).norm).of_le he
  · exact (empty_sum hp).bound

lemma Tiny.boosted_series (ha : 0 < a) (hr : Ev (r ≤ k))
    (h : ∀ i : ℋ ℕ, Ev (i < r) → Tiny (boost a (k-i) • x i)) :
    Tiny (∑ i ∈ Finset.range r, x i) := by
  by_cases hp : Ev (0 < r)
  · obtain ⟨i, hir, he⟩ := Ev.exists_and.mp ((hr.and hp).mono fun h => spike ha h.1 h.2 x)
    exact ((Bound.const _).mul_tiny (h i hir).norm).of_le he
  · exact empty_sum hp

lemma Tiny.series (ha : 0 < a) (hr : Ev (r ≤ k))
    (h : ∀ i : ℋ ℕ, Ev (i < r) → Bound (boost a (k-i) • x i))
    (h' : ∀ i : ℋ ℕ, Ev (i < r) → ∀ j : ℕ, Ev (k-i = j) → Tiny (x i)) :
    Tiny (∑ i ∈ Finset.range r, x i) := by
  apply Tiny.boosted_series (half_pos ha) hr
  intro i hi
  rcases nat_cases (k-i) with ⟨j, hj⟩ | hl
  · evrw [hj]
    exact (Bound.const _).smul_tiny (h' i hi j hj)
  · apply ((boost_tiny (neg_neg_of_pos (half_pos ha)) hl).smul (h i hi)).congr
    evt []
    rw [smul_smul, boost_mul, ← sub_eq_neg_add, sub_half]

lemma Close.series {y : ℋ (ℕ → E)} (ha : 0 < a) (hr : Ev (r ≤ k))
    (hx : ∀ i : ℋ ℕ, Ev (i < r) → Bound (boost a (k-i) • x i))
    (hy : ∀ i : ℋ ℕ, Ev (i < r) → Bound (boost a (k-i) • y i))
    (h : ∀ i : ℋ ℕ, Ev (i < r) → ∀ j : ℕ, Ev (k-i = j) → Close (x i) (y i)) :
    Close (∑ i ∈ Finset.range r, x i) (∑ i ∈ Finset.range r, y i) := by
  simp only [Close, ← Finset.sum_sub_distrib]
  refine Tiny.series ha hr ?_ h
  intro i hi
  simp only [smul_sub]
  exact (hx _ hi).sub (hy _ hi)

end

/-! ### Test at a net -/

namespace Net

variable {U I J : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [Fintype I] [Fintype J]

lemma arrived_smul (n : Net U I J) (r : ℝ) (z : Path U J) (k : ℕ) :
    n.arrived (r • z) k = r • n.arrived z k := by
  cases k with
  | zero => exact (smul_zero r).symm
  | succ k =>
    change n.clock (r • (z k).1 + n.send (r • (z k).2)) = r • n.clock _
    rw [map_smul, ← smul_add, map_smul]

lemma error_scales (n : Net U I J) (F : Wiring I J) : Scales (n.error F) := by
  intro r z
  funext k
  have ho : n.output (r • z) k = r • n.output z k := by
    simp only [output, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul,
      smul_add, Finset.smul_sum]
  rw [Pi.smul_apply, error, error, Pi.smul_apply, arrived_smul, ho, map_smul, smul_sub]
  rfl

/-- State evolution up to infinitesimal errors on a window,
including the zero initial condition. -/
def StateOK (n : ℋ (Net U I J)) (N : ℋ ℕ) (z : ℋ (Path U J)) : Prop :=
  ∀ k : ℋ ℕ, Ev (k < N) → Close (z k).1 (n.arrived z k)

/-- Near-regulation: state evolution and wiring, both up to infinitesimal errors. -/
structure Tracking (n : ℋ (Net U I J)) (F : ℋ (Wiring I J)) (N : ℋ ℕ)
    (z : ℋ (Path U J)) : Prop where
  state : StateOK n N z
  wire (k : ℋ ℕ) (hk : Ev (k < N)) : Close (z k).2 (F (n.output z k))

variable {n : ℋ (Net U I J)} {F : ℋ (Wiring I J)}
  {N : ℋ ℕ} {z : ℋ (Path U J)}

lemma StateOK.zero (h : StateOK n N z) (hp : Ev (0 < N)) : Tiny (z 0).1 :=
  (h 0 hp).tiny Tiny.zero

lemma StateOK.step (h : StateOK n N z) (k : ℋ ℕ) (hk : Ev (k+1 < N)) :
    Close (z (k+1)).1 (n.step (z k).1 (z k).2) :=
  h _ hk

lemma StateOK.make (h0 : Ev (0 < N) → Tiny (z 0).1)
    (h1 : ∀ k : ℋ ℕ, Ev (k+1 < N) → Close (z (k+1)).1 (n.step (z k).1 (z k).2)) :
    StateOK n N z := by
  intro k hk
  rcases nat_split k with e | ⟨i, e⟩
  · evrw [e] at hk
    evrw [e]
    exact (h0 hk).close
  · evrw [e] at hk
    evrw [e]
    exact h1 i hk

lemma tracking_iff : Tracking n F N z ↔ Quiet N (n.error F z) := by
  constructor
  · intro h k hk
    exact (h.state k hk).diff.pair (h.wire k hk).diff
  · intro h
    exact ⟨fun k hk => (h k hk).fst, fun k hk => (h k hk).snd⟩

/-- To test success (even of an internal net and wiring), take any window,
any bounded approximately regulated path, and show it's infinitesimal. -/
theorem ev_success
    (h : ∀ (N : ℋ ℕ) (z : ℋ (Path U J)), Mild N z → Tracking n F N z → Quiet N z) :
    Ev (n.Success F) := by
  refine NoLoss.ev_coercive (err := n.error F) ?_ (Ev.all (error_scales _ _))
  exact fun N z hz he => h N z hz (tracking_iff.mpr he)

variable {n₀ : Net U I J} {F₀ : Wiring I J}

theorem success
    (h : ∀ (N : ℋ ℕ) (z : ℋ (Path U J)), Mild N z → Tracking n₀ F₀ N z → Quiet N z) :
    n₀.Success F₀ :=
  Ev.const_iff.mp (ev_success h)

/-- Conversely, success (of fixed data) ensures near-regulation forces
infinitesimal states and sends. No a priori bounds needed. -/
theorem Success.quiet (h : n₀.Success F₀) (ht : Tracking n₀ F₀ N z) : Quiet N z :=
  Coercive.quiet h (tracking_iff.mp ht)

/-! ### Openness -/

/-- Exponential echo bound (at positive `a`), uniform even for families. -/
def Decay (n : ℋ (Net U I J)) (a : ℝ) :=
  ∀ k : ℋ ℕ, Bound (boost a k • n.transfer k)

/-- Perturbation with uniform exponential tails. -/
structure Approaches (n : ℋ (Net U I J)) (n₀ : Net U I J) : Prop where
  clock : Cv n.clock n₀.clock
  send : Cv n.send n₀.send
  hear : Cv n.hear n₀.hear
  transfer (k : ℕ) : Cv (n.transfer k) (n₀.transfer k)
  decay : ∃ a, 0 < a ∧ Decay n a

variable {a : ℝ} {k : ℋ ℕ}

/-- The exponential bound passes to a limit: extract a single ordinary
bound `d` for all boosted transfers, then pass to limits at each ordinary lag. -/
lemma Decay.limit (h : Decay n a)
    (ht : ∀ i : ℕ, Cv (n.transfer i) (n₀.transfer i)) :
    Decay n₀ a := by
  obtain ⟨d, -, hd⟩ := Gauge.Dom.uniform_ordinary_one
    (x := fun k => boost a k • n.transfer k) (p := fun _ => True) (fun i _ => h i)
  have hb (i : ℕ) : ‖boost a i • n₀.transfer i‖ ≤ d :=
    le_of_tendsto ((ht i).const_smul (boost a i)).norm (hd.mono (fun h => h i trivial))
  exact fun k => (Bound.const d).of_le (Ev.all (hb k))

lemma Decay.terms (h : Decay n a) (hz : Mild N z) (hk : Ev (k < N)) :
    ∀ i : ℋ ℕ, Ev (i < k) →
      Bound (boost a (k-i) • n.transfer (k-i) (z i).2) := by
  intro i hi
  have hi' := (hi.and hk).mono (fun h => h.1.trans h.2)
  exact (h _).ap (hz i hi').snd

lemma Decay.mild (ha : 0 < a) (h : Decay n₀ a) (hz : Mild N z) :
    Mild N (n₀.output z) := by
  intro k hk
  exact (((hz k hk).fst.map _).add ((hz k hk).snd.map _)).add
    (Bound.series ha (Ev.all le_rfl) (h.terms hz hk))

lemma Decay.quiet (ha : 0 < a) (h : Decay n₀ a) (hz : Quiet N z) :
    Quiet N (n₀.output z) := by
  intro k hk
  refine (((hz k hk).fst.map _).add ((hz k hk).snd.map _)).add
    (Tiny.boosted_series ha (Ev.all le_rfl) ?_)
  intro i hi
  have hi' := (hi.and hk).mono (fun h => h.1.trans h.2)
  exact (h _).apTiny (hz i hi').snd

/-- Readings of a perturbed system differ infinitesimally on bounded paths. -/
lemma Approaches.output (h : Approaches n n₀) (hz : Mild N z) (hk : Ev (k < N)) :
    Close (n.output z k) (n₀.output z k) := by
  obtain ⟨a, ha, hd⟩ := h.decay
  refine (((Close.of_cv h.hear).ap (hz k hk).fst).add
    ((Close.of_cv (h.transfer 0)).ap (hz k hk).snd)).add ?_
  refine Close.series ha (Ev.all le_rfl) (hd.terms hz hk)
    ((hd.limit h.transfer).terms hz hk) ?_
  intro i hi j hj
  evrw [hj]
  have hi' := (hi.and hk).mono (fun h => h.1.trans h.2)
  exact (Close.of_cv (h.transfer j)).ap (hz i hi').snd

/-- Success persists: a test path for the perturbed net also tracks the limit net. -/
theorem Success.open (hs : n₀.Success F₀) (h : Approaches n n₀)
    (hF : Cv F F₀) : Ev (n.Success F) := by
  apply ev_success
  intro N z hz ht
  refine hs.quiet ⟨StateOK.make ht.state.zero ?_, ?_⟩
  · intro k hk
    have hm := hz k (hk.mono fun h => Nat.lt_of_succ_lt h)
    exact (ht.state.step k hk).trans
      ((Close.of_cv h.clock).apBoth (.add .refl ((Close.of_cv h.send).ap hm.snd)) (.const _)
        (hm.fst.add (hm.snd.map _)))
  · intro k hk
    obtain ⟨a, ha, hd⟩ := h.decay
    exact (ht.wire k hk).trans ((Close.of_cv hF).apBoth (h.output hz hk) (.const _)
      ((hd.limit h.transfer).mild ha hz k hk))

end Net

/-! ### Matrix tools -/

section
variable {I J E : Type}

lemma unit_self (i : I) : unit i i = 1 := by classical exact Pi.single_eq_same ..

lemma unit_ne {i j : I} (h : j ≠ i) : unit i j = 0 := by
  classical exact Pi.single_eq_of_ne h _

lemma unit_apply [DecidableEq I] (i j : I) :
    unit i j = if j = i then 1 else 0 := by
  split
  · subst j
    exact unit_self i
  · exact unit_ne ‹_›

variable [Fintype I] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cols_apply (a : I → E) (v : Vec I) :
    cols a v = ∑ i, v i • a i := by
  rw [cols, sum_apply]
  rfl

lemma cols_unit (a : I → E) (i : I) : cols a (unit i) = a i := by
  classical
  rw [cols_apply, unit, Fintype.sum_single_smul, one_smul]

lemma expand (v : Vec I) : ∑ i, v i • unit i = v := by
  classical
  simp only [unit, ← Pi.single_smul', smul_eq_mul, mul_one, LinearMap.sum_single_apply]

lemma expand_map (L : Vec I →L[ℝ] E) (v : Vec I) :
    L v = ∑ i, v i • L (unit i) := by
  simp only [← map_smul, ← map_sum, expand]

lemma matrix_ext {L M : Vec I →L[ℝ] E} (h : ∀ i, L (unit i) = M (unit i))
    (v : Vec I) : L v = M v := by
  rw [expand_map L, expand_map M]
  simp only [h]

lemma as_cols (L : Vec I →L[ℝ] E) : cols (fun i => L (unit i)) = L := by
  apply ContinuousLinearMap.ext
  exact matrix_ext (fun i => cols_unit ..)

lemma diagonal_apply (g : I → ℝ) (v : Vec I) (i : I) :
    diagonal g v i = g i * v i := rfl

open ContinuousLinearMap

lemma cv_cols {a : ℋ (I → E)} {b : I → E} (h : ∀ i, Cv (a i) (b i)) :
    Cv (cols a) (cols b) := by
  simp only [cols]
  apply tendsto_finsetSum
  intro i _
  exact (h i).post (smulRightL ℝ (Vec I) E (proj i)).continuous.continuousAt

lemma cv_matrix {A : ℋ (Vec I →L[ℝ] E)} {B : Vec I →L[ℝ] E}
    (h : ∀ i, Cv (A (unit i)) (B (unit i))) : Cv A B := by
  simpa only [as_cols] using cv_cols (a := fun i => A (unit i))
    (b := fun i => B (unit i)) h

lemma Bound.matrix {A : ℋ (Vec I →L[ℝ] E)} (h : ∀ i, Bound (A (unit i))) :
    Bound A := by
  refine Bound.congr ?_ (Ev.all (as_cols A))
  simp only [cols]
  exact Bound.sum (fun i _ => (h i).map (smulRightL ℝ (Vec I) E (proj i)))

lemma cv_diagonal {g : ℋ (I → ℝ)} {g₀ : I → ℝ} (h : ∀ i, Cv (g i) (g₀ i)) :
    Cv (diagonal g) (diagonal g₀) :=
  cv_matrix (fun i => tendsto_pi_nhds.mpr fun j => (h j).mul_const (unit i j))

omit [Fintype I] in
lemma cv_rows {a : ℋ (I → E →L[ℝ] ℝ)} {b : I → E →L[ℝ] ℝ}
    (h : ∀ i, Cv (a i) (b i)) : Cv (ContinuousLinearMap.pi a) (ContinuousLinearMap.pi b) := by
  have h' : Cv a b := tendsto_pi_nhds.mpr h
  exact h'.post (piEquivL ℝ E (fun _ : I => ℝ)).continuous.continuousAt

/-- Copy coordinates. -/
def pull (f : J → I) : Wiring I J := ContinuousLinearMap.pi fun j => proj (f j)

/-- Gather (sum) coordinates. -/
def gather (f : J → I) : Wiring J I := cols fun j => unit (f j)

lemma gather_unit (f : J → I) (j : J) : gather f (unit j) = unit (f j) :=
  cols_unit ..

lemma gather_pull (e : J ≃ I) (v : Vec I) : gather e (pull e v) = v := by
  rw [gather, cols_apply]
  exact (Equiv.sum_comp e (fun i => v i • unit i)).trans (expand v)

lemma diagonal_reindex (e : J ≃ I) (g : I → ℝ) (v : Vec I) :
    gather e (diagonal (g ∘ e) (pull e v)) = diagonal g v :=
  gather_pull e (diagonal g v)

/-- Factor wiring via a diagonal on (copies of) its endpoints;
use only actual nonzero wires. -/
theorem diagonalize (F : Wiring I J) :
    ∃ (A : Type) (_ : Fintype A) (r : A → I) (s : A → J) (g : A → ℝ),
      (∀ a, F (unit (r a)) (s a) ≠ 0) ∧
      ∀ v, gather s (diagonal g (pull r v)) = F v := by
  classical
  let c (p : I × J) := F (unit p.1) p.2
  let P p := c p ≠ 0
  refine ⟨Subtype P, inferInstance, fun a => a.val.1, fun a => a.val.2, fun a => c a.val,
    fun a => a.property, fun v => ?_⟩
  rw [gather, cols_apply]
  let u p := (c p * v p.1) • unit p.2
  change ∑ a : Subtype P, u a.val = _
  have all : ∑ a : Subtype P, u a.val = ∑ p, u p := by
    refine Fintype.sum_of_injective _ Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro p hp
    have : c p = 0 := not_ne_iff.mp fun ne => hp ⟨⟨p, ne⟩, rfl⟩
    simp only [u, this, zero_mul, zero_smul]
  rw [all, Fintype.sum_prod_type, expand_map F]
  apply Finset.sum_congr rfl
  intro i _
  rw [← expand (F (unit i)), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul, mul_comm]

end

/-! ### Two wiring transformations -/

namespace Net

variable {U I J I' J' : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [Fintype I] [Fintype J] [Fintype I'] [Fintype J']

/-- Factor one net through another by preprocessing sends and
postprocessing readings. -/
structure Via (n : Net U I J) (n' : Net U I' J') (Q : Wiring I I')
    (P : Wiring J' J) : Prop where
  clock : n'.clock = n.clock
  send (u) : n'.send u = n.send (P u)
  hear (x) : n'.hear x = Q (n.hear x)
  transfer (k u) : n'.transfer k u = Q (n.transfer k (P u))

omit [NormedSpace ℝ U] in
def collect (P : Wiring J' J) (w : Path U J') : Path U J :=
  fun k => ((w k).1, P (w k).2)

variable {n : Net U I J} {n' : Net U I' J'} {Q : Wiring I I'} {P : Wiring J' J}
  {F : Wiring I J} {F' : Wiring I' J'}

lemma Via.arrived (h : Via n n' Q P) (w : Path U J') (k : ℕ) :
    n'.arrived w k = n.arrived (collect P w) k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Net.arrived, Net.arrived, step, step, h.clock, h.send]
    rfl

lemma Via.output (h : Via n n' Q P) (w : Path U J') (k : ℕ) :
    n'.output w k = Q (n.output (collect P w) k) := by
  simp only [Net.output, h.hear, h.transfer, map_add, map_sum, collect]

variable {a : ℝ}

lemma output_sub (n : Net U I J) (x y : Path U J) (k : ℕ) :
    n.output (x-y) k = n.output x k - n.output y k := by
  simp only [output, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, map_sub, Finset.sum_sub_distrib]
  rw [sub_add_sub_comm, sub_add_sub_comm]

lemma Decay.close (ha : 0 < a) (hd : Decay n a) {N : ℋ ℕ} {x y : ℋ (Path U J)}
    (hz : ∀ k : ℋ ℕ, Ev (k < N) → Close (x k) (y k))
    (k : ℋ ℕ) (hk : Ev (k < N)) : Close (n.output x k) (n.output y k) := by
  have h : Quiet N (x-y) := hz
  exact (hd.quiet ha h k hk).congr (Ev.all (output_sub ..))

/-- Factoring transports success. In particular we can split
wires (duplicate readings, gather sends), or pad unused ports. -/
theorem Via.success (h : Via n n' Q P) (ha : 0 < a) (hd : Decay n a)
    (e : ∀ v, P (F' (Q v)) = F v) :
    n.Success F ↔ n'.Success F' := by
  constructor
  · intro hs
    apply Net.success
    intro N w _ hw
    -- Collect via P: resulting path tracks n, thus is infinitesimal.
    have hq : Quiet N (collect P w) := by
      refine hs.quiet ⟨?_, ?_⟩
      · intro k hk
        simp only [← h.arrived]
        exact hw.state k hk
      · intro k hk
        have hi := (hw.wire k hk).map P
        simp only [h.output, e] at hi
        exact hi
    intro k hk
    -- Recover original sends using output continuity (from decay).
    exact (hq k hk).fst.pair ((hw.wire k hk).tiny (by
      simp only [h.output]
      exact ((hd.quiet ha hq k hk).map _).map _))
  · intro hs
    apply Net.success
    intro N z _ hz
    -- Lift: produce sends in the new bank from the known readings.
    let w : ℋ (Path U J') := fun k => ((z k).1, F' (Q (n.output z k)))
    have hc (k : ℋ ℕ) (hk : Ev (k < N)) : Close (z k) (collect P w k) := by
      simp only [collect, w, e]
      exact Close.refl.pair (hz.wire k hk)
    -- Thus tracks n': use closeness after P and output continuity.
    have hq : Quiet N w := by
      refine hs.quiet ⟨StateOK.make hz.state.zero ?_, ?_⟩
      · intro k hk
        simp only [step, h.clock, h.send]
        have hck := hc k (hk.mono fun h => Nat.lt_of_succ_lt h)
        exact (hz.state.step k hk).trans ((hck.fst.add (hck.snd.map _)).map _)
      · intro k hk
        simp only [h.output]
        exact ((hd.close ha hc k hk).map Q).map F'
    intro k hk
    exact (hc k hk).tiny ((hq k hk).fst.pair ((hq k hk).snd.map _))

/-- Remove a zero-lag link matrix `M`. -/
structure Cut (n r : Net U I J) (M : Wiring J I) : Prop where
  clock : n.clock = r.clock
  send : n.send = r.send
  hear : n.hear = r.hear
  now : n.transfer 0 = r.transfer 0 + M
  later (k : ℕ) (hk : 0 < k) : n.transfer k = r.transfer k

variable {r : Net U I J} {M : Wiring J I}

lemma Cut.output (h : Cut n r M) (z : Path U J) (k : ℕ) :
    r.output z k = n.output z k - M (z k).2 := by
  have e : ∑ i ∈ Finset.range k, n.transfer (k-i) (z i).2 =
      ∑ i ∈ Finset.range k, r.transfer (k-i) (z i).2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h.later _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))]
  rw [Net.output, Net.output, h.hear, h.now, add_apply, e,
    ← add_assoc _ _ (M (z k).2), add_right_comm _ (M (z k).2), add_sub_cancel_right]

/-- Eliminate links, charging their effect to a purely static
change of wiring. -/
theorem Cut.success (h : Cut n r M) {W : Wiring I J}
    (e : ∀ v, W (v - M (F v)) = F v) (hs : r.Success W) :
    n.Success F := by
  apply Net.success
  intro N z _ ht
  refine hs.quiet ⟨StateOK.make ht.state.zero ?_, ?_⟩
  · intro k hk
    simpa only [step, h.clock, h.send] using ht.state.step k hk
  · intro k hk
    simp only [h.output]
    have hw := ht.wire k hk
    refine hw.trans (Close.trans (Close.of_eq (Ev.all (e _).symm)) ?_)
    exact (Close.refl.sub (hw.symm.map M)).map W

end Net

/-! ### Self gain

Write the gain via `gainSlope`, exp's desingularized slope at
zero; `gain_deriv` for the self-interaction ODE.
-/

def gainSlope : ℝ → ℝ := dslope Real.exp 0

lemma gainSlope_zero : gainSlope 0 = 1 := by
  rw [gainSlope, dslope_same, (Real.hasDerivAt_exp _).deriv, Real.exp_zero]

lemma gainSlope_mul (x : ℝ) : x * gainSlope x = Real.exp x - 1 := by
  simpa only [Real.exp_zero, sub_zero] using! sub_smul_dslope Real.exp 0 x

lemma gainSlope_cont : Continuous gainSlope :=
  continuousOn_univ.mp ((continuousOn_dslope Filter.univ_mem).mpr
    ⟨Real.continuous_exp.continuousOn, (Real.hasDerivAt_exp _).differentiableAt⟩)

lemma gain_eq (k g : ℝ) : gain k g = g * gainSlope (k*g) := by
  unfold gain
  split
  · subst k
    rw [zero_mul, gainSlope_zero, mul_one]
  · rw [div_eq_iff ‹_›, mul_comm _ k, ← mul_assoc, gainSlope_mul]

lemma gain_zero (k : ℝ) : gain k 0 = 0 := by rw [gain_eq, zero_mul]

lemma cv_gain {k g : ℋ ℝ} {k₀ g₀ : ℝ} (hk : Cv k k₀) (hg : Cv g g₀) :
    Cv (gain k g) (gain k₀ g₀) := by
  simp only [gain_eq]
  exact hg.mul (gainSlope_cont.continuousAt.tendsto.comp (hk.mul hg))

lemma gain_exp_eq (k g : ℝ) : 1 + k * gain k g = Real.exp (k*g) := by
  rw [gain_eq, ← mul_assoc, gainSlope_mul, add_sub_cancel]

lemma gain_deriv (k g : ℝ) :
    HasDerivAt (gain k) (1 + k * gain k g) g := by
  rw [gain_exp_eq]
  unfold gain
  by_cases e : k = 0
  · subst k
    simp only [ite_eq_left, zero_mul, Real.exp_zero]
    exact hasDerivAt_id _
  · simp only [ite_eq_right e]
    simpa only [mul_one, mul_div_cancel_right₀ _ e] using!
      ((((hasDerivAt_id' g).const_mul k).exp).sub_const 1).div_const k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard
