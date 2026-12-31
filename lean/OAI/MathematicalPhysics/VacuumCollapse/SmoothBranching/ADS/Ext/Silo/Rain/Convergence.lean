module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.River
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Passage to the limit in compact iterations

ADS. In particular, convergence through all finite
orders from fast decay of the successive changes through increasing
orders, with a tail bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff

/-! ## Convergence through all orders -/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℕ → E → F} {s : Set E} {k : ℕ → ℕ} {e : ℕ → ℝ}

/-- Decay through increasing orders. -/
structure Rapid (f : ℕ → E → F) (s : Set E) (k : ℕ → ℕ) (e : ℕ → ℝ) : Prop where
  open_set : IsOpen s
  mono : Monotone k
  high : Tendsto k atTop atTop
  small : Tendsto e atTop (𝓝 0)
  cd (i : ℕ) (x : E) : x ∈ s → ContDiffAt ℝ ∞ (f i) x
  change (i : ℕ) (x : E) : x ∈ s → jnorm (k i) (f (i+1) - f i) x ≤ e i - e (i+1)

def endState (f : ℕ → E → F) : E → F := fun x => limUnder atTop fun i => f i x

namespace Rapid
open Extensions
variable (h : Rapid f s k e)
include h

theorem span {x : E} (hx : x ∈ s) {i j : ℕ} (hij : i ≤ j) :
    jnorm (k i) (f j - f i) x ≤ e i - e j := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [sub_self, sub_self]
    simp [jnorm_le_iff, iteratedFDeriv_zero]
  | succ j hij ih =>
    have hc l : ContDiffAt ℝ (k i) (f l) x := (h.cd _ x hx).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [← sub_add_sub_cancel (f (j+1)) (f j) (f i)]
    exact (jnorm_add ((hc _).sub (hc _)) ((hc _).sub (hc _))).trans
      ((add_le_add ((jnorm_mono (h.mono hij)).trans (h.change _ _ hx)) ih).trans
        (by rw [add_comm, sub_add_sub_cancel]))

theorem nonneg {x : E} (hx : x ∈ s) (i : ℕ) : 0 ≤ e i :=
  le_of_tendsto h.small <| (eventually_ge_atTop i).mono fun _ hij =>
    sub_nonneg.mp ((jnorm_nonneg ..).trans <| h.span hx hij)

theorem span_le {x : E} (hx : x ∈ s) {i j : ℕ} (hij : i ≤ j) :
    jnorm (k i) (f j - f i) x ≤ e i :=
  (h.span hx hij).trans (sub_le_self _ <| h.nonneg hx j)

theorem tendsto [CompleteSpace F] {x : E} (hx : x ∈ s) :
    Tendsto (fun j => f j x) atTop (𝓝 (endState f x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_tendsto_0' e (fun i j hij => ?_) h.small
  rw [dist_comm, dist_eq_norm]
  exact (norm_le_jnorm _ (f j - f i) x).trans (h.span_le hx hij)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Smooth convergence. -/
theorem tendsCAt {x : E} (hx : x ∈ s) :
    TendsCAt ∞ atTop f (endState f) x := by
  refine .infty fun n => ?_
  obtain ⟨i, hi⟩ := (h.high.eventually (eventually_ge_atTop (n+1))).exists
  have hm : ((n+1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hs : ∀ᶠ y in 𝓝 x, y ∈ s := h.open_set.mem_nhds hx
  have ht : TendsCAt ∞ (atTop : Filter ℕ) (fun _ => f i) (f i) x :=
    (h.cd i _ hx).tendsCAt
  refine .ascoli_of_pointwise (B := e i + (jnorm (n+1) (f i) x + 1)) ?_
    (hs.mono fun _ hy => h.tendsto hy)
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop i), tendsto_snd.eventually hs,
    (ht.tendsto_jnorm hm).eventually_le_const (lt_add_one _)] with ⟨j,y⟩ hij hy hb
  have hc l := (h.cd l _ hy).of_le hm
  refine ⟨by simpa only [Nat.cast_add, Nat.cast_one] using hc j, ?_⟩
  change jnorm _ (f j) y ≤ _
  rw [← sub_add_cancel (f j) (f i)]
  exact (jnorm_add ((hc _).sub (hc _)) (hc _)).trans
    (add_le_add ((jnorm_mono hi).trans <| h.span_le hy hij) hb)

/-- Quantitative tail. -/
theorem tail {x : E} (hx : x ∈ s) (i : ℕ) :
    jnorm (k i) (endState f - f i) x ≤ e i := by
  have ht : TendsCAt ∞ atTop (fun j => f j - f i) (endState f - f i) x :=
    (h.tendsCAt hx).sub (h.cd i _ hx).tendsCAt
  apply le_of_tendsto (ht.tendsto_jnorm (WithTop.coe_le_coe.mpr le_top))
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop i),
    tendsto_snd.eventually (eventually_mem_set.mpr (h.open_set.mem_nhds hx))]
    with _ hij hy using h.span_le hy hij

end Rapid
end

/-! ## Quantitative tails and synchronization

Marks `i`; use the same mark in each lane. Increasing orders and
increasing exponents. Log frequency in any one lane bounded by a fixed
multiple of log frequency in any other; thus to compare an error in one
lane with a derivative cost in another it suffices to ultimately separate
the exponents by every fixed factor.
-/

open Ultra Stage
variable [Request] [Design] [Forecast]

/-- Budgeted error at a slot. -/
def due (a : Mark) (q : ℚ) : ℝ := (a.X ^ a.page.v q)⁻¹

section
variable {a : Mark} {p q : ℚ}

theorem due_pos : 0 < due a q := inv_pos.mpr (pow_pos a.X_pos _)

theorem due_le (hp : Menu.Valid p) (hq : Menu.Valid q) (hpq : p < q) :
    due a q ≤ due a p :=
  inv_anti₀ (pow_pos a.X_pos _) <|
    pow_le_pow_right₀ a.one_lt_X.le (a.page.lt hp hq hpq).le

/-- Allow the tail after the next step. -/
theorem due_drop (hp : Menu.Valid p) (hq : Menu.Valid q) (hpq : p < q)
    (hx : 2 ≤ a.X) : due a q ≤ due a p - due a.next p := by
  have hx2 : (0 : ℝ) < 2 := by norm_num
  have aux (n : ℕ) (hn : a.page.v p < n) : (a.X ^ n)⁻¹ ≤ due a p / 2 := by
    rw [due, div_eq_mul_inv, ← mul_inv]
    apply inv_anti₀ (mul_pos (pow_pos a.X_pos _) hx2)
    apply le_trans (mul_le_mul_of_nonneg_left hx (pow_nonneg a.X_pos.le _))
    rw [← pow_succ]
    exact pow_le_pow_right₀ a.one_lt_X.le hn
  have drop : due a.next p ≤ due a p / 2 := by
    rw [due, a.X_next, a.F_eq, ← pow_mul]
    refine aux _ ((a.page_next.le p).trans_lt ?_)
    exact lt_mul_of_one_lt_left (a.next.page.pos hp) a.one_lt_stride
  exact (aux _ (a.page.lt hp hq hpq)).trans <| by linarith only [drop]

theorem due_le_X (hq : Menu.Valid q) : due a q ≤ a.X⁻¹ := by
  apply inv_anti₀ a.X_pos
  conv_lhs => rw [← pow_one a.X]
  exact pow_le_pow_right₀ a.one_lt_X.le (a.page.pos hq)
end

variable [Block] [Play] [UIdx]

/-- Mark for lane `l`, year `i`. -/
abbrev year (l : Lane) (i : ℕ) : Mark := Play.mark l i

theorem year_succ (l : Lane) (i : ℕ) : year l (i+1) = (year l i).next := by
  rw [year, Nat.cast_add, Nat.cast_one]
  rfl

theorem year_mono (l : Lane) (p : ℚ) :
    Monotone (fun i => (year l i).page.v p) :=
  fun _ _ h => Play.sched.page_mono (Nat.cast_le.mpr h) _

theorem year_grow (l : Lane) {p : ℚ} (hp : Menu.Fine p) :
    Tendsto (fun i => (year l i).page.v p) atTop atTop :=
  (Play.sched.grow hp).comp tendsto_natCast_atTop_atTop

theorem year_X (l : Lane) : Tendsto (fun i => (year l i).X) atTop atTop :=
  (Play.album l).X_grow.comp tendsto_natCast_atTop_atTop

theorem year_due (l : Lane) {p : ℚ} (hp : Menu.Valid p) :
    Tendsto (fun i => due (year l i) p) atTop (𝓝 0) :=
  squeeze_zero (fun _ => due_pos.le) (fun _ => due_le_X hp) (year_X l).inv_tendsto_atTop

theorem year_base (l : Lane) [Forecast.Ready] {p : ℚ} (hp : Menu.Valid p) (i : ℕ) :
    s p ≤ (year l i).page.v p := by
  rw [← firstMenu_v hp, ← Play.first]
  exact Play.sched.page_mono (Int.natCast_nonneg _) _

theorem year_compare (l l' : Lane) :
    ∃ n : ℕ, ∀ i, (year l i).X ≤ (year l' i).X ^ n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (year l 0).X (year l' 0).one_lt_X
  refine ⟨n, fun i => ?_⟩
  induction i with
  | zero => exact hn.le
  | succ i ih =>
    rw [year_succ, year_succ, Mark.X_next, Mark.X_next, Mark.F_eq, Mark.F_eq,
      ← pow_mul, mul_comm _ n, pow_mul]
    exact pow_le_pow_left₀ (year l i).X_pos.le ih _

/-- Eventually any two runs at the same step have the budgeted
errors separated in the expected order, even raising the larger
error to any fixed power. -/
theorem year_sep (l l' : Lane) {p q : ℚ} (hp : Menu.Fine p) (hq : Menu.Fine q)
    (hpq : p < q) (k : ℕ) :
    ∀ᶠ i in atTop, due (year l' i) q ≤ due (year l i) p ^ k := by
  obtain ⟨n, hn⟩ := year_compare l l'
  filter_upwards [(year_grow l hp).eventually (eventually_ge_atTop (n*k))] with i hi
  rw [due, due, inv_pow, ← pow_mul]
  apply inv_anti₀ (pow_pos (year l i).X_pos _)
  apply (pow_le_pow_left₀ (year l i).X_pos.le (hn i) _).trans
  rw [← pow_mul]
  apply pow_le_pow_right₀ (year l' i).one_lt_X.le
  let m := (year l i).page
  change n * (m.v p * k) ≤ m.v q
  rw [mul_left_comm]
  calc
    _ ≤ m.v p * m.v p := Nat.mul_le_mul_left _ hi
    _ ≤ m.v p ^ (m.v p + 2^4096) := by
      rw [← pow_two]
      exact pow_le_pow_right₀ (m.pos hp.1)
        (Nat.le_add_right_of_le (m.one_lt hp.1))
    _ ≤ _ := (Slot.pow_step _).le.trans (m.step hp.1 hq.1 hpq)

/-- Initial comparison target exponent. -/
def aim : Lane → ℕ
  | .main => s 640
  | .disk _ => s 555

omit [Forecast] [Play] [UIdx] in
theorem aim_le (l : Lane) : (aim l : ℝ) ≤ l.startWt := by
  cases l <;> rw [aim, Lane.startWt] <;> price []

theorem year_initial (l : Lane) {p : ℚ} (hp : Menu.Valid p) :
    due (year l 0) p ≤ d ^ aim l := by
  apply (due_le_X hp).trans
  rw [year, Nat.cast_zero, Play.X_zero, Lane.start, ← Real.rpow_neg d_pos.le,
    neg_neg, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le (aim_le l)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain
