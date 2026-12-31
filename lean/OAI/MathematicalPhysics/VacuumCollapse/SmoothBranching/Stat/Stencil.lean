module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic

/-!
# Norming grids for finite-band synthesis

For high probability amplitude estimates in Rf5, Rf8 and related arguments.
`points`, `rows`, `peak`, `peak_rows`: to control the sup norm of a Fourier
synthesis of finite bandwidth, it suffices to have bounds on a grid
(of polynomial size in the bandwidth), or against finitely many rows of
controlled norm, one per grid point and component.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Stencil

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped FilterAll

open Set Micro Ultra

variable {n : ℕ}

/-- Left sampling of the unit interval. -/
def ticks (L : ℝ) : Finset ℝ :=
  (Finset.range (⌊L⌋₊ + 1)).image (fun i : ℕ => i / L)

theorem ticks_card (L : ℝ) : (ticks L).card ≤ ⌊L⌋₊ + 1 :=
  Finset.card_image_le.trans_eq (Finset.card_range _)

theorem ticks_card' {L : ℝ} (h : 0 ≤ L) : ((ticks L).card : ℝ) ≤ L + 1 := by
  apply (Nat.cast_le (α := ℝ) |>.mpr (ticks_card _)).trans
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left (Nat.floor_le h) _

theorem ticks_subset {L : ℝ} (h : 0 < L) : ↑(ticks L) ⊆ Icc (0 : ℝ) 1 := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨by positivity, (div_le_one h).mpr
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans (Nat.floor_le h.le))⟩

theorem mem_ticks_near {L t : ℝ} (h : 0 < L) (ht : t ∈ Icc 0 1) :
    ∃ s ∈ ticks L, s ≤ t ∧ |t - s| ≤ 1 / L := by
  let i := ⌊t * L⌋₊
  have hi : i ≤ ⌊L⌋₊ := Nat.floor_mono (mul_le_of_le_one_left h.le ht.2)
  have hs : ↑i / L ≤ t := (div_le_iff₀ h).mpr (Nat.floor_le (mul_nonneg ht.1 h.le))
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)), hs, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hs), le_div_iff₀ h, sub_mul, div_mul_cancel₀ _ h.ne']
  exact (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one (t * L)).le)

def gridPoints (n : ℕ) (L : ℝ) : Finset (V n) :=
  Fintype.piFinset fun _ => ticks L

theorem gridPoints_card (n : ℕ) {L : ℝ} (h : 0 ≤ L) :
    ((gridPoints n L).card : ℝ) ≤ (L+1)^n := by
  simp only [gridPoints, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (ticks_card' h) _

theorem gridPoints_subset {L : ℝ} (h : 0 < L) :
    ↑(gridPoints n L) ⊆ Icc (0 : V n) 1 := by
  intro x hx
  have k i := ticks_subset h (Fintype.mem_piFinset.mp hx i)
  exact ⟨fun i => (k i).1, fun i => (k i).2⟩

theorem gridPoints_near {L : ℝ} (h : 0 < L) {x : V n} (hx : x ∈ Icc 0 1) :
    ∃ y ∈ gridPoints n L, ‖x - y‖ ≤ 1 / L := by
  choose y hy _ hxy using fun i => mem_ticks_near h (t := x i) ⟨hx.1 i, hx.2 i⟩
  refine ⟨y, Fintype.mem_piFinset.mpr hy, (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  exact fun i => hxy i

theorem osc_lip (k : Λ n) (x y : V n) :
    ‖osc k x - osc k y‖ ≤ n * ‖freq k‖ * ‖x-y‖ := by
  apply (norm_cis_sub_le _ _).trans
  rw [← dotProduct_sub, ← Real.norm_eq_abs]
  unfold dotProduct
  have per (i : Fin n) : ‖freq k i * (x-y) i‖ ≤ ‖freq k‖ * ‖x-y‖ := by
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm _ i) (norm_le_pi_norm _ i) (norm_nonneg _) (norm_nonneg _)
  rw [mul_assoc]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    using norm_sum_le_of_le Finset.univ (fun i _ => per i)

open MeasureTheory

theorem coeff_le_peak {u : Arr (Λ n)} (hu : Summable u) {a : ℝ}
    (h : ∀ x, ‖synth u x‖ ≤ a) (k) : ‖u k‖ ≤ a := by
  have hI := integrable_tvol (continuous_synth hu)
  rw [← analyze_synth hu]
  exact (norm_analyze_le hI k).trans (by
    simpa using integral_mono hI.norm (integrable_const a) h)

theorem synth_lip {r a : ℝ} {u : Arr (Λ n)}
    (hu : Supported (freqBall n r) u)
    (hr : 1 ≤ r) (h : ∀ x, ‖synth u x‖ ≤ a) (x y) :
    ‖synth u x - synth u y‖ ≤ ((2*r)^n * n * r) * ‖x-y‖ * a := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have ha := le_trans (norm_nonneg _) (h x)
  simp only [synth_sum _ hu, ← Finset.sum_sub_distrib, ← sub_mul]
  have per (k) (hk : k ∈ freqBall n r) :
      ‖(osc k x - osc k y) * u k‖ ≤ n * r * ‖x-y‖ * a := by
    rw [norm_mul]
    refine mul_le_mul ((osc_lip ..).trans ?_)
      (coeff_le_peak (summable_of_ne_finset_zero hu) h k) (norm_nonneg _) (by positivity)
    gcongr
    exact mem_freqBall.mp hk
  refine (norm_sum_le_of_le _ per).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_right (card_freqBall_le' hr) (by positivity)

def gridRate (n : ℕ) (r : ℝ) := 1 + 2 * ((2*r)^n * n * r)
/-- A norming grid. -/
def points (n : ℕ) (r : ℝ) := gridPoints n (gridRate n r)

theorem gridRate_pos {r : ℝ} (hr : 1 ≤ r) : 0 < gridRate n r := by
  have := zero_lt_one.trans_le hr
  unfold gridRate
  positivity

theorem points_card (n : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ((points n r).card : ℝ) ≤ (gridRate n r + 1)^n :=
  gridPoints_card n (gridRate_pos hr).le

theorem points_subset {r : ℝ} (hr : 1 ≤ r) :
    ↑(points n r) ⊆ Icc (0 : V n) 1 :=
  gridPoints_subset (gridRate_pos hr)

/-- At some grid point we capture the peak to within a factor of two. -/
theorem points_synth {u : Arr (Λ n)} {r : ℝ} (hr : 1 ≤ r)
    (hu : Supported (freqBall n r) u) :
    ∃ y ∈ points n r, ∀ x, ‖synth u x‖ ≤ 2 * ‖synth u y‖ := by
  have cont := continuous_synth (summable_of_ne_finset_zero hu)
  obtain ⟨x, hx, h⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : V n) 1).Nonempty from nonempty_Icc.mpr (fun _ => zero_le_one))
    cont.norm.continuousOn
  have peak z : ‖synth u z‖ ≤ ‖synth u x‖ := by
    obtain ⟨k, hk⟩ := exists_grid_Icc 0 z
    rw [zero_add] at hk
    rw [← tper_synth u z k]
    exact h hk
  obtain ⟨y, hy, hxy⟩ := gridPoints_near (gridRate_pos (n := n) hr) hx
  refine ⟨y, hy, fun z => (peak z).trans ?_⟩
  have step : (2*r)^n * n * r * ‖x - y‖ ≤ 1 / 2 := by
    rw [le_div_iff₀ (gridRate_pos hr), gridRate] at hxy
    linarith only [hxy, norm_nonneg (x-y)]
  have e := (synth_lip hu hr peak x y).trans
    (mul_le_mul_of_nonneg_right step (norm_nonneg _))
  linarith only [e, norm_sub_norm_le (synth u x) (synth u y)]

variable {I : Type}

/-- Supported in the frequency ball. -/
def Band (r : ℝ) (u : FSeq n I) : Prop :=
  ∀ p, ‖freq p.1‖ > r → u p = 0

theorem Band.pr {r : ℝ} {u : FSeq n I} (hu : Band r u) (i : I) :
    Supported (freqBall n r) (pr i u) :=
  fun k hk => hu (k, i) (not_le.mp (mt mem_freqBall.mpr hk))

theorem points_vsynth {r : ℝ} {u : FSeq n I} (hr : 1 ≤ r) (hu : Band r u) (i : I) :
    ∃ y ∈ points n r, ∀ x, ‖vsynth u x i‖ ≤ 2 * ‖vsynth u y i‖ :=
  points_synth hr (hu.pr i)

/-! ## Sampling rows -/

open scoped ComplexConjugate

/-- The evaluation functional with all relevant frequencies included.
Applied via `pair`. -/
def row (r : ℝ) (x : V n) (i : I) : FSeq n I :=
  ∑ k ∈ freqBall n r, (conj (osc k x)) • unit (k, i)

theorem row_pair (r : ℝ) (x : V n) (i : I) (u : FSeq n I) :
    pair (row r x i) u = ∑ k ∈ freqBall n r, osc k x * u (k, i) := by
  simp only [row, pair_sum_left, pair_smul_left, pair_unit_left, starRingEnd_self_apply]

theorem Band.read {r : ℝ} {u : FSeq n I} (hu : Band r u) (x : V n) (i : I) :
    vsynth u x i = pair (row r x i) u := by
  rw [vsynth_apply, row_pair]
  exact synth_sum _ (hu.pr i) x

theorem row_band (r : ℝ) (x : V n) (i : I) : Band r (row r x i) := by
  intro p hp
  rw [row, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  have h : p ≠ (k, i) := by
    rintro rfl
    exact hp.not_ge (mem_freqBall.mp hk)
  simp [h]

theorem row_fin (r : ℝ) (x : V n) (i : I) : FinSupp (row r x i) := by
  exact FinSupp.sum fun k _ => ((supported_unit (mem_singleton (k, i))).finSupp
    (finite_singleton _)).smul _

theorem row_at (r : ℝ) (x : V n) (i : I) {k} (hk : k ∈ freqBall n r) :
    row r x i (k, i) = conj (osc k x) := by
  rw [row, Finset.sum_apply, Finset.sum_eq_single_of_mem k hk]
  · simp
  · intro l _ hneq
    have h : (k, i) ≠ (l, i) := fun e => hneq (congrArg Prod.fst e.symm)
    simp [h]

theorem row_norm (r : ℝ) (x : V n) (i : I) :
    wnorm 1 (row r x i) ^ 2 = (freqBall n r).card := by
  have h : pair (row r x i) (row r x i) = ∑ _k ∈ freqBall n r, (1 : ℂ) := by
    rw [row_pair]
    refine Finset.sum_congr rfl fun _ hk => ?_
    rw [row_at _ _ _ hk, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_osc]
    norm_num
  rw [((row_fin ..).fits 1).pair_self, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

theorem row_ball {r : ℝ} (hr : 1 ≤ r) (x : V n) (i : I) :
    Ball 1 (row r x i) ((2*r) ^ (n/2 : ℝ)) := by
  have h : 0 < 2 * r := mul_pos zero_lt_two (zero_lt_one.trans_le hr)
  rw [((row_fin ..).fits 1).ball_iff]
  apply le_of_sq_le_sq _ (Real.rpow_nonneg h.le _)
  rw [row_norm, ← Real.rpow_mul_natCast h.le]
  norm_num
  exact card_freqBall_le' hr

attribute [irreducible] row ticks

variable [Fintype I]

theorem Band.fin {r : ℝ} {u : FSeq n I} (hu : Band r u) : FinSupp u := by
  apply Supported.finSupp _ (Finset.finite_toSet (freqBall n r ×ˢ Finset.univ))
  exact fun p hp => hu p (not_le.mp fun le => hp
    (Finset.mem_product.mpr ⟨mem_freqBall.mpr le, Finset.mem_univ _⟩))

open scoped Classical in
def rows (n : ℕ) (I : Type) [Fintype I] (r : ℝ) : Finset (FSeq n I) :=
  (points n r ×ˢ Finset.univ).image (fun p => row r p.1 p.2)

open scoped Classical in
theorem mem_rows {r : ℝ} {v : FSeq n I} :
    v ∈ rows n I r ↔ ∃ x ∈ points n r, ∃ i, v = row r x i := by
  constructor
  · intro hv
    obtain ⟨⟨x, i⟩, h, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨x, (Finset.mem_product.mp h).1, i, rfl⟩
  · rintro ⟨x, hx, i, rfl⟩
    exact Finset.mem_image.mpr
      ⟨(x, i), Finset.mem_product.mpr ⟨hx, Finset.mem_univ i⟩, rfl⟩

open scoped Classical in
theorem rows_card (n : ℕ) (I : Type) [Fintype I] (r : ℝ) :
    (rows n I r).card ≤ (points n r).card * Fintype.card I :=
  Finset.card_image_le.trans_eq (by rw [Finset.card_product, Finset.card_univ])

theorem rows_fin {r : ℝ} {v : FSeq n I} (hv : v ∈ rows n I r) : FinSupp v := by
  obtain ⟨_, _, _, rfl⟩ := mem_rows.mp hv
  exact row_fin ..

theorem rows_ball {r : ℝ} (hr : 1 ≤ r) {v : FSeq n I} (hv : v ∈ rows n I r) :
    Ball 1 v ((2*r) ^ (n/2 : ℝ)) := by
  obtain ⟨_, _, _, rfl⟩ := mem_rows.mp hv
  exact row_ball hr ..

attribute [irreducible] points rows

/-! ## Application to estimates -/

theorem points_poly [Freq] (n : ℕ) {r : Hy ℝ} (hr : Ev (1 ≤ r)) (h : r ≲[poly] 1) :
    (points n r).card ≲[poly] 1 := by
  have le := hr.mono (points_card n)
  unfold gridRate at le
  have nn : Ev (0 ≤ ((points n r).card : ℝ)) := .of_forall (Nat.cast_nonneg _)
  have pow : poly.PowClosed n := .const n
  refine Budget.Bound.trans (.of_le nn le) (pow ?_)
  exact .add (.add .rfl (.mul_left (.const _)
    (.mul_left (.mul_left (pow (.mul_left (.const _) h)) (.const _)) h))) .rfl

theorem rows_poly [Freq] (n : ℕ) (I : Type) [Fintype I] {r : Hy ℝ}
    (hr : Ev (1 ≤ r)) (h : r ≲[poly] 1) :
    (rows n I r).card ≲[poly] 1 := by
  refine Budget.Bound.trans ?_ ((points_poly n hr h).mul_left (.const (Fintype.card I)))
  exact .of_le (.of_forall (Nat.cast_nonneg _))
    (.of_forall (by intro; rw [← Nat.cast_mul]; exact Nat.cast_le.mpr (rows_card ..)))

variable {b : Budget} {r a : Hy ℝ}

theorem bound_synth (hr : Ev (1 ≤ r)) {u : Hy (Arr (Λ n))}
    (hu : Ev (Supported (freqBall n r) u))
    (h : ∀ x : Hy (V n), Ev (x ∈ points n r) → ‖synth u x‖ ≲[b] a)
    (x : Hy (V n)) : ‖synth u x‖ ≲[b] a := by
  have ex : Ev (∃ y ∈ points n r, ∀ z, ‖synth u z‖ ≤ 2 * ‖synth u y‖) :=
    filter_all _i => points_synth ¡hr ¡hu
  obtain ⟨y, hy⟩ := ev_exists.mp ex
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (hy.mono fun h => h.2 x))
    (.mul_left (.const _) (h y (hy.mono And.left)))

variable {u : Hy (FSeq n I)}

theorem peak (hr : Ev (1 ≤ r)) (hu : Ev (Band r u))
    (h : ∀ x : Hy (V n), Ev (x ∈ points n r) → ∀ i : Hy I, ‖vsynth u x i‖ ≲[b] a) :
    Peak b u a where
  fin := hu.mono Band.fin
  at_x x i := bound_synth hr (hu.mono (Band.pr · i)) (fun y hy => h y hy i) x

theorem peak_rows (hr : Ev (1 ≤ r)) (hu : Ev (Band r u))
    (h : ∀ v : Hy (FSeq n I), Ev (v ∈ rows n I r) → ‖pair v u‖ ≲[b] a) :
    Peak b u a := by
  refine peak hr hu fun x hx i => Budget.Bound.trans (.of_ev_eq ?_)
    (h (row r x i) (hx.mono fun hx => mem_rows.mpr ⟨_, hx, _, rfl⟩))
  exact hu.mono fun hu => congrArg _ (hu.read x i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Stencil
