module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisDeep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlow
import Mathlib.Tactic.FieldSimp

/-!
# Diagonal schedules

For the null graph construction at Ai2.2. As we go deeper (along `deep`),
we'll use thinner height scales, but can choose the pace as slow as needed
to absorb any countable set of errors tending to zero. We organize this
choice by means of a filter `Pace.sluggish`. For instance `Pace.accelC`
lets us magnify a Cᵏ error by a negative power of the height scale and
still have the error go to zero in Cᵏ, if the pace is slow enough.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

/-- To advance from stage `m`, wait at least until depth `delay m`. -/
structure Pace where
  delay : ℕ → ℕ

namespace Pace
open Extensions

instance : Nonempty Pace := ⟨⟨id⟩⟩

instance : Preorder Pace where
  le p q := ∀ᶠ m in atTop, p.delay m ≤ q.delay m
  le_refl _ := Eventually.of_forall fun _ => le_rfl
  le_trans _ _ _ h g := (h.and g).mono fun _ a => a.1.trans a.2

/-- The "sufficiently sluggish" filter. -/
abbrev sluggish : Filter Pace := atTop

instance : IsDirectedOrder Pace :=
  ⟨fun p q =>
    ⟨⟨fun m => max (p.delay m) (q.delay m)⟩,
      Eventually.of_forall fun _ => le_max_left ..,
      Eventually.of_forall fun _ => le_max_right ..⟩⟩

private lemma exists_upper (f : ℕ → Pace) : ∃ p, ∀ n, f n ≤ p := by
  refine ⟨⟨fun m => (Finset.range m).sup fun k => (f k).delay m⟩, fun n => ?_⟩
  exact (eventually_gt_atTop n).mono fun m hm =>
    Finset.le_sup (f := fun k => (f k).delay m) (Finset.mem_range.mpr hm)

instance : CountableInterFilter (atTop : Filter Pace) where
  countable_sInter_mem s hs h := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨f, rfl⟩ := hs.exists_eq_range hne
    choose p hp using fun n => eventually_atTop.mp (h (f n) ⟨n, rfl⟩)
    obtain ⟨q, hq⟩ := exists_upper p
    rw [sInter_range]
    exact eventually_atTop.mpr ⟨q, fun _ hg => mem_iInter.mpr fun n =>
      hp n _ ((hq n).trans hg)⟩

/-! ## Diagonalization -/

/-- Depth as in `deep_eq`. -/
def depth (i : ℕ × ℤ) : ℕ :=
  max i.1 (-i.2).toNat

lemma tendsto_depth : Tendsto depth deep atTop := by
  rw [deep_eq]
  exact tendsto_comap

variable (p : Pace)

/-- Stage reached by depth `r`. -/
def N : ℕ → ℕ
  | 0 => 0
  | r + 1 => if p.delay (N r) ≤ r then N r + 1 else N r

lemma monotone_N : Monotone p.N := monotone_nat_of_le_succ fun r => by
  rw [N]
  split <;> omega

lemma N_add_le (r k : ℕ) : p.N (r + k) ≤ p.N r + k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, N]
    split <;> omega

lemma N_le (r : ℕ) : p.N r ≤ r := by
  simpa [N] using p.N_add_le 0 r

lemma tendsto_N : Tendsto p.N atTop atTop := by
  refine p.monotone_N.tendsto_atTop_atTop ?_
  intro m
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih
    let t := max r (p.delay m)
    have ht : m ≤ p.N t := hr.trans (p.monotone_N (le_max_left ..))
    rcases ht.lt_or_eq with h | h
    · exact ⟨t, h⟩
    · refine ⟨t + 1, ?_⟩
      rw [N, ← h, ite_eq_left (le_max_right ..)]

private lemma delay_le {r m : ℕ} (h : m < p.N r) : p.delay m ≤ r := by
  induction r <;> simp only [N] at h
  · omega
  · rename_i r ih
    by_cases e : m = p.N r
    · subst m; split at h <;> omega
    · split at h <;> omega

/-- Diagonalization: pace slow enough so the first `N` tests are already passed. -/
lemma diagonal {P : ℕ → ℕ × ℤ → Prop} (h : ∀ m, ∀ᶠ i in deep, P m i) :
    ∀ᶠ p in sluggish, ∀ᶠ i in deep, ∀ m ≤ p.N (depth i), P m i := by
  have hm (m : ℕ) : ∀ᶠ r in atTop, ∀ i, depth i = r → ∀ n ≤ m + 1, P n i :=
    eventually_comap.mp <|
      (eventually_all_finite (finite_le_nat (m + 1))).mpr (fun n _ => deep_eq ▸ h n)
  choose r hr using fun m => eventually_atTop.mp (hm m)
  refine (eventually_ge_atTop (Pace.mk r)).mono fun p hp => ?_
  obtain ⟨m, hm'⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop, r n ≤ p.delay n from hp)
  filter_upwards [(p.tendsto_N.comp tendsto_depth).eventually (eventually_gt_atTop m)]
    with i hi
  change m < p.N (depth i) at hi
  let k := p.N (depth i) - 1
  have hk : k + 1 = p.N (depth i) := by unfold k; omega
  rw [← hk]
  exact hr k _ ((hm' k (by omega)).trans (p.delay_le (by omega))) i rfl

/-! ## Height scale -/

def step (n : ℕ) : ℝ := (√((n : ℝ) + 1))⁻¹

lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

lemma step_le (n : ℕ) : step n ≤ 1 :=
  inv_le_one_of_one_le₀ <| Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))

lemma tendsto_step : Tendsto step atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).inv_tendsto_atTop

/-- Height scale at each seam. -/
def d (i : ℕ × ℤ) : ℝ :=
  step (p.N (depth i))

lemma d_pos (i : ℕ × ℤ) : 0 < p.d i := step_pos _

lemma d_le (i : ℕ × ℤ) : p.d i ≤ 1 := step_le _

lemma tendsto_d : Tendsto p.d deep (𝓝 0) :=
  tendsto_step.comp (p.tendsto_N.comp tendsto_depth)

lemma slow_depth (i : ℕ) :
    Slow atBot (fun k : ℤ => -(k : ℝ)) (fun k => (depth (i, k) : ℝ)) := by
  refine slow_time.congr ?_
  filter_upwards [eventually_le_atBot (-(i : ℤ))] with k hk
  norm_cast
  unfold depth; dsimp; omega

lemma slow_inv (i : ℕ) :
    Slow atBot (fun k : ℤ => -(k : ℝ)) (fun k => (p.d (i, k))⁻¹) := by
  refine ((slow_depth i).add (slow_const 1)).of_le_real (Eventually.of_forall fun k => ?_)
  rw [d, step, inv_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by positivity)]
  exact (add_le_add_left (Nat.cast_le.mpr (p.N_le _)) _).trans
    (le_self_pow₀ (by simp) (by decide))

private lemma step_change_aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    |(x⁻¹ ^ 2)⁻¹ * (y⁻¹ - x⁻¹)| ≤ |x ^ 2 - y ^ 2| * y⁻¹ := by
  have : (x⁻¹ ^ 2)⁻¹ * (y⁻¹ - x⁻¹) = x * (x - y) * y⁻¹ := by field_simp
  rw [this, sq_sub_sq, abs_mul, abs_of_pos (inv_pos.mpr hy), abs_mul, abs_mul,
    abs_of_pos hx, abs_of_pos (add_pos hx hy)]
  gcongr
  exact le_add_of_nonneg_right hy.le

private lemma step_change {m n k : ℕ} (h : m ≤ n + k) (g : n ≤ m + k) :
    |(step m ^ 2)⁻¹ * (step n - step m)| ≤ k * step n := by
  refine (step_change_aux _ _ (by positivity) (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (step_pos _).le
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), add_sub_add_right_eq_sub,
    abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact_mod_cast And.intro h g

def offset (k : ℤ) (i : ℕ × ℤ) : ℕ × ℤ :=
  (i.1, i.2 + k)

lemma tendsto_offset (k : ℤ) : Tendsto (offset k) deep deep :=
  (tendsto_atBot_add_const_right _ k tendsto_id).deeper

/-- Changing the seam by a fixed offset does not affect the second order expansion. -/
lemma tendsto_d_change (k : ℤ) :
    Tendsto (fun i => (p.d i ^ 2)⁻¹ * (p.d (offset k i) - p.d i)) deep (𝓝 0) := by
  have h := (p.tendsto_d.comp (tendsto_offset k)).const_mul (k.natAbs : ℝ)
  rw [mul_zero] at h
  refine squeeze_zero_norm' (Eventually.of_forall fun i => ?_) h
  rw [Real.norm_eq_abs]
  apply step_change
  · refine (p.monotone_N ?_).trans (p.N_add_le ..)
    unfold depth offset; dsimp; omega
  · refine (p.monotone_N ?_).trans (p.N_add_le ..)
    unfold depth offset; dsimp; omega

/-! ## Compact-open diagonalization -/

lemma diagonal_single {P : ℕ → ℕ × ℤ → Prop} (h : ∀ m, ∀ᶠ i in deep, P m i) :
    ∀ᶠ p in sluggish, ∀ᶠ i in deep, P (p.N (depth i)) i :=
  (diagonal h).mono fun _ hp => hp.mono fun _ hi => hi _ le_rfl

private lemma diagonal_uniform
    {X Y : Type*} [PseudoMetricSpace Y]
    {s : Set X} {f : ℕ → ℕ × ℤ → X → Y} {g : X → Y}
    (h : ∀ m, TendstoUniformlyOn (f m) g deep s) :
    ∀ᶠ p in sluggish, TendstoUniformlyOn (fun i => f (p.N (depth i)) i) g deep s := by
  have H : ∀ᶠ p in sluggish, ∀ ε : ℚ, 0 < ε → ∀ᶠ i in deep, ∀ x ∈ s,
      dist (g x) (f (p.N (depth i)) i x) < ε := by
    simp only [eventually_countable_forall]
    intro ε hε
    exact diagonal_single (fun m =>
      Metric.tendstoUniformlyOn_iff.mp (h m) ε (by exact_mod_cast hε))
  refine H.mono fun p hp => Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨q, hq, hqe⟩ := exists_pos_rat_lt hε
  exact (hp q hq).mono fun _ hi x hx => (hi x hx).trans hqe

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {s : Set X} {n : ℕ∞ω}

private lemma diagonal_compact
    {f : ℕ → ℕ × ℤ → X → Y} {g : X → Y}
    (hs : IsCompact s) (h : ∀ m, TendsCOn n deep (f m) g s) :
    ∀ᶠ p in sluggish, TendsCOn n deep (fun i => f (p.N (depth i)) i) g (interior s) := by
  have hd : ∀ᶠ p in sluggish, ∀ k ≤ n, k ≠ ∞ → ∀ᶠ i in deep,
      ContDiffOn ℝ k (f (p.N (depth i)) i) s := by
    simp only [eventually_countable_forall]
    intro k hk hfin
    exact diagonal_single fun m => (h m).eventually_contDiffOn hs hk hfin
  have hu : ∀ᶠ p in sluggish, ∀ k : ℕ, k ≤ n →
      TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (f (p.N (depth i)) i))
        (iteratedFDeriv ℝ k g) deep s := by
    simp only [eventually_countable_forall]
    intro k hk
    exact diagonal_uniform fun m => (h m).tendstoUniformlyOn_jet hs hk
  exact (hd.and hu).mono fun _ hp x hx => .of_uniform (mem_interior_iff_mem_nhds.mp hx)
    (h 0 x (interior_subset hx)).contDiffAt hp.1 hp.2

variable [ProperSpace X]

/-- Compact-open version of `diagonal_single`. -/
lemma diagonalC
    {f : ℕ → ℕ × ℤ → X → Y} {g : X → Y}
    (hs : IsOpen s) (h : ∀ m, TendsCOn n deep (f m) g s) :
    ∀ᶠ p in sluggish, TendsCOn n deep (fun i => f (p.N (depth i)) i) g s := by
  choose K hc hx hK using fun (x : X) (hx : x ∈ s) =>
    exists_compact_between isCompact_singleton hs (singleton_subset_iff.mpr hx)
  obtain ⟨t, ht, cov⟩ :=
    (HereditarilyLindelofSpace.isLindelof s).elim_nhds_subcover'
      (fun x e => interior (K x e)) (fun x e => isOpen_interior.mem_nhds (hx x e rfl))
  have hall : ∀ᶠ p in sluggish, ∀ x ∈ t,
      TendsCOn n deep (fun i => f (p.N (depth i)) i) g (interior (K x x.2)) :=
    (eventually_countable_ball ht).mpr fun x _ =>
      diagonal_compact (hc x x.2) (fun m => (h m).mono (hK x x.2))
  refine hall.mono fun p hp y hy => ?_
  obtain ⟨x, hxt, hy⟩ := mem_iUnion₂.mp (cov hy)
  exact hp x hxt y hy

/-- Magnify a Cᵏ error by any fixed negative power of the height scale. -/
lemma accelC
    {f : ℕ × ℤ → X → Y}
    (hs : IsOpen s) (h : TendsCOn n deep f (fun _ => 0) s) (k : ℕ) :
    ∀ᶠ p in sluggish, TendsCOn n deep
      (fun i x => (p.d i ^ k)⁻¹ • f i x) (fun _ => 0) s := by
  refine diagonalC (f := fun m i x => (step m ^ k)⁻¹ • f i x) hs (fun m x hx => ?_)
  let L := (step m ^ k)⁻¹ • ContinuousLinearMap.id ℝ Y
  change TendsCAt n deep (fun i y => L (f i y)) _ _
  simpa only [map_zero] using
    (h x hx).andThen L.contDiff.contDiffAt.tendsCAt

end Pace

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
