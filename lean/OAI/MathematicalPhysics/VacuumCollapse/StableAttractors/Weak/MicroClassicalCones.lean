module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Moll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Fiber -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalEstimates -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Classical wavefront sets — local rules

On smooth families there is a useful simplification: to establish
regularity on open cones and neighborhoods it suffices to prove
rapid decrease, locally uniform, without parameter derivatives. The
estimates for derivatives follow by interpolation.

We give the differential and fiber projection rules. And we produce
representatives computing the intrinsic wavefront set on product
neighborhoods: regularization by mollifiers does not introduce new
wavefront.

In `Front.of_...` rules we typically give inclusion: if there is output
wavefront, there must have been input wavefront. Use with either the
representative or weak reading. Proof idiom for showing absence: work
in small common balls, use only zeroth-order bounds, and as needed
upgrade decay estimates using uniform boundedness.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Filter Topology Metric
open scoped Real
open Internal -- internal

-- For uniform signatures (the whole calculus uses the full set of instances).

set_option linter.unusedSectionVars false

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E ι] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
include ι
variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P]
  [Axes P κ] [Fintype κ]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
variable {A : Type} {u v : A → 𝒲 (P × E → V)}
variable {p : P} {x ξ : E}

variable {r : Reading}

/-! ### Locality -/

theorem Front.ne_zero (h : Front r u p x ξ) : ξ ≠ 0 := /-impl-/
  h.1

theorem not_front_near (h : ¬Front r u p x ξ) (hξ : ξ ≠ 0) :
    ∀ᶠ z in 𝓝 (p, x, ξ), ¬Front r u z.1 z.2.1 z.2.2 := /-impl-/ by
  obtain ⟨ε, e, b⟩ := (small_pos.and (rapid_small h hξ)).exists
  filter_upwards [prod_mem_nhds (ball_mem_nhds p e)
    (prod_mem_nhds (ball_mem_nhds x e) (ball_mem_nhds ξ e))] with z hz
  intro g
  refine g.2 ⟨_, ?_, _, ?_, _, ?_, b⟩
  · exact mem_of_superset (isOpen_ball.mem_nhds hz.1) ball_subset_closedBall
  · exact mem_of_superset (isOpen_ball.mem_nhds hz.2.1) ball_subset_closedBall
  · exact mem_of_superset (isOpen_ball.mem_nhds hz.2.2) ball_subset_closedBall

-- begin internal

-- Include all signed k; low frequencies by boundedness.

private theorem signed_rapid {s K : Set P} {D Γ : Set E}
    (h : PWOn u s D) (hs : IsOpen s) (hd : IsOpen D)
    (c : IsCompact K) (d : K ⊆ s) (b : IsCompact Γ)
    (f : RapidZero r u K D Γ) (m : ℕ) {φ} (g : Test D φ) :
    ∃ C, ∀ p ∈ K, ∀ η ∈ Γ, ∀ (k t : ℝ) a n,
      |k| ^ m * ‖response r (fun y => u a (p, y)) n (waveTest φ (k • η) t)‖ ≤ C := by
  obtain ⟨C, e⟩ := f m φ g
  obtain ⟨l, B, _, t⟩ := (plane_poly h hs hd r g
    (I := Mode A Γ {k | |k| ≤ 1}) Mode.a Mode.n Mode.k Mode.t b Mode.mem
    (r := fun _ => 1) (fun _ => le_rfl) Mode.hk).bd c d []
  simp only [one_pow, mul_one] at t
  refine ⟨max B C, fun q hq η hη k s a n => ?_⟩
  rcases le_total |k| 1 with h' | h'
  · exact le_max_of_le_left <| (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (abs_nonneg _) h')).trans (t ⟨η, hη, k, h', s, a, n⟩ q hq)
  · apply le_max_of_le_right
    rcases le_total 0 k with hk | hk
    · rw [abs_of_nonneg hk] at h' ⊢
      exact e q hq η hη k h' s a n
    · rw [abs_of_nonpos hk] at h' ⊢
      have eq : waveTest φ (k • η) s = waveTest φ (-k • η) (-s) := by
        funext y
        simp only [waveTest, Axes.smul_dot, neg_mul, ← neg_add, Real.cos_neg]
      rw [eq]
      exact e q hq η hη _ h' _ a n

private theorem of_scale (hu : PWAt u p x) {a : ℝ} (ha : a ≠ 0)
    (h : Front r u p x (a • ξ)) : Front r u p x ξ := by
  by_contra g
  have ne : ξ ≠ 0 := by rintro rfl; exact h.ne_zero (smul_zero _)
  obtain ⟨ε, he, H, f⟩ := (small_pos.and (hu.small_box.and (rapid_small g ne))).exists
  have cont : Tendsto (fun z => a⁻¹ • z) (𝓝 (a • ξ)) (𝓝 ξ) := by
    simpa only [inv_smul_smul₀ ha] using
      (continuous_const.smul continuous_id').tendsto (a • ξ)
        (f := fun z => a⁻¹ • z)
  refine RapidZero.regular ?_ hu (closedBall_mem_nhds p (half_pos he))
    (ball_mem_nhds x he) (cont (closedBall_mem_nhds ξ he)) h
  intro m φ t
  have d := closedBall_subset_ball (x := p) (half_lt_self he)
  obtain ⟨C, b⟩ := signed_rapid (H.mono ball_subset_closedBall ball_subset_closedBall)
    isOpen_ball isOpen_ball (isCompact_closedBall ..) d (isCompact_closedBall ..)
    (f.zero_order.mono (d.trans ball_subset_closedBall) ball_subset_closedBall (Set.Subset.refl _))
    m t
  refine ⟨C / |a|^m, fun q hq η hη k hk s i n => ?_⟩
  rw [le_div_iff₀' (pow_pos (abs_pos.mpr ha) _), ← mul_assoc, ← mul_pow]
  have b' := b q hq (a⁻¹ • η) hη (k * a) s i n
  rwa [mul_smul, smul_inv_smul₀ ha, abs_mul, abs_of_pos (zero_lt_one.trans_le hk),
    mul_comm k] at b'

-- end internal

/-- Symmetry and conicity. -/
theorem front_smul_iff (hu : PWAt u p x) {a : ℝ} (ha : a ≠ 0) :
    Front r u p x (a • ξ) ↔ Front r u p x ξ := /-impl-/ by
  refine ⟨of_scale hu ha, fun h => of_scale hu (inv_ne_zero ha) ?_⟩
  rwa [inv_smul_smul₀ ha]

/-- Intrinsic wavefront set contained in that of the representatives. -/
theorem Front.rep (h : IPWF u p x ξ) (hu : PWAt u p x) :
    PWF u p x ξ := /-impl-/ by
  by_contra g
  apply by_small h hu
  filter_upwards [hu.small_box, rapid_small g h.ne_zero] with ε H f
  intro m φ t
  obtain ⟨C, b⟩ := f.zero_order m φ t
  refine ⟨C, fun q hq η hη k hk s a n => ?_⟩
  have c := (H.slice a hq).conv (t.wave (k • η) s)
  exact le_of_tendsto' (tendsto_const_nhds.mul c.norm) (b q hq η hη k hk s a)

-- begin internal

private theorem front_response (hu : PWAt u p x) (hv : PWAt v p x)
    (he : ∀ᶠ ε in 𝓝[>] 0, ∀ q ∈ closedBall p ε, ∀ a n φ, Test (closedBall x ε) φ →
      response r (fun y => u a (q, y)) n φ = response r (fun y => v a (q, y)) n φ) :
    Front r u p x ξ ↔ Front r v p x ξ := by
  suffices H : ∀ᶠ ε in 𝓝[>] 0,
      RapidZero r u (closedBall p ε) (closedBall x ε) (closedBall ξ ε) ↔
      RapidZero r v (closedBall p ε) (closedBall x ε) (closedBall ξ ε) by
    constructor <;> intro h <;> by_contra g
    · apply by_small h hu
      filter_upwards [H, rapid_small g h.ne_zero] with _ e b using e.mpr b.zero_order
    · apply by_small h hv
      filter_upwards [H, rapid_small g h.ne_zero] with _ e b using e.mp b.zero_order
  filter_upwards [he] with ε he
  unfold RapidZero
  apply forall_congr'; intro m; apply forall_congr'; intro φ; apply forall_congr'; intro t
  apply exists_congr; intro C; apply forall_congr'; intro q; apply forall_congr'; intro hq
  simp_rw [he q hq _ _ _ (t.wave _ _)]

-- end internal

theorem front_congr (hu : PWAt u p x)
    (he : ∀ᶠ z in 𝓝 (p, x), ∀ (a : A) [Tick], u a z = v a z) :
    Front r u p x ξ ↔ Front r v p x ξ := /-impl-/ by
  apply front_response hu (hu.congr he)
  filter_upwards [small₂ he] with ε e q hq a n φ t
  cases r with
  | rep =>
    let : Tick := ⟨n⟩
    exact probe_congr (fun y hy => e q hq y hy a) t
  | weak => exact pair_congr (fun hy => e q hq _ hy a) t

/-- Intrinsic wavefront set depends only on the family of limiting distributions. -/
theorem PWEq.ipwf (h : PWEq u v p x) :
    IPWF u p x ξ ↔ IPWF v p x ξ := /-impl-/ by
  apply front_response h.left h.right
  filter_upwards [small₂ h.eq_near] with ε e q hq a n φ t
  exact WEqOn.pair_eq (fun y hy => e q hq y hy a) t

/-- Full decay estimates: away from wavefront on a product set, compact in
the parameters and frequencies, excluding frequency zero. -/
theorem rapid_of_not_front {s : Set P} {D Γ : Set E}
    (hu : PWOn u s D) (hs : IsCompact s) (hΓ : IsCompact Γ) (hn : 0 ∉ Γ)
    (h : ∀ q ∈ s, ∀ y ∈ D, ∀ η ∈ Γ, ¬Front r u q y η) :
    Rapid r u s D Γ := /-impl-/ by
  intro w m φ t
  let F (i : {k : ℝ // 1 ≤ k} × ℝ × A × ℕ) (z : P × E) :=
    i.1.val ^ m * ‖response r (cut (u i.2.2.1) w z.1) i.2.2.2
      (waveTest φ (i.1.val • z.2) i.2.1)‖
  suffices ∃ C, ∀ z ∈ s ×ˢ Γ, ∀ i, F i z ≤ C by
    obtain ⟨C, b⟩ := this
    exact ⟨C, fun q hq η hη k hk t a n => b (q, η) ⟨hq, hη⟩ (⟨k, hk⟩, t, a, n)⟩
  refine uniform_compact (hs.prod hΓ) F (fun z hz => ?_)
  have ne : z.2 ≠ 0 := fun e => hn (e ▸ hz.2)
  choose ε pos v using fun x : D =>
    (small_pos.and (rapid_small (h _ hz.1 x x.property _ hz.2) ne)).exists
  obtain ⟨l, ψ, g, eq⟩ := t.partition (U := fun x : D => closedBall x.val (ε x))
    fun x hx => ⟨⟨x, hx⟩, closedBall_mem_nhds _ (pos _)⟩
  choose C b using fun x => v x w m _ ((g x).mono Set.inter_subset_right)
  refine ⟨∑ x ∈ l, C x, ?_⟩
  filter_upwards [(eventually_all_finset l).mpr (fun x _ =>
    prod_mem_nhds (closedBall_mem_nhds z.1 (pos x)) (closedBall_mem_nhds z.2 (pos x)))]
    with z' dz hz'
  rintro ⟨⟨k, hk⟩, t, a, n⟩
  dsimp only [F]
  have tl := ((cut_valid hu a hz'.1 w).response_action r n).toTestLinear
  have ew : waveTest φ (k • z'.2) t = ∑ x ∈ l, waveTest (ψ x) (k • z'.2) t := by
    funext y; simp [waveTest, eq, Finset.sum_mul]
  rw [ew, tl.sum (fun x _ => ((g x).mono Set.inter_subset_left).wave _ _)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (pow_nonneg (zero_le_one.trans hk) _)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun x hx =>
    b x _ (dz x hx).1 _ (dz x hx).2 _ hk t a n)

/-- Zero-order criterion: to exclude wavefront, parameter derivatives aren't needed. -/
theorem not_front_of_rapid (hu : PWAt u p x)
    {s : Set P} {D Γ : Set E}
    (hs : s ∈ 𝓝 p) (hd : D ∈ 𝓝 x) (hΓ : Γ ∈ 𝓝 ξ)
    (h : ∀ (m : ℕ) (φ), Test D φ → ∃ C, ∀ q ∈ s, ∀ η ∈ Γ,
      ∀ k : ℝ, 1 ≤ k → ∀ (t : ℝ) (a : A) (i : ℕ),
        k ^ m * ‖seq (Coeff r (fun y => u a (q, y))
          (waveTest φ (k • η) t)) i‖ ≤ C) :
    ¬Front r u p x ξ := /-impl-/
  RapidZero.regular h hu hs hd hΓ

/-! ### Elementary operations -/

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FDReal W]

-- begin internal

-- To do linear manipulations on responses we can always pass to the limit
-- pairing, reinterpreting the sequence index in case of the representative reading.

private abbrev readTick (r : Reading) (n : ℕ) [t : Tick] : Tick :=
  match r with
  | .rep => ⟨n⟩
  | .weak => t

private theorem respond (r : Reading) (u : 𝒲 (E → V)) (n φ) :
    response r u n φ = pair (fun [Tick] => @u (readTick r n)) φ := by
  cases r with
  | rep => exact (pair_fixed (seq u n) φ).symm
  | weak => rfl

private theorem readValid {u : 𝒲 (E → V)} {D} (h : Valid D u) (r n) :
    Valid D (fun [Tick] => @u (readTick r n)) := by
  cases r with
  | rep => exact valid_fixed (@h.smooth ⟨n⟩)
  | weak => exact h

-- end internal

theorem Front.of_add
    (h : Front r (fun a => u a + v a) p x ξ)
    (hu : PWAt u p x) (hv : PWAt v p x) :
    Front r u p x ξ ∨ Front r v p x ξ := /-impl-/ by
  by_contra! g
  apply by_small h (hu.add hv)
  filter_upwards [hu.small_box, hv.small_box, rapid_small g.1 h.ne_zero, rapid_small g.2 h.ne_zero]
    with ε Hu Hv U T
  intro m φ t
  obtain ⟨C, c⟩ := U.zero_order m φ t
  obtain ⟨B, b⟩ := T.zero_order m φ t
  refine ⟨C+B, fun q hq η hη k hk s a n => ?_⟩
  erw [respond, (readValid (Hu.slice a hq) r n).pair_add
    (readValid (Hv.slice a hq) r n) (t.wave _ _), ← respond r (fun y => u a (q, y)) n,
    ← respond r (fun y => v a (q, y)) n]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg (zero_le_one.trans hk) _)).trans ?_
  rw [mul_add]
  exact add_le_add (c q hq η hη k hk s a n) (b q hq η hη k hk s a n)

theorem Front.of_clm {c : V →L[ℝ] W}
    (h : Front r (fun a => fun z => c (u a z)) p x ξ)
    (hu : PWAt u p x) :
    Front r u p x ξ := /-impl-/ by
  by_contra g
  apply by_small h (hu.clm c)
  filter_upwards [hu.small_box, rapid_small g h.ne_zero] with ε H f
  intro m φ t
  obtain ⟨C, b⟩ := f.zero_order m φ t
  refine ⟨‖c‖ * C, fun q hq η hη k hk s a n => ?_⟩
  rw [respond, (readValid (H.slice a hq) r n).pair_clm c (t.wave _ _),
    ← respond r (fun y => u a (q, y)) n]
  refine (mul_le_mul_of_nonneg_left (c.le_opNorm _) (pow_nonneg (zero_le_one.trans hk) _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (b q hq η hη k hk s a n) (norm_nonneg _)

theorem Front.of_neg
    (h : Front r (fun a => -u a) p x ξ)
    (hu : PWAt u p x) :
    Front r u p x ξ := /-impl-/
  Front.of_clm (c := -ContinuousLinearMap.id ℝ V) h hu

theorem Front.of_sub
    (h : Front r (fun a => u a - v a) p x ξ)
    (hu : PWAt u p x) (hv : PWAt v p x) :
    Front r u p x ξ ∨ Front r v p x ξ := /-impl-/ by
  simp only [sub_eq_add_neg] at h
  exact (Front.of_add h hu hv.neg).imp_right (fun g => Front.of_neg g hv)

-- begin internal

private theorem pd_dot (i : ι) (ξ x : E) : pd i (Axes.dot ξ) x = Axes.coord i ξ := by
  rw [show Axes.dot ξ = ⇑(Axes.dotL E ξ) from (funext (Axes.dotL_apply ξ)).symm,
    pd, ContinuousLinearMap.fderiv, Axes.dotL_apply, Axes.dot_axis]

-- end internal

/-- Locally uniformly smooth representatives have no wavefront. -/
theorem not_front_uniform (hu : PWAt u p x)
    (h : UniformAt (fun i : A × ℕ => seq (u i.1) i.2) (p, x)) :
    ¬Front r u p x ξ := /-impl-/ by
  suffices ¬PWF u p x ξ from by
    cases r
    · exact this
    · exact fun g => this (g.rep hu)
  intro g
  obtain ⟨i, hi⟩ : ∃ i : ι, Axes.coord i ξ ≠ 0 := by
    by_contra! hz
    exact g.ne_zero (Axes.ext (fun i => by rw [hz, map_zero]))
  obtain ⟨U, mU, H⟩ := h
  obtain ⟨ε, e, d, c⟩ := (small_pos.and ((Internal.small_prod mU).and
    (small ((Axes.coord i).continuous.continuousAt.eventually_ne hi)))).exists
  have uu := H.mono ((Set.prod_mono ball_subset_closedBall ball_subset_closedBall).trans d)
  refine RapidZero.regular ?_ hu (closedBall_mem_nhds p (half_pos e))
    (ball_mem_nhds x e) (closedBall_mem_nhds ξ (half_pos e)) g
  intro m φ t
  let f (z : (P × E) × E) := (z.1.1, z.2)
  let ψ (z : (P × E) × E) := Axes.dot z.1.2 z.2
  have un := uu.comp (isOpen_ball.prod isOpen_ball)
    (g := f) (r := (ball p ε ×ˢ ball ξ ε) ×ˢ ball x ε)
    (fun _ _ => (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt)
    (fun _ hz => ⟨hz.1.1, hz.2⟩)
  obtain ⟨C, b⟩ := nonstationary (isOpen_ball.prod isOpen_ball) isOpen_ball
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..))
    (Set.prod_mono (closedBall_subset_ball (half_lt_self e))
      (closedBall_subset_ball (half_lt_self e)))
    (ψ := ψ) (fun _ _ => ((Axes.contDiff_dot _).comp
      (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt)
    i (fun z hz y _ => (pd_dot i z.2 y).trans_ne
      (c (ball_subset_closedBall hz.2)))
    un t.fixed_family m
  refine ⟨C, fun q hq η hη k hk s a n => ?_⟩
  unfold waveTest
  simp only [Axes.smul_dot, mul_comm (φ _)]
  exact b (a, n) (q, η) ⟨hq, hη⟩ k hk s

theorem UniformAt.not_front {f : A → P × E → V} (h : UniformAt f (p, x)) :
    ¬Front r (fun a => f a) p x ξ := /-impl-/ by
  apply not_front_uniform h.pwAt
  obtain ⟨s, m, b⟩ := h
  exact ⟨s, m, b.reindex Prod.fst⟩

theorem Front.of_sum {β : Type*} {F : β → A → 𝒲 (P × E → V)} {t : Finset β}
    (h : Front r (fun a => fun z => ∑ i ∈ t, F i a z) p x ξ)
    (hF : ∀ i ∈ t, PWAt (F i) p x) :
    ∃ i ∈ t, Front r (F i) p x ξ := /-impl-/ by
  by_contra! bad
  let ok (u : A → 𝒲 (P × E → V)) := PWAt u p x ∧ ¬ Front r u p x ξ
  simp only [← Finset.sum_apply] at h
  refine (Finset.sum_induction F ok ?_ ?_ (fun i hi => ⟨hF i hi, bad i hi⟩)).2 h
  · exact fun _ _ a b => ⟨a.1.add b.1, fun g => (g.of_add a.1 b.1).elim a.2 b.2⟩
  · exact ⟨PWAt.zero, UniformAt.not_front ⟨_, univ_mem, uniform_fixed
      (fun _ _ => contDiffAt_const)⟩⟩

theorem Front.scalar (h : Front r u p x ξ) (hu : PWAt u p x) :
    ∃ c : V →L[ℝ] ℝ, Front r (fun a => fun z => c (u a z)) p x ξ := /-impl-/ by
  let b := Module.finBasis ℝ V
  let c i := coeff b i
  let e i : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
  have eq : u = fun a => fun [Tick] z => ∑ i, e i (c i (u a z)) := by
    funext a _ z
    exact (b.sum_repr _).symm
  rw [eq] at h
  obtain ⟨i, -, g⟩ := Front.of_sum h (fun i _ => (hu.clm (c i)).clm (e i))
  exact ⟨c i, Front.of_clm g (hu.clm _)⟩

theorem Front.of_smul {b : P × E → ℝ}
    (h : Front r (fun a => fun z => b z • u a z) p x ξ)
    (hu : PWAt u p x) (hb : ∀ᶠ z in 𝓝 (p, x), CAt ⊤ b z) :
    Front r u p x ξ := /-impl-/ by
  by_contra g
  apply by_small h (hu.smul hb)
  filter_upwards [hu.small_box, rapid_small g h.ne_zero, Internal.small_prod hb] with ε H f c
  change COn ⊤ b (closedBall p ε ×ˢ closedBall x ε) at c
  intro m φ t
  obtain ⟨l, C, -, e⟩ := f.zero_order.quant H (isCompact_closedBall ..) Set.Subset.rfl m
  have w := t.mul_family c
  obtain ⟨B, d⟩ := w.cb_bound (isCompact_closedBall ..) Set.Subset.rfl l
  refine ⟨C * B, fun q hq η hη k hk s a n => ?_⟩
  rw [response_wave_mul r _ (fun y => b (q, y))]
  exact e (w.test hq) (d q hq) q hq η hη k hk s a n

/-- Multiplication by a smooth coefficient (operator-valued). -/
theorem Front.of_op {B : P × E → V →L[ℝ] W}
    (h : Front r (fun a => fun z => B z (u a z)) p x ξ)
    (hu : PWAt u p x) (hB : ∀ᶠ z in 𝓝 (p, x), CAt ⊤ B z) :
    Front r u p x ξ := /-impl-/ by
  let b := Module.finBasis ℝ (V →L[ℝ] W)
  let c i z := coeff b i (B z)
  have eq (z) (v) : B z v = ∑ i, c i z • b i v := by
    conv_lhs => rw [← b.sum_repr (B z), sum_apply]
    rfl
  simp_rw [eq] at h
  have smooth i : ∀ᶠ z in 𝓝 (p, x), CAt ⊤ (c i) z :=
    hB.mono (fun _ d => d.clm _)
  obtain ⟨i, -, g⟩ := Front.of_sum h (fun i _ => (hu.clm (b i)).smul (smooth i))
  exact Front.of_clm (Front.of_smul g (hu.clm _) (smooth i)) hu

theorem Front.of_cuts {w : List κ}
    (h : Front r (fun a => fun z => cut (u a) w z.1 z.2) p x ξ)
    (hu : PWAt u p x) :
    Front r u p x ξ := /-impl-/ by
  by_contra g
  apply by_small h (hu.cuts w)
  filter_upwards [rapid_small g h.ne_zero] with _ f using f w

theorem Front.of_pd_fst {i : κ}
    (h : Front r (fun a => fun z => pd i (fun q => u a (q, z.2)) z.1) p x ξ)
    (hu : PWAt u p x) :
    Front r u p x ξ := /-impl-/
  Front.of_cuts (w := [i]) h hu

-- begin internal

private theorem pd_waveTest {D} {φ} (f : Test D φ) (i : ι) (η : E) (k t : ℝ) :
    pd i (waveTest φ (k • η) t) =
      (k * Axes.coord i η) • waveTest φ (k • η) (t+π/2) + waveTest (pd i φ) (k • η) t := by
  have eq (φ) (t) : waveTest φ (k • η) t = modulate (Axes.dot η) φ k t := by
    funext y; simp [waveTest, modulate, Axes.smul_dot, mul_comm]
  simp_rw [eq]
  funext y
  have g : CAt ⊤ (Axes.dot η) y := ((Axes.contDiff_dot _).comp
    (contDiff_const.prodMk contDiff_id)).contDiffAt
  rw [pd_modulate g f.smooth.contDiffAt, Pi.add_apply, Pi.smul_apply]
  congr 1
  simp only [modulate, pd_dot, smul_eq_mul]
  ring

-- end internal

theorem Front.of_pd_snd {i : ι}
    (h : Front r (fun a => fun z => pd i (fun y => u a (z.1, y)) z.2) p x ξ)
    (hu : PWAt u p x) :
    Front r u p x ξ := /-impl-/ by
  by_contra g
  apply by_small h (hu.pd_snd i)
  filter_upwards [hu.small_box, rapid_small g h.ne_zero] with ε H f
  obtain ⟨B, b⟩ := (isCompact_closedBall ξ ε).exists_bound_of_continuousOn
    (Axes.coord i).continuous.continuousOn
  intro m φ t
  obtain ⟨C, c⟩ := f.zero_order (m+1) φ t
  obtain ⟨D, d⟩ := f.zero_order m _ (t.pd i)
  refine ⟨B * C + D, fun q hq η hη k hk s a n => ?_⟩
  have v := H.slice a hq
  have tl := (v.response_action r n).toTestLinear
  rw [respond, (readValid v r n).pair_pd i (t.wave _ _), norm_neg,
    ← respond r (fun y => u a (q, y)) n, pd_waveTest t,
    tl.add ((t.wave _ _).const_smul _) ((t.pd i).wave _ _), tl.smul (t.wave _ _)]
  have pos := zero_le_one.trans hk
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg pos _)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (d q hq η hη k hk s a n)
  rw [norm_smul, norm_mul, Real.norm_of_nonneg pos, ← mul_assoc, ← mul_assoc,
    ← pow_succ, mul_comm (k ^ _), mul_assoc]
  exact mul_le_mul (b η hη) (c q hq η hη k hk _ a n)
    (mul_nonneg (pow_nonneg pos _) (norm_nonneg _)) ((norm_nonneg _).trans (b η hη))

theorem Front.of_pd {i : κ ⊕ ι}
    (h : Front r (fun a => StableAttractors.pd i (u a)) p x ξ)
    (hu : PWAt u p x) :
    Front r u p x ξ := /-impl-/ by
  rcases i with i | i
  · refine of_pd_fst (i := i) ((front_congr (hu.pd _) ?_).mp h) hu
    exact hu.near.mono fun _ g a _ => pd_inl i ((g.smooth a).diff le_top)
  · refine of_pd_snd (i := i) ((front_congr (hu.pd _) ?_).mp h) hu
    exact hu.near.mono fun _ g a _ => pd_inr i ((g.smooth a).diff le_top)

-- Words may have spatial and parameter derivatives in any order.

theorem Front.of_pds {w : List (κ ⊕ ι)}
    (h : Front r (fun a => StableAttractors.pds w (u a)) p x ξ)
    (hu : PWAt u p x) :
    Front r u p x ξ := /-impl-/ by
  induction w with
  | nil => exact h
  | cons i w ih => exact ih (of_pd (i := i) h (hu.pds w))

theorem Front.of_reindex {B : Type} {g : B → A}
    (h : Front r (fun a => u (g a)) p x ξ)
    (hu : PWAt u p x) :
    Front r u p x ξ := /-impl-/ by
  by_contra n
  apply by_small h (hu.reindex g)
  filter_upwards [rapid_small n h.ne_zero] with _ f m φ t
  obtain ⟨C, c⟩ := f.zero_order m φ t
  exact ⟨C, fun q hq η hη k hk s a => c q hq η hη k hk s (g a)⟩

section
variable {Q τ : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FDReal Q]
  [Axes Q τ] [Fintype τ]

theorem Front.of_reparam {f : Q → P} {q : Q}
    (h : Front r (fun a => fun z => u a (f z.1, z.2)) q x ξ)
    (hu : PWAt u (f q) x) (hf : ∀ᶠ q' in 𝓝 q, CAt ⊤ f q') :
    Front r u (f q) x ξ := /-impl-/ by
  by_contra n
  obtain ⟨ε, e, b⟩ := (small_pos.and (rapid_small n h.ne_zero)).exists
  refine RapidZero.regular ?_ (hu.reparam hf)
    (hf.self_of_nhds.continuousAt (closedBall_mem_nhds _ e))
    (closedBall_mem_nhds x e) (closedBall_mem_nhds ξ e) h
  intro m φ t
  obtain ⟨C, c⟩ := b.zero_order m φ t
  exact ⟨C, fun q hq => c (f q) hq⟩

end

theorem Front.of_slice {a : A}
    (h : Front r (dummy (fun y => u a (p, y))) 0 x ξ) (hu : PWAt u p x) :
    Front r u p x ξ := /-impl-/ by
  refine of_reindex (g := fun _ : Unit => a) ?_ hu
  exact of_reparam (q := (0 : ℝ)) (f := fun _ => p) h (hu.reindex _)
    (Eventually.of_forall (fun _ => contDiffAt_const))

theorem WAt.dummy {u : 𝒲 (E → V)} (h : WAt u x) :
    PWAt (dummy u) 0 x := /-impl-/
  h.pwAt 0

theorem WEq.dummy {u v : 𝒲 (E → V)} (h : WEq u v x) :
    PWEq (dummy u) (dummy v) 0 x := /-impl-/
  ⟨h.left.dummy, h.right.dummy, (continuousAt_snd.tendsto.eventually h.near).mono
    fun _ g _ => g⟩

theorem WEq.iwf {u v : 𝒲 (E → V)} (h : WEq u v x) :
    IWF u x ξ ↔ IWF v x ξ := /-impl-/
  h.dummy.ipwf

section
variable {F j : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FDReal F]
  [Axes F j] [Fintype j]
  [MeasureSpace F] [BorelSpace F] [IsAxesVolume F]
include j

/-- Wavefront after integration in `F` can only come from points in that fiber
with wavefront with zero `F` component. Use near `(p,x)` with support
restricted to a common compactum `S` in `F`. -/
theorem Front.of_integral {S : Set F} {u : A → 𝒲 (P × E × F → V)}
    (h : Front r (fun a => fun z => ∫ y, u a (z.1, z.2, y)) p x ξ)
    (hu : ∀ y ∈ S, PWAt u p (x, y))
    (hc : IsCompact S)
    (hs : ∀ᶠ z in 𝓝 (p, x), ∀ (a : A) [Tick], ∀ y, u a (z.1, z.2, y) ≠ 0 → y ∈ S) :
    ∃ y ∈ S, Front r u p (x, y) (ξ, 0) := /-impl-/ by
  by_contra! g
  let U := {z : (P × E × E) × F | ¬Front r u z.1.1 (z.1.2.1, z.2) (z.1.2.2, 0)}
  have ne : ((ξ, 0) : E × F) ≠ 0 := fun e => h.ne_zero (congrArg Prod.fst e)
  have m : U ∈ 𝓝 (p, x, ξ) ×ˢ 𝓝ˢ S := by
    refine hc.mem_prod_nhdsSet_of_forall (fun y hy => ?_)
    rw [← nhds_prod_eq]
    have c : Continuous (fun z : (P × E × E) × F =>
        (z.1.1, (z.1.2.1, z.2), z.1.2.2, (0 : F))) := by fun_prop
    exact c.continuousAt (not_front_near (g y hy) ne)
  obtain ⟨O, mO, D, mD, e⟩ := mem_prod_iff.mp m
  obtain ⟨ψ, t, one⟩ := exists_test_one hc (subset_interior_iff_mem_nhdsSet.mpr mD)
  apply by_small h (pwAt_integral hu hc hs)
  filter_upwards [small₂ (fiber_near hu hc hs), small₂ hs, small mO,
    small (isOpen_ne.mem_nhds h.ne_zero)] with ε H supp sub ne
  rw [← closedBall_prod_same, ← closedBall_prod_same] at sub
  have hh : PWOn u (closedBall p ε) (closedBall x ε ×ˢ Set.univ) :=
    fun q hq z hz => H q hq z.1 hz.1 z.2
  have rr : Rapid r u (closedBall p ε) (closedBall x ε ×ˢ D)
      (closedBall ξ ε ×ˢ {(0 : F)}) := by
    refine rapid_of_not_front (hh.mono Set.Subset.rfl
      (Set.prod_mono Set.Subset.rfl (Set.subset_univ _))) (isCompact_closedBall ..)
      ((isCompact_closedBall ..).prod isCompact_singleton) (fun hz => ne hz.1 rfl) ?_
    rintro q hq ⟨y, z⟩ ⟨hy, hz⟩ ⟨η, _⟩ ⟨hη, rfl⟩
    exact e (a := ((q, y, η), z)) ⟨sub ⟨hq, hy, hη⟩, hz⟩
  intro m φ f
  obtain ⟨C, b⟩ := rr.zero_order m _ (f.tensor t)
  refine ⟨C, fun q hq η hη k hk s a n => ?_⟩
  rw [respond, (readValid (hh.slice a hq) r n).pair_integral
    (fun y hy _ => @supp q hq y hy a (readTick r n)) (t.mono (Set.subset_univ _))
    (fun y hy => (one y hy).self_of_nhds) (f.wave _ _),
    ← respond r (fun z => u a (q, z)) n]
  have eq : (fun z : E × F => waveTest φ (k • η) s z.1 * ψ z.2) =
      waveTest (fun z => φ z.1 * ψ z.2) (k • (η, 0)) s := by
    funext z
    simp [waveTest, Axes.dot_prod, Axes.zero_dot, mul_right_comm]
  rw [eq]
  exact b q hq (η, 0) ⟨hη, rfl⟩ k hk s a n

end

/-! ### Mollification -/

variable {s : Set P} {D : Set E}

-- begin internal

private theorem rapid_moll {L : A → P → (E → ℝ) → V}
    (h : ParamAction s D L) (hs : IsOpen s) (hd : IsOpen D)
    {K T Γ} (c : IsCompact K) (d : K ⊆ s) (o : IsOpen T) (e : T ⊆ D)
    (b : IsCompact Γ) (ne : 0 ∉ Γ)
    (f : RapidZero .weak (mollFamily D L) K T Γ) :
    RapidZero .rep (mollFamily D L) K T Γ := by
  intro m φ t
  suffices ∃ C, ∀ n, ∀ p ∈ K, ∀ η ∈ Γ, ∀ k : ℝ, 1 ≤ k → ∀ s a,
      k ^ m * ‖probe (seq (moll D (L a p)) n) (waveTest φ (k • η) s)‖ ≤ C by
    obtain ⟨C, g⟩ := this
    exact ⟨C, fun p hp η hη k hk s a n => g n p hp η hη k hk s a⟩
  apply bound_all
  · exact fun _ _ _ l g p hp η hη k hk s a => (g p hp η hη k hk s a).trans l
  · -- Each fixed mollification scale is a uniformly smooth family.
    intro n
    have u p (hp : p ∈ K) y : UniformAt (fun a => seq (mollFamily D L a) n) (p, y) := by
      let : Tick := ⟨n⟩
      exact ⟨_, prod_mem_nhds (hs.mem_nhds (d hp)) univ_mem, h.moll_uniform hs⟩
    obtain ⟨C, g⟩ := rapid_of_not_front (r := .rep)
      (fun p hp y _ => (u p hp y).pwAt) c b ne
      (fun p hp y _ _ _ => (u p hp y).not_front) [] m φ t
    exact ⟨C, fun p hp η hη k hk s a => g p hp η hη k hk s a 0⟩
  -- At sufficiently fine scales mollification amounts to averaging
  -- translates. For those, move the translation into test amplitude
  -- and phase shift; use strict (CBd) uniformity of rapid decrease.
  obtain ⟨R, oR, mR, v⟩ := t.translate_family o
  obtain ⟨U, cU, mU, dU⟩ := exists_compact_subset oR mR
  obtain ⟨S, cS, dS, w⟩ := v.localize
  obtain ⟨l, C, -, g⟩ := f.quant ((h.moll_pwOn hs hd).mono d e) cS dS m
  obtain ⟨B, hb⟩ := w.cb_bound cU dU l
  refine ⟨C * B, ?_⟩
  have t' : Test (tsupport φ) φ := ⟨t.smooth, t.compact, Set.Subset.rfl⟩
  filter_upwards [moll_bound_of_translate V t.compact hd (t.supp.trans e)
    (mem_interior_iff_mem_nhds.mp mU)] with n hn p hp η hη k hk s a
  rw [← le_div_iff₀' (pow_pos (zero_lt_one.trans_le hk) _), ← sub_zero (probe _ _)]
  apply hn (h.action a (d hp)) (t'.wave _ _) 0
  intro z hz
  have eq : (fun y => waveTest φ (k • η) s (y + z)) =
      waveTest (fun y => φ (y + z)) (k • η) (Axes.dot (k • η) z + s) := by
    funext y
    simp [waveTest, Axes.dot_add, add_assoc]
  have j := w.test (dU hz)
  rw [sub_zero, eq, ← h.pair_moll hd a (d hp) ((j.mono (dS.trans e)).wave _ _),
    le_div_iff₀' (pow_pos (zero_lt_one.trans_le hk) _)]
  exact g j (hb z hz) p hp η hη k hk _ a 0

-- end internal

/-- Mollified representatives attain the intrinsic wavefront set. -/
theorem ParamAction.pwf_moll {L : A → P → (E → ℝ) → V}
    (h : ParamAction s D L) (hs : IsOpen s) (hd : IsOpen D)
    (hp : p ∈ s) (hx : x ∈ D) :
    PWF (mollFamily D L) p x ξ ↔ IPWF (mollFamily D L) p x ξ := /-impl-/ by
  have w := h.moll_pwOn hs hd p hp x hx
  refine ⟨fun g => ?_, fun g => g.rep w⟩
  by_contra a
  obtain ⟨ε, pos, f, d, e, n⟩ := (small_pos.and ((rapid_small a g.ne_zero).and
    ((small (hs.mem_nhds hp)).and ((small (hd.mem_nhds hx)).and
      (small (isOpen_ne.mem_nhds g.ne_zero)))))).exists
  refine RapidZero.regular ?_ w (closedBall_mem_nhds p pos)
    (ball_mem_nhds x pos) (closedBall_mem_nhds ξ pos) g
  exact rapid_moll h hs hd (isCompact_closedBall ..) d isOpen_ball
    (ball_subset_closedBall.trans e) (isCompact_closedBall ..) (fun hz => n hz rfl)
    (f.zero_order.mono Set.Subset.rfl ball_subset_closedBall Set.Subset.rfl)

/-- Remollify a given family of representatives to attain its intrinsic wavefront set. -/
theorem PWOn.pwf_renew (h : PWOn u s D) (hs : IsOpen s) (hd : IsOpen D)
    (hp : p ∈ s) (hx : x ∈ D) :
    PWF (renew D u) p x ξ ↔ IPWF u p x ξ := /-impl-/
  ((h.pair_action hs hd).pwf_moll hs hd hp hx).trans (h.renew_eq hs hd hp hx).ipwf

theorem Valid.wf_moll {u : 𝒲 (E → V)} (h : Valid D u) (hd : IsOpen D)
    (hx : x ∈ D) :
    WF (moll D (pair u)) x ξ ↔ IWF u x ξ := /-impl-/ by
  have g : PWOn (dummy u) Set.univ D :=
    fun _ _ _ hy => (show WAt u _ from ⟨_, hd.mem_nhds hy, h⟩).pwAt _
  exact g.pwf_renew isOpen_univ hd (Set.mem_univ 0) hx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
