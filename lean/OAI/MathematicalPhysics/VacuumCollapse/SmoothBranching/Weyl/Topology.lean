module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Topology for tape profiles

Tapes in the playback problem use Schwartz space. We exploit two forms of convergence.

* Ordinary Schwartz convergence. For the Baire argument in the fine tuning, we give
  a scoped `PolishSpace` instance. The key here is the Montel property.
* A slightly looser topology (`paper N`), allowing weights only through some order N.
  This is important when approximating profiles of high but finite cancellation
  order by profiles with longitudinal frequencies in a compact band away from zero,
  to actually run the detuned solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl

set_option autoImplicit false
public section
noncomputable section

open Filter Topology SchwartzMap
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {I : Type*} {l : Filter I} {f : I → 𝓢(E, F)} {g : 𝓢(E, F)}
  {N : ℕ}

local notation "sNorm" => SchwartzMap.seminorm ℝ

/-- Convergence tests: all derivative seminorms, but only weights through order `N`. -/
@[expose] def paper (N : ℕ) (g : 𝓢(E, F)) : Filter 𝓢(E, F) :=
  ⨅ k ≤ N, ⨅ n, comap (fun u => sNorm k n (u - g)) (𝓝 0)

instance (N : ℕ) (g : 𝓢(E, F)) : (paper N g).IsCountablyGenerated := by
  unfold paper
  infer_instance

theorem tendsto_paper_iff :
    Tendsto f l (paper N g) ↔
      ∀ k ≤ N, ∀ n, Tendsto (fun i => sNorm k n (f i - g)) l (𝓝 0) := by
  simp only [paper, tendsto_iInf, tendsto_comap_iff]
  rfl

theorem tendsto_schwartz_iff :
    Tendsto f l (𝓝 g) ↔
      ∀ k n, Tendsto (fun i => sNorm k n (f i - g)) l (𝓝 0) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  constructor
  · intro h k n
    exact tendsto_order.2
      ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (apply_nonneg ..), h (k, n)⟩
  · rintro h ⟨k, n⟩ ε hε
    exact (h k n).eventually (gt_mem_nhds hε)

theorem nhds_le_paper (N : ℕ) (g : 𝓢(E, F)) : 𝓝 g ≤ paper N g := by
  rw [← tendsto_id', tendsto_paper_iff]
  exact fun k _ n => tendsto_schwartz_iff.mp tendsto_id k n

instance (N : ℕ) (g : 𝓢(E, F)) : (paper N g).NeBot :=
  Filter.NeBot.mono inferInstance (nhds_le_paper N g)

theorem tendsto_schwartz_iff_paper :
    Tendsto f l (𝓝 g) ↔ ∀ N, Tendsto f l (paper N g) := by
  refine ⟨fun h N => h.mono_right (nhds_le_paper ..), fun h => ?_⟩
  exact tendsto_schwartz_iff.mpr fun k n => tendsto_paper_iff.mp (h k) k le_rfl n

theorem paper_anti (g : 𝓢(E, F)) {m n : ℕ} (h : m ≤ n) : paper n g ≤ paper m g := by
  rw [← tendsto_id', tendsto_paper_iff]
  exact fun k hk => tendsto_paper_iff.mp tendsto_id k (le_trans hk h)

theorem paper_zero_iff :
    Tendsto f l (paper N 0) ↔ ∀ k ≤ N, ∀ n, Tendsto (fun i => sNorm k n (f i)) l (𝓝 0) := by
  simp only [tendsto_paper_iff, sub_zero]

theorem paper_sub_iff :
    Tendsto (fun i => f i - g) l (paper N 0) ↔ Tendsto f l (paper N g) := by
  rw [paper_zero_iff, tendsto_paper_iff]

theorem paper_const (g : 𝓢(E, F)) : Tendsto (fun _ => g) l (paper N g) :=
  tendsto_const_nhds.mono_right (nhds_le_paper ..)

theorem paper_seminorm (h : Tendsto f l (paper N g)) {k} (hk : k ≤ N) (n) :
    Tendsto (fun i => sNorm k n (f i)) l (𝓝 (sNorm k n g)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => by
    rw [Real.dist_eq]; exact abs_sub_map_le_sub ..) (tendsto_paper_iff.mp h k hk n)

theorem paper_add {f₂ : I → 𝓢(E, F)} {g₂}
    (h : Tendsto f l (paper N g)) (h₂ : Tendsto f₂ l (paper N g₂)) :
    Tendsto (fun i => f i + f₂ i) l (paper N (g + g₂)) := by
  refine tendsto_paper_iff.mpr fun k hk n => ?_
  exact squeeze_zero (fun _ => apply_nonneg ..) (fun _ => by
    rw [add_sub_add_comm]; exact map_add_le_add ..)
    (add_zero (0 : ℝ) ▸ (tendsto_paper_iff.mp h k hk n).add (tendsto_paper_iff.mp h₂ k hk n))

theorem paper_smul {r : I → ℝ} {a : ℝ}
    (hr : Tendsto r l (𝓝 a)) (h : Tendsto f l (paper N g)) :
    Tendsto (fun i => r i • f i) l (paper N (a • g)) := by
  rw [← paper_sub_iff]
  have e : (fun i => r i • f i - a • g) = fun i => r i • (f i - g) + (r i - a) • g := by
    funext i; rw [smul_sub, sub_smul, sub_add_sub_cancel]
  rw [e]
  rw [← add_zero (0 : 𝓢(E, F))]
  refine paper_add ?_ ?_
  · apply paper_zero_iff.mpr
    intro k hk n
    simp only [map_smul_eq_mul]
    simpa using hr.norm.mul (tendsto_paper_iff.mp h k hk n)
  · apply paper_zero_iff.mpr
    intro k hk n
    simp only [map_smul_eq_mul]
    simpa using (hr.sub_const a).norm.mul_const (sNorm k n g)

theorem paper_sum {A : Type*} {s : Finset A} (f : A → I → 𝓢(E, F)) (g : A → 𝓢(E, F))
    (h : ∀ a ∈ s, Tendsto (f a) l (paper N (g a))) :
    Tendsto (fun i => ∑ a ∈ s, f a i) l (paper N (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact paper_const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact paper_add (h _ (Finset.mem_insert_self ..)) (ih fun x hx =>
      h _ (Finset.mem_insert_of_mem hx))

theorem paper_eval (h : Tendsto f l (paper N g)) (x : E) :
    Tendsto (fun i => f i x) l (𝓝 (g x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun i => by rw [dist_eq_norm]; exact norm_le_seminorm ℝ (f i - g) _)
    (tendsto_paper_iff.mp h 0 (Nat.zero_le _) 0)

/-- Unweighted seminorms are exactly what one needs up through Ascoli on compacts. -/
private theorem eventually_control
    (h : ∀ n, ∃ C : ℝ, ∀ᶠ i in l, sNorm 0 n (f i) ≤ C) (n : ℕ) (x : E) :
    ∃ B : ℝ, ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ (n + 1) (f z.1) z.2 ∧
      jnorm (n + 1) (f z.1) z.2 ≤ B := by
  choose C hC using h
  have hb : BddAbove (Set.range fun i : Fin (n + 2) => C i) :=
    Set.Finite.bddAbove (Set.finite_range _)
  obtain ⟨B, hB⟩ := hb
  refine ⟨B, ?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_all.mpr (fun i : Fin (n + 2) => hC i))]
    with z hz
  refine ⟨((f z.1).smooth _).contDiffAt, jnorm_le_iff.mpr fun j hj => ?_⟩
  exact (norm_iteratedFDeriv_le_seminorm ℝ ..).trans
    ((hz ⟨j, by omega⟩).trans (hB (Set.mem_range_self (⟨j, by omega⟩ : Fin (n + 2)))))

variable [FiniteDimensional ℝ E]

/-- Local smooth convergence gives convergence in one seminorm, if we control tails
using a bound at one higher weight. -/
theorem tendsto_seminorm_of_local (k n : ℕ)
    (h : ∀ x, TendsCAt n l (fun i => f i) g x)
    (hb : ∃ C : ℝ, ∀ᶠ i in l, sNorm (k + 1) n (f i) ≤ C) :
    Tendsto (fun i => sNorm k n (f i - g)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb
  refine tendsto_order.mpr
    ⟨fun _ h => .of_forall fun _ => h.trans_le (apply_nonneg ..), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨R, hmax⟩ := exists_gt (max 0 ((C + sNorm (k + 1) n g) / δ))
  obtain ⟨hR, hR'⟩ := max_lt_iff.mp hmax
  let K : Set E := Metric.closedBall 0 R
  have hloc := (TendsCOn.tendsto_jnorm_sub
    (fun x (_ : x ∈ K) => h x) (isCompact_closedBall ..) le_rfl).eventually
    (gt_mem_nhds (div_pos hδ (pow_pos hR k)))
  have hb : ∀ᶠ i in l, ∀ x ∈ K, jnorm n ↑(f i - g) x < δ / R ^ k := by
    obtain ⟨A, hA, B, hB, h⟩ := mem_prod_iff.mp hloc
    exact mem_of_superset hA fun i hi x hx => h (a := (i, x)) ⟨hi, subset_of_mem_nhdsSet hB hx⟩
  filter_upwards [hC, hb] with i hi hb
  refine lt_of_le_of_lt (seminorm_le_bound ℝ k n _ hδ.le (fun x => ?_)) hδε
  by_cases hx : ‖x‖ ≤ R
  · have hbx := hb x (mem_closedBall_zero_iff.mpr hx)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx k) (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left (iteratedFDeriv_le_jnorm le_rfl) (pow_nonneg hR.le k)).trans
        (((lt_div_iff₀' (pow_pos hR k)).mp hbx).le))
  · have hx := lt_of_not_ge hx
    apply le_of_mul_le_mul_left _ (hR.trans hx)
    rw [← mul_assoc, ← pow_succ']
    exact (le_seminorm ℝ _ _ _ _).trans ((map_sub_le_add ..).trans
      ((add_le_add_left hi _).trans (((div_lt_iff₀ hδ).mp (hR'.trans hx)).le)))

variable [FiniteDimensional ℝ F]

theorem paper_of_pointwise
    (hl : ∀ x : E, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hb : ∀ k ≤ N + 1, ∀ n, ∃ C : ℝ, ∀ᶠ i in l, sNorm k n (f i) ≤ C) :
    Tendsto f l (paper N g) := by
  rcases l.eq_or_neBot with rfl | hne
  · exact tendsto_bot
  refine tendsto_paper_iff.mpr fun k hk n =>
    tendsto_seminorm_of_local k n (fun x => ?_) (hb (k + 1) (by omega) n)
  obtain ⟨_, h⟩ := eventually_control (hb 0 (Nat.zero_le _)) n x
  exact TendsCAt.ascoli_of_pointwise h (.of_forall hl)

theorem schwartz_of_pointwise
    (hl : ∀ x : E, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hb : ∀ k n, ∃ C : ℝ, ∀ᶠ i in l, sNorm k n (f i) ≤ C) :
    Tendsto f l (𝓝 g) :=
  tendsto_schwartz_iff_paper.mpr fun _ => paper_of_pointwise hl fun k _ => hb k

/-- Montel property of Schwartz space, in a form with eventual bounds. -/
theorem schwartz_ascoli {p : Ultrafilter I}
    (hb : ∀ k n, ∃ C : ℝ, ∀ᶠ i in (p : Filter I), sNorm k n (f i) ≤ C) :
    ∃ g, Tendsto f (p : Filter I) (𝓝 g) := by
  let g (x : E) := limUnder (p : Filter I) (fun i => f i x)
  have h (n : ℕ) (x : E) : TendsCAt n (p : Filter I) (fun i => f i) g x := by
    obtain ⟨_, h⟩ := eventually_control (hb 0) n x
    exact TendsCAt.ascoli h
  have hc : ContDiff ℝ ∞ g := contDiff_infty.mpr fun n =>
    contDiff_iff_contDiffAt.mpr fun x => (h n x).contDiffAt
  refine ⟨⟨g, hc, ?_⟩,
    schwartz_of_pointwise (fun x => (h 0 x).tendsto_apply tendsto_const_nhds) hb⟩
  intro k n
  obtain ⟨C, hC⟩ := hb k n
  refine ⟨C, fun x => ?_⟩
  have hl := ((h n x).tendsto_jet n le_rfl).comp (tendsto_id.prodMk tendsto_const_nhds)
  apply le_of_tendsto (hl.norm.const_mul (‖x‖ ^ k))
  exact hC.mono fun i h => (le_seminorm ℝ k n (f i) x).trans h

open TopologicalSpace

/-- Using evaluations and seminorms to embed Schwartz space as a closed subspace
of a countable product of finite-dimensional spaces. Closedness here uses Ascoli. -/
scoped instance : PolishSpace 𝓢(E, F) := by
  let φ (f : 𝓢(E, F)) := ((fun i => f (denseSeq E i)),
    (fun p : ℕ × ℕ => sNorm p.1 p.2 f))
  have hc : Continuous φ := by
    refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun p =>
      (schwartz_withSeminorms ℝ E F).continuous_seminorm p)
    exact continuous_iff_continuousAt.mpr fun f => paper_eval
      (tendsto_id.mono_right (nhds_le_paper 0 f)) _
  have hi : Function.Injective φ := by
    intro f g e
    apply DFunLike.coe_injective
    exact (denseRange_denseSeq E).equalizer f.continuous g.continuous (congrArg Prod.fst e)
  have hp : IsProperMap φ := by
    refine isProperMap_iff_ultrafilter.mpr ⟨hc, fun p y h => ?_⟩
    have hb (k n : ℕ) : ∃ C, ∀ᶠ f in (p : Filter 𝓢(E, F)), sNorm k n f ≤ C := by
      obtain ⟨C, hC⟩ := exists_gt (y.2 (k, n))
      have h2 := (continuous_snd.tendsto y).comp h
      have h3 := tendsto_pi_nhds.mp h2 (k, n)
      exact ⟨C, h3.eventually (ge_mem_nhds hC)⟩
    obtain ⟨f, hf⟩ := schwartz_ascoli (p := p) (f := id) hb
    exact ⟨f, tendsto_nhds_unique ((hc.tendsto f).comp hf) h, tendsto_id'.mp hf⟩
  have he : IsClosedEmbedding φ := by
    exact IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨hc, hi, hp.isClosedMap⟩
  exact he.polishSpace

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl
