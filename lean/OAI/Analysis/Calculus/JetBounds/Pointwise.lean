module

public import OAI.Analysis.Calculus.JointSpatial.TimeDependence
public import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.Calculus.JetBounds.Limit

/-!
# Pointwise convergence and jet bounds

For functions with uniform C^{k+1} bounds on an open set, pointwise convergence
implies C^k convergence locally (on a proper domain). We use local interpolation
to transfer the locally uniform Cauchy condition to derivatives.

* `Calculus.JetBounds.JetBoundOn.of_pointwise`
* `Calculus.JetBounds.SpatialContDiffOn.of_pointwise`
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

public section

open Metric Set Filter
open scoped Topology ContDiff

namespace JetBounds

open scoped FastNormed

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {s : Set E} {x : E}
variable {m : ℕ} {σ r A : ℝ}
variable {l : Filter ι} {g : ι → E → F} {f : E → F}

private lemma loc_zero (hr : 0 < r) (hc : Convex ℝ s)
    (hg : ∀ᶠ t in l, JetBoundOn (m + 1) σ r (g t) s A)
    (hlim : ∀ x ∈ s, Tendsto (g · x) l (𝓝 0)) :
    TendstoLocallyUniformlyOn g (fun _ => 0) l s := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have ht : {y | A / r * ‖y - x‖ < ε / 2} ∈ 𝓝 x :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using half_pos hε)
  refine ⟨_, inter_mem_nhdsWithin _ ht, ?_⟩
  filter_upwards [hg, (hlim x hx).norm.eventually
    (gt_mem_nhds (by simpa using half_pos hε : ‖(0 : F)‖ < ε / 2))]
    with t hj hx' y hy
  have hv := hj.norm_sub_le hr (Nat.succ_pos m) hc hy.1 hx
  rw [dist_zero_left, ← sub_add_cancel (g t y) (g t x), ← add_halves ε]
  exact (norm_add_le ..).trans_lt (add_lt_add (hv.trans_lt hy.2) hx')

/-- Continuity form of local jet interpolation. -/
theorem small_jetNorm_of_small (m : ℕ) (σ A : ℝ) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {x : E} {f : E → F}, JetBoundOn (m + 1) σ r f (closedBall x r) A →
      (∀ y ∈ closedBall x r, ‖f y‖ ≤ δ) → JetBoundAt m σ r f x ε := by
  let θ : ℝ := m / (m + 1)
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hθ : θ < 1 := (div_lt_one hm).mpr (lt_add_one _)
  let w (δ : ℝ) := interpCost σ ^ (m + 1) * (δ ^ (1 - θ) * A ^ θ)
  have low := sub_pos.mpr hθ
  have hw : Continuous w := by unfold w; fun_prop (disch := positivity)
  have hw₀ : w 0 < ε := by simpa [w, Real.zero_rpow low.ne'] using hε
  obtain ⟨δ, hδ, hwδ⟩ := (eventually_mem_nhdsWithin.and
    (hw.continuousWithinAt (s := Ioi 0) (gt_mem_nhds hw₀))).exists
  refine ⟨δ, hδ, fun hj hlo => (hj.interp hr hlo ?_ hθ.le ?_).weaken hwδ.le⟩
  · unfold θ; positivity
  · rw [Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hm.ne']

private lemma pointwise_iter_cauchy (hr : 0 < r) (hs : IsCompact s) (hc : Convex ℝ s)
    (hg : ∀ᶠ t in l, JetBoundOn (m + 1) σ r (g t) s A)
    (hlim : ∀ x ∈ s, Tendsto (g · x) l (𝓝 (f x)))
    {v : Set E} (hv : ∀ x ∈ v, closedBall x r ⊆ s) {i : ℕ} (hi : i ≤ m) :
    UniformCauchySeqOn (fun t => iteratedFDeriv ℝ i (g t)) l v := by
  have both := (tendsto_fst.eventually hg).and (tendsto_snd.eventually hg)
  have unif : TendstoUniformlyOn (fun t => g t.1 - g t.2) (fun _ => 0) (l ×ˢ l) s := by
    refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hs).mp
      (loc_zero hr hc (both.mono fun _ h => h.1.sub h.2) fun x hx => ?_)
    rw [← sub_self (f x)]
    exact ((hlim x hx).comp tendsto_fst).sub ((hlim x hx).comp tendsto_snd)
  intro u hu
  obtain ⟨ε, hε, hu⟩ := Metric.uniformity_basis_dist_le.mem_iff.mp hu
  have hw : 0 < jetWeight σ r i := jetWeight_pos hr
  obtain ⟨δ, hδ, small⟩ := small_jetNorm_of_small (E := E) (F := F) m σ (A + A) hr (mul_pos hw hε)
  filter_upwards [both, Metric.tendstoUniformlyOn_iff.mp unif δ hδ] with t h hlo x hx
  have sub := hv x hx
  have hx' := sub (mem_closedBall_self hr.le)
  apply hu
  change dist _ _ ≤ ε
  refine le_of_mul_le_mul_left ((term_le_djet hi).trans ?_) hw
  rw [djet_eq_sub ((h.1.order m.le_succ).smooth hx') ((h.2.order m.le_succ).smooth hx')]
  exact (small ((h.1.sub h.2).subset sub) (fun y hy => by
    simpa only [dist_zero_left, Pi.sub_apply] using (hlo y (sub hy)).le)).le

variable [l.NeBot] [CompleteSpace F] [ProperSpace E]

/-- Limit closure of jets (one derivative lost), for pointwise convergence.
Also returns derivative convergence. -/
theorem limit_jetNorm_of_pointwise (hs : IsOpen s) (hr : 0 < r)
    (hg : ∀ᶠ t in l, JetBoundOn (m + 1) σ r (g t) s A)
    (hlim : ∀ x ∈ s, Tendsto (g · x) l (𝓝 (f x))) :
    JetBoundOn m σ r f s A ∧
      ∀ i ≤ m, TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ i (g t))
        (iteratedFDeriv ℝ i f) l s := by
  let p i x := limUnder l (fun t => iteratedFDeriv ℝ i (g t) x)
  have ht i (hi : i ≤ m) : TendstoLocallyUniformlyOn
      (fun t => iteratedFDeriv ℝ i (g t)) (p i) l s := by
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
    obtain ⟨b, hb, sub⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
    have ha := lt_min (half_pos hb) hr
    have hc : UniformCauchySeqOn (fun t => iteratedFDeriv ℝ i (g t)) l (closedBall x (b / 2)) := by
      refine pointwise_iter_cauchy ha (isCompact_closedBall x b) (convex_closedBall ..)
        (hg.mono fun _ h => (h.subset sub).shrink (min_le_right ..))
        (fun y hy => hlim y (sub hy)) (fun y hy => closedBall_subset_closedBall' ?_) hi
      exact (add_le_add (min_le_left ..) (mem_closedBall.mp hy)).trans_eq (add_halves b)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (half_pos hb)),
      hc.tendstoUniformlyOn_of_tendsto fun _ hy => (hc.cauchy_map hy).le_nhds_lim⟩
  have h₀ x (hx : x ∈ s) : iterBase E F (p 0 x) = f x := by
    have hh := ((iterBase E F).continuous.tendsto _).comp ((ht 0 m.zero_le).tendsto_at hx)
    simp only [Function.comp_def, iterBase_eq] at hh
    exact tendsto_nhds_unique hh (hlim x hx)
  obtain ⟨hd, hp⟩ := of_iter_limit hs p h₀ (hg.mono fun _ h => h.order m.le_succ) ht
  exact ⟨hd, fun i hi => (ht i hi).congr_right (hp i hi).symm⟩

/-- Pointwise closure (one derivative lost). -/
theorem JetBoundOn.of_pointwise (hs : IsOpen s) (hr : 0 < r)
    (hg : ∀ᶠ t in l, JetBoundOn (m + 1) σ r (g t) s A)
    (hlim : ∀ x ∈ s, Tendsto (g · x) l (𝓝 (f x))) :
    JetBoundOn m σ r f s A :=
  (limit_jetNorm_of_pointwise hs hr hg hlim).1

omit [l.NeBot] in
/-- Joint/spatial derivative convergence from pointwise convergence on a neighborhood. -/
theorem iterated_tendsto (hx : s ∈ 𝓝 x) (hr : 0 < r)
    (hg : ∀ᶠ t in l, JetBoundOn (m + 1) σ r (g t) s A)
    (hlim : ∀ z ∈ s, Tendsto (g · z) l (𝓝 (f z)))
    {i : ℕ} (hi : i ≤ m) {y : ι → E} (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun t => iteratedFDeriv ℝ i (g t) (y t)) l (𝓝 (iteratedFDeriv ℝ i f x)) := by
  rcases l.eq_or_neBot with h | h
  · simp [h]
  obtain ⟨u, hus, hu, hx⟩ := _root_.mem_nhds_iff.mp hx
  obtain ⟨hj, hc⟩ := limit_jetNorm_of_pointwise hu hr (hg.mono fun _ h => h.subset hus)
    fun z hz => hlim z (hus hz)
  have h := tendstoLocallyUniformlyOn_iff_filter.mp (hc i hi) x hx
  rw [hu.nhdsWithin_eq hx, tendstoUniformlyOnFilter_iff_tendsto] at h
  exact (((hj.smooth hx).continuousAt_iteratedFDeriv
    (Nat.cast_le.mpr hi)).tendsto.comp hy).congr_uniformity (h.comp (tendsto_id.prodMk hy))

variable {T : Type*} [TopologicalSpace T] {I : Set T} {p : T → E → F}

private theorem cx_of_local (hs : IsOpen s) (hr : 0 < r)
    (hj : ∀ x ∈ s, ∃ u ∈ 𝓝 x, ∃ A, ∀ t ∈ I, JetBoundOn (m + 1) σ r (p t) u A)
    (hc : ∀ x ∈ s, ContinuousOn (p · x) I) :
    SpatialContDiffOn m p (I ×ˢ s) where
  smooth {t x} hx := by
    obtain ⟨_, hu, _, h⟩ := hj x hx.2
    exact ((h t hx.1).order m.le_succ).smooth (mem_of_mem_nhds hu)
  cont i hi := by
    rintro ⟨t, x⟩ hx
    obtain ⟨u, hu, _, h⟩ := hj x hx.2
    have ht : Tendsto Prod.fst (𝓝[I ×ˢ s] (t, x)) (𝓝[I] t) :=
      continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun _ h => h.1
    exact iterated_tendsto (inter_mem hu (hs.mem_nhds hx.2)) hr
      (eventually_mem_nhdsWithin.mono fun q hq => (h _ hq.1).subset inter_subset_left)
      (fun z hz => (hc z hz.2 t hx.1).tendsto.comp ht) (Nat.cast_le.mp hi)
      continuous_snd.continuousWithinAt

/-- With a uniform jet bound and one derivative to spare, continuity in the parameter for
each fixed point suffices. -/
theorem SpatialContDiffOn.of_pointwise (hs : IsOpen s) (hr : 0 < r)
    (hj : ∀ t ∈ I, JetBoundOn (m + 1) σ r (p t) s A)
    (hc : ∀ x ∈ s, ContinuousOn (p · x) I) :
    SpatialContDiffOn m p (I ×ˢ s) :=
  cx_of_local hs hr (fun _ hx => ⟨s, hs.mem_nhds hx, A, hj⟩) hc

theorem CxBOn.of_pointwise {f : T → E → F} (hs : IsOpen s)
    (hj : ∀ ⦃K⦄, K ⊆ s → IsCompact K → ∀ k : ℕ, ∃ A, ∀ t ∈ I, JetBoundOn k 1 1 (f t) K A)
    (hc : ∀ x ∈ s, ContinuousOn (f · x) I) :
    CxBOn f I s := by
  refine ⟨cxOn_infty_iff.mpr fun k => cx_of_local (σ := 1) hs zero_lt_one ?_ hc, hj⟩
  intro x hx
  obtain ⟨b, hb, sub⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  exact ⟨_, closedBall_mem_nhds x hb, hj sub (isCompact_closedBall ..) _⟩

theorem CxROn.of_pointwise {I : Set ℝ} {f : ℝ → E → F} (hs : IsOpen s)
    (hj : ∀ ⦃K⦄, K ⊆ s → IsCompact K → ∀ k : ℕ, ∃ A, ∀ t ∈ I, JetBoundOn k 1 1 (f t) K A)
    (hc : ∀ x ∈ s, ContinuousOnR (f · x) I) :
    CxROn f I s := by
  refine CxBOn.of_pointwise hs ?_ fun x hx => (hc x hx).comp_time
  intro K hsub hk k
  obtain ⟨A, hA⟩ := hj hsub hk k
  exact ⟨A, fun t ht => hA _ ht⟩

end JetBounds

end

end OAI.Analysis.Calculus
