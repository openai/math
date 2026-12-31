module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Halos

Utilities for `Near l x` (membership in all standard sets of a filter). Especially
`Near (𝓝 a) x`, i.e. the hyperpoint x converges to a. Includes convergence of
internal families of functions on halos, compactness, closed/open tests.

Many basic statements mirror `Filter.Tendsto`. They have signatures using `Hy`
with the index instance-implicit, and giving `Near` conclusions. Other operations
on `Near` proofs can simply be done via `.tendsto` and the `Tendsto` API.

All absolute, not level-relative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
public section

namespace Ultra
open Filter Set Topology

variable {α β : Type*} {x y : Hy α} {z : Hy β}

lemma Near.mono {l k : Filter α} (hx : Near l x) (h : l ≤ k) : Near k x :=
  hx.tendsto.mono_right h

lemma Near.congr {l : Filter α} (hx : Near l x) (he : Ev (x = y)) : Near l y :=
  hx.tendsto.congr' he

lemma Near.mem {l : Filter α} (hx : Near l x) {s : Set α} (hs : s ∈ l) : Ev (x ∈ s) :=
  hx.tendsto hs

lemma Near.prod_filter {l : Filter α} {k : Filter β} (hx : Near l x) (hz : Near k z) :
    Near (l ×ˢ k) (x, z) :=
  hx.tendsto.prodMk hz.tendsto

lemma Near.index_pair {l : Filter α} (hx : Near l x) :
    Near (uf ×ˢ l) (inferInstance, x) :=
  tendsto_id.prodMk hx.tendsto

lemma exists_near (l : Filter α) [l.IsCountablyGenerated] [l.NeBot] : ∃ u : Hy α, Near l u := by
  by_contra! h
  have : ∀ᶠ _ in l, False := eventually_iff_near.mpr fun u hu => (h u hu).elim
  exact this.exists.choose_spec

/-- Testing a product filter condition on the halo. -/
lemma eventually_prod_near {l : Filter α} [l.IsCountablyGenerated] (p : Hy (α → Prop)) :
    (∀ᶠ w in uf ×ˢ l, @p w.1 w.2) ↔ ∀ v : Hy α, Near l v → Ev (p v) := by
  constructor
  · exact fun h v hv => hv.index_pair.ev h
  · intro h
    obtain ⟨s, hs, hu⟩ := exists_set_of_near p h
    filter_upwards [tendsto_fst.eventually hu, tendsto_snd.eventually (eventually_mem_set.mpr hs)]
      with _ h₁ h₂ using h₁ _ h₂

/-- Testing convergence on the halo. -/
lemma tendsto_prod_near {l : Filter α} [l.IsCountablyGenerated] (f : Hy (α → β))
    (k : Filter β) :
    Tendsto (fun w => @f w.1 w.2) (uf ×ˢ l) k ↔ ∀ v : Hy α, Near l v → Near k (f v) := by
  constructor
  · exact fun h v hv => hv.index_pair.map h
  · intro h
    refine tendsto_iff_forall_eventually_mem.mpr fun s hs => ?_
    exact (eventually_prod_near (fun a => f a ∈ s)).mpr (fun v hv => (h v hv).mem hs)

section Topology

variable [TopologicalSpace α] [TopologicalSpace β] {a b : α} {c : β}

lemma Near.const (d : α) : Near (𝓝 d) d := tendsto_const_nhds

lemma Near.prodMk (hx : Near (𝓝 a) x) (hz : Near (𝓝 c) z) :
    Near (𝓝 (a, c)) (x, z) :=
  hx.tendsto.prodMk_nhds hz.tendsto

protected lemma Near.fst {u : Hy (α × β)} {d : α × β} (h : Near (𝓝 d) u) :
    Near (𝓝 d.1) u.1 := h.tendsto.fst_nhds

protected lemma Near.snd {u : Hy (α × β)} {d : α × β} (h : Near (𝓝 d) u) :
    Near (𝓝 d.2) u.2 := h.tendsto.snd_nhds

lemma Near.map_nhds (hx : Near (𝓝 a) x) {f : α → β} (hc : ContinuousAt f a) :
    Near (𝓝 (f a)) (f x) :=
  hx.map hc.tendsto

lemma Near.within (hx : Near (𝓝 a) x) {s : Set α} (hs : Ev (x ∈ s)) :
    Near (𝓝[s] a) x :=
  tendsto_nhdsWithin_iff.mpr ⟨hx.tendsto, hs⟩

lemma Near.of_within {s : Set α} (hx : Near (𝓝[s] a) x) : Near (𝓝 a) x :=
  hx.mono nhdsWithin_le_nhds

lemma Near.mem_of_within {s : Set α} (hx : Near (𝓝[s] a) x) : Ev (x ∈ s) :=
  hx.mem self_mem_nhdsWithin

lemma Near.unique [T2Space α] (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) x) : a = b :=
  tendsto_nhds_unique hx.tendsto hy.tendsto

lemma Near.eq_of_eq [T2Space α] (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) (hxy : Ev (x = y)) :
    a = b :=
  (hx.congr hxy).unique hy

lemma Near.eq_of_const [T2Space α] (hx : Near (𝓝 a) x) (hc : Ev (x = b)) : a = b :=
  hx.eq_of_eq (.const b) hc

lemma Near.ev_ne [T2Space α] (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) (h : a ≠ b) :
    Ev (x ≠ y) :=
  ev_not.mpr fun he => h (hx.eq_of_eq hy he)

protected lemma Near.open {s : Set α} (hx : Near (𝓝 a) x) (hs : IsOpen s) (ha : a ∈ s) :
    Ev (x ∈ s) :=
  hx.mem (hs.mem_nhds ha)

protected lemma Near.closed {s : Set α} (hx : Near (𝓝 a) x) (hs : IsClosed s) (h : Ev (x ∈ s)) :
    a ∈ s :=
  hs.mem_of_tendsto hx.tendsto h

lemma Near.le [Preorder α] [OrderClosedTopology α]
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) (h : Ev (x ≤ y)) : a ≤ b :=
  le_of_tendsto_of_tendsto hx.tendsto hy.tendsto h

lemma Near.ev_lt [LinearOrder α] [OrderClosedTopology α]
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) (h : a < b) : Ev (x < y) :=
  hx.tendsto.eventually_lt hy.tendsto h

lemma Near.ev_pos [LinearOrder α] [OrderClosedTopology α] [Zero α]
    (hx : Near (𝓝 a) x) (ha : 0 < a) : Ev (0 < x) :=
  (Near.const 0).ev_lt hx ha

/-- Taking the standard part using compactness. -/
lemma Extensions.IsCompact.exists_near {s : Set α} (hs : IsCompact s) (hx : Ev (x ∈ s)) :
    ∃ a ∈ s, Near (𝓝 a) x :=
  hs.ultrafilter_le_nhds' (ultra.map @x) hx

open Ultra.Extensions

lemma exists_near_of_compactSpace [CompactSpace α] (x : Hy α) : ∃ d, Near (𝓝 d) x :=
  (isCompact_univ.exists_near (x := x) (.of_forall (mem_univ _))).imp fun _ h => h.2

end Topology

section Pi

variable {I : Type*} {A : I → Type*} [∀ i, TopologicalSpace (A i)] {a : ∀ i, A i}
  {u : Hy (∀ i, A i)}

lemma near_pi : Near (𝓝 a) u ↔ ∀ i, Near (𝓝 (a i)) (u i) :=
  tendsto_pi_nhds

protected lemma Near.apply (h : Near (𝓝 a) u) (i : I) : Near (𝓝 (a i)) (u i) :=
  near_pi.mp h i

end Pi

section Algebra

variable [TopologicalSpace α] {a b : α}

protected lemma Near.add [Add α] [ContinuousAdd α]
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) :
    Near (𝓝 (a + b)) (x + y) :=
  hx.tendsto.add hy.tendsto

protected lemma Near.sub [Sub α] [ContinuousSub α]
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) :
    Near (𝓝 (a - b)) (x - y) :=
  hx.tendsto.sub hy.tendsto

protected lemma Near.mul [Mul α] [ContinuousMul α]
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) :
    Near (𝓝 (a * b)) (x * y) :=
  hx.tendsto.mul hy.tendsto

protected lemma Near.div [GroupWithZero α] [ContinuousMul α] [ContinuousInv₀ α]
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) (hb : b ≠ 0) :
    Near (𝓝 (a / b)) (x / y) :=
  hx.tendsto.div hy.tendsto hb

protected lemma Near.max [LinearOrder α] [OrderClosedTopology α]
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) :
    Near (𝓝 (max a b)) (max x y) :=
  hx.tendsto.max hy.tendsto

protected lemma Near.min [LinearOrder α] [OrderClosedTopology α]
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) :
    Near (𝓝 (min a b)) (min x y) :=
  hx.tendsto.min hy.tendsto

protected lemma Near.smul [TopologicalSpace β] [SMul α β] [ContinuousSMul α β] {c : β}
    (hx : Near (𝓝 a) x) (hz : Near (𝓝 c) z) :
    Near (𝓝 (a • c)) (x • z) :=
  hx.tendsto.smul hz.tendsto

protected lemma Near.neg [Neg α] [ContinuousNeg α] (hx : Near (𝓝 a) x) :
    Near (𝓝 (-a)) (-x) :=
  hx.tendsto.neg

protected lemma Near.inv [GroupWithZero α] [ContinuousInv₀ α] (hx : Near (𝓝 a) x) (ha : a ≠ 0) :
    Near (𝓝 a⁻¹) x⁻¹ :=
  hx.tendsto.inv₀ ha

protected lemma Near.pow [Monoid α] [ContinuousMul α] (hx : Near (𝓝 a) x) (n : ℕ) :
    Near (𝓝 (a ^ n)) (x ^ n) :=
  hx.tendsto.pow n

end Algebra

section Metric
open Ultra.Extensions

protected lemma Near.dist [PseudoMetricSpace α] {a b : α} (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) :
    Near (𝓝 (dist a b)) (dist x y) :=
  hx.tendsto.dist hy.tendsto

lemma Near.trans_dist [PseudoMetricSpace α] {a : α} (hx : Near (𝓝 a) x)
    (h : Near (𝓝 (0 : ℝ)) (Dist.dist x y)) : Near (𝓝 a) y :=
  hx.tendsto.congr_dist h.tendsto

protected lemma Near.norm [SeminormedAddCommGroup α] {a : α} (hx : Near (𝓝 a) x) :
    Near (𝓝 ‖a‖) ‖x‖ :=
  hx.tendsto.norm

lemma exists_near_of_norm_le [SeminormedAddCommGroup α] [ProperSpace α] {C : ℝ}
    (h : Ev (‖x‖ ≤ C)) :
    ∃ d, Near (𝓝 d) x := by
  have : Ev (x ∈ Metric.closedBall 0 C) := h.mono fun hx => by simpa using hx
  exact ((isCompact_closedBall (0 : α) C).exists_near this).imp fun _ h => h.2

lemma Near.bounded [SeminormedAddCommGroup α] {a : α} (hx : Near (𝓝 a) x) :
    ∃ C : ℝ, 0 < C ∧ Ev (‖x‖ < C) :=
  ⟨_, add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one,
    hx.norm.ev_lt (.const _) (lt_add_one _)⟩

lemma Near.clm_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup α] [NormedSpace 𝕜 α]
    [NormedAddCommGroup β] [NormedSpace 𝕜 β]
    {f : Hy (α →L[𝕜] β)} {g : α →L[𝕜] β} {a : α}
    (hf : Near (𝓝 g) f) (hx : Near (𝓝 a) x) :
    Near (𝓝 (g a)) (f x) :=
  (hf.prodMk hx).map_nhds (f := fun z => z.1 z.2) (by fun_prop)

end Metric

section Calculus

open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (E → F)} {g : E → F}
  {n : ℕ∞ω} {a : E} {u : Hy E}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.near (h : TendsCAt n uf @f g a)
    (hu : Near (𝓝 a) u) :
    Near (𝓝 (g a)) (f u) :=
  h.tendsto_apply hu.tendsto

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.near_jet (h : TendsCAt n uf @f g a)
    (hu : Near (𝓝 a) u) {k : ℕ} (hle : k ≤ n) :
    Near (𝓝 (iteratedFDeriv ℝ k g a)) (iteratedFDeriv ℝ k f u) :=
  hu.index_pair.map (h.tendsto_jet k hle)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.ev_contDiffAt (h : TendsCAt n uf @f g a)
    (hu : Near (𝓝 a) u) (hfin : n ≠ ∞) :
    Ev (ContDiffAt ℝ n f u) :=
  hu.index_pair.ev (h.eventually_contDiffAt le_rfl hfin)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.of_near_jet
    (hg : ContDiffAt ℝ n g a) (h : ∀ v : Hy E, Near (𝓝 a) v →
      Ev (ContDiffAt ℝ n f v) ∧ ∀ k : ℕ, k ≤ n →
        Near (𝓝 (iteratedFDeriv ℝ k g a)) (iteratedFDeriv ℝ k f v)) :
    TendsCAt n uf @f g a where
  contDiffAt := hg
  eventually_contDiffAt hk _ :=
    (eventually_prod_near (fun v => ContDiffAt ℝ _ f v)).mpr (fun v hv =>
      (h v hv).1.mono fun hcd => hcd.of_le hk)
  tendsto_jet k hk :=
    (tendsto_prod_near (fun v => iteratedFDeriv ℝ k f v) _).mpr (fun v hv => (h v hv).2 k hk)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.of_near
    {l : Filter α} [l.IsCountablyGenerated] {fs : α → E → F}
    (hg : ContDiffAt ℝ n g a)
    (h : ∀ v : Hy α, Near l v → TendsCAt n uf (fun _ => fs v) g a) :
    TendsCAt n l fs g a where
  contDiffAt := hg
  eventually_contDiffAt hk hfin := by
    refine eventually_iff_near.mpr (fun z hz => ?_)
    have := h z.1 hz.tendsto.fst
    exact (this.of_le hk).ev_contDiffAt hz.tendsto.snd hfin
  tendsto_jet k hk := by
    refine tendsto_iff_near.mpr (fun z hz => ?_)
    have := h z.1 hz.tendsto.fst
    exact this.near_jet hz.tendsto.snd hk

end Calculus
end Ultra

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
