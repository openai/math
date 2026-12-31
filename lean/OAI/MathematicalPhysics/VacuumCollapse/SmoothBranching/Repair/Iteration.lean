module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Seam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.BarrierAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# The inverse repair iteration

Here is the passage to the infinite past, Al2.3. The mechanism is the same: evolve
on slabs (BlockAPI), reset at the seams to restore a margin (ResetAPI), retaining data
through a possibly much smaller margin so adjacent spacetime germs can be matched.
Take a limit from finite pasts.

The bookkeeping here only aims to guarantee **positive** widths, not their rate.
We can choose the widths successively towards the past:

* To reach a given tolerance ε relative to the auxiliary data at the **end** of slab n,
  we will require a tolerance δ for its starting data (after resetting).
* To achieve the δ tolerance and restore a width d (to be chosen), we require a tolerance η
  for data coming in (at this same time, before resetting). Namely, we can reset through
  a sufficiently small d for the given tolerance, then choose the requirement η accordingly.
* This specifies what tolerance we need at the end of slab n+1. And after repeating
  there, we know a positive width to which this next slab can evolve valid data.
  Where they meet we can therefore demand matching through a positive width.
* Thus there is a fixed system of tolerances and widths with arbitrarily long finite
  trajectories. We need only compactness for the **seam** data (the evolution
  up to its next seam is continuous for the topology in question). The existence of an
  infinite trajectory follows a general argument on compact spaces.

This variant omits the additional reference data B and splicing with them. It also doesn't
require estimates or choices uniform in slab number, and can use arbitrary slab duration
(we take one unit). We do not address the quantitative addendum Al2.4 on width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Iteration

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

noncomputable section

section

open World PDE PDE.Ein Set Filter Topology
open scoped Matrix.Norms.Elementwise

/-- A one-sided inverse trajectory under closed correspondences on compact state spaces.
Think of `R n y x` as saying that state `x` can result from evolving state `y` (possibly with a
change of data); the indices run backwards in time. -/
theorem exists_trajectory (X : ℕ → Type*)
    [∀ n, TopologicalSpace (X n)] [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)]
    (R : ∀ n, X (n + 1) → X n → Prop)
    (hc : ∀ n, IsClosed {p : X (n + 1) × X n | R n p.1 p.2})
    (h : ∀ n y, ∃ x, R n y x) :
    ∃ x : ∀ n, X n, ∀ n, R n (x (n + 1)) (x n) := by
  let S (m : ℕ) := {x : ∀ n, X n | ∀ n < m, R n (x (n + 1)) (x n)}
  have fin (m) (z : X m) : ∃ x ∈ S m, x m = z := by
    induction m with
    | zero =>
      exact ⟨Function.update (fun _ => Classical.ofNonempty) 0 z,
        fun n hn => (Nat.not_lt_zero n hn).elim, Function.update_self ..⟩
    | succ m ih =>
      obtain ⟨y, hy⟩ := h m z
      obtain ⟨x, hx, rfl⟩ := ih y
      refine ⟨Function.update x (m + 1) z, ?_, Function.update_self ..⟩
      intro n hn
      rw [Function.update_of_ne hn.ne]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
      · rw [Function.update_of_ne (Nat.succ_lt_succ hlt).ne]
        exact hx n hlt
      · rw [Function.update_self]
        exact hy

  have ne (m) : (S m).Nonempty := by
    obtain ⟨x, hx, _⟩ := fin m Classical.ofNonempty
    exact ⟨x, hx⟩
  have cl (m) : IsClosed (S m) := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      (hc n).preimage ((continuous_apply (n + 1)).prodMk (continuous_apply n))
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun _ _ h n hn => h n (Nat.lt_succ_of_lt hn)) ne (cl 0).isCompact cl
  exact ⟨x, fun n => mem_iInter.mp hx (n + 1) n (Nat.lt_succ_self n)⟩

/-- Gluing germs on unit slabs, using slab 0 also at negative backwards times.
Piece `f n` is used for backwards times in [n,n+1). -/
theorem germ_glue {X Y : Type*} [TopologicalSpace X]
    (back : X → ℝ) (hd : Continuous back) (f : ℕ → X → Y) (x : X)
    (agree : ∀ n : ℕ, back x = n + 1 → f n =ᶠ[𝓝 x] f (n + 1)) :
    (fun y => f ⌊back y⌋₊ y) =ᶠ[𝓝 x] f ⌊back x⌋₊ := by
  cases h : ⌊back x⌋₊ with
  | zero =>
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds (Nat.floor_eq_zero.mp h))] with y hy
    rw [Nat.floor_eq_zero.mpr hy]
  | succ n =>
    have hx : 0 ≤ back x := by
      by_contra! hh
      simp [Nat.floor_of_nonpos hh.le] at h
    obtain ⟨hl, hu⟩ := (Nat.floor_eq_iff hx).mp h
    rcases lt_or_eq_of_le hl with hl | hl
    · filter_upwards [hd.continuousAt.eventually (Ioo_mem_nhds hl hu)] with y hy
      rw [Nat.floor_eq_on_Ico _ _ ⟨hy.1.le, hy.2⟩]
    · have hn : n < back x := by simp [← hl]
      filter_upwards [hd.continuousAt.eventually (Ioo_mem_nhds hn hu),
        agree n (by simp [← hl])] with y hy he
      rcases lt_or_ge (back y) ((n + 1 : ℕ) : ℝ) with lt | ge
      · rw [Nat.floor_eq_on_Ico n _ ⟨hy.1.le, by simpa using lt⟩, he]
      · rw [Nat.floor_eq_on_Ico _ _ ⟨ge, hy.2⟩]

/-! ## Seam compactness -/

theorem isClosed_symm : IsClosed {y | DataSymm y} := by
  have h : IsClosed {g : Mat 4 4 | g.IsSymm} :=
    isClosed_eq continuous_id.matrix_transpose continuous_id
  simp only [DataSymm, ofPred_forall, ofPred_and]
  exact isClosed_iInter fun x =>
    (h.preimage (show Continuous (fun y : Data => y.1 x) from
      (continuous_apply x).comp continuous_fst)).inter
      (h.preimage (show Continuous (fun y : Data => y.2 x) from
        (continuous_apply x).comp continuous_snd))

theorem isClosed_match {X : Type} [TopologicalSpace X]
    (b : V 3 → ℝ) (d : ℝ) {f g : X → Data} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | Match b d (f x) (g x)} := by
  simp only [Match, ofPred_forall, ofPred_and]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    (isClosed_eq ((continuous_apply x).comp hf.fst) ((continuous_apply x).comp hg.fst)).inter
      (isClosed_eq ((continuous_apply x).comp hf.snd) ((continuous_apply x).comp hg.snd))

/-- Compactness of the state space in the topology of pointwise convergence. -/
theorem compact [ResetAPI] (Λ : ℝ) {m : ℕ} (hm : 10 ≤ m)
    {S : V 3 → Settings} {y : Data} {R A : ℝ}
    (hS : HBall m S R) (hy : DataBall m y A) (ht : DataTemporal y)
    (b : V 3 → ℝ) :
    ∃ cap > 0, ∀ ε ≤ cap, ∀ d,
      IsCompact {z | GoodData m b y ε z ∧ DataValid Λ S b d z} := by
  -- Choose the cap so slicedness is automatic for close symmetric data.
  have range : IsCompact (Set.range y.1) := by
    rw [show Set.range y.1 = y.1 '' cube from
      subset_antisymm (by rintro _ ⟨x, rfl⟩; exact hy.1.periodic.exists_mem_cube x)
        (image_subset_range ..)]
    exact isCompact_cube.image hy.1.continuous
  obtain ⟨δ, hδ, ht'⟩ := range.exists_cthickening_subset_open isOpen_sliced
    (by rintro _ ⟨x, rfl⟩ _; exact ht x)
  refine ⟨δ / embConst, div_pos hδ embConst_pos, ?_⟩
  intro ε he d
  have ball : IsCompact {z | DataBall m z ε} :=
    (isCompact_hBall (by omega)).prod (isCompact_hBall (by omega))
  have K : IsCompact {z | DataBall m (z - y) ε} :=
    (Homeomorph.subRight y).isCompact_preimage.mpr ball
  refine K.of_isClosed_subset (isClosed_iff_forall_filter.mpr ?_) fun z hz => hz.1.close
  intro z l hl h htend
  have tend : Tendsto id l (𝓝 z) := tendsto_id'.mpr htend
  have ev : ∀ᶠ i in l, GoodData m b y ε i ∧ DataValid Λ S b d i := le_principal_iff.mp h
  have close : DataBall m (z - y) ε :=
    K.isClosed.mem_of_tendsto tend (ev.mono fun _ hi => hi.1.close)
  have symm : DataSymm z := isClosed_symm.mem_of_tendsto tend (ev.mono fun _ hi => hi.1.symm)
  have agrees : Match b 0 z y :=
    (isClosed_match b 0 continuous_id (continuous_const (y := y))).mem_of_tendsto tend
      (ev.mono fun _ hi => hi.1.agrees)
  have temporal : DataTemporal z := by
    intro x
    have near : dist (z.1 x) (y.1 x) ≤ δ := by
      rw [dist_eq_norm_sub]
      exact (close.1.norm_le (by omega) x).trans ((le_div_iff₀' embConst_pos).mp he)
    exact ht' (Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨x, rfl⟩ near) (symm x).1
  refine ⟨⟨symm, temporal, close, agrees⟩,
    ResetAPI.stableValid (K := ε + A) hm hS tend ?_ symm temporal⟩
  filter_upwards [ev] with i hi
  refine ⟨?_, hi.1.symm, hi.1.temporal, hi.2⟩
  simpa only [sub_add_cancel, id_eq] using hi.1.close.add hy

/-! ## Setting up the stages -/

def t (n : ℕ) : ℝ := - (n : ℝ)

theorem t_succ (n : ℕ) : t (n + 1) < t n := by simp [t]

variable {s : Setup}

def states (s : Setup) (n : ℕ) (δ d : ℝ) : Set Data :=
  {y | s.good (t (n + 1)) δ y ∧ s.valid (t (n + 1)) d y}

/-- Ability to reset data coming in with tolerance η, while preserving them up to any
nonnegative width ≤ d on which they are already valid. -/
def Reset (s : Setup) (n : ℕ) (δ d η : ℝ) : Prop :=
  ∀ l ∈ Icc 0 d, ∀ y, s.good (t (n + 1)) η y → s.valid (t (n + 1)) l y →
    ∃ z ∈ states s n δ d, Match (s.b (t (n + 1))) l z y

/-- A stage at index n, running from time t(n+1) to time t(n). Its states are data at the
earlier time after resetting; d is the validity width there, d' at the end.
See file header for the tolerances ε δ η. -/
structure Stage (s : Setup) (n : ℕ) where
  ε : ℝ
  δ : ℝ
  η : ℝ
  d : ℝ
  d' : ℝ
  evolve : Data → V 4 → Mat 4 4
  η_pos : 0 < η
  d_pos : 0 < d
  d'_pos : 0 < d'
  block : s.IsBlock (t (n + 1)) (t n) δ ε evolve
  compact : IsCompact (states s n δ d)
  nonempty : (states s n δ d).Nonempty
  reset : Reset s n δ d η
  valid (y) : y ∈ states s n δ d → s.valid (t n) d' (traceData (evolve y) (t n))

theorem exists_stage [ResetAPI] [BlockAPI] (hs : s.Protected)
    (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ a : Stage s n, a.ε = ε := by
  have ht : t n < s.topTime :=
    (neg_nonpos.mpr (Nat.cast_nonneg _)).trans_lt hs.topTime_pos
  have ht' : t (n + 1) < s.o := (t_succ n).trans (ht.trans hs.topTime_lt)
  have hm : 10 ≤ s.m := by unfold Setup.m; omega
  obtain ⟨valid, symm, temporal, ⟨_, ball⟩, ⟨_, ballS⟩⟩ := BlockAPI.aux hs ht'
  obtain ⟨cap, hc, K⟩ := compact s.lam hm ballS ball temporal (s.b (t (n + 1)))
  obtain ⟨δ, hδ, evolve, block⟩ := BlockAPI.block hs (t_succ n) ht he hc
  obtain ⟨d, hd, η, hη, reset⟩ :=
    ResetAPI.regular hm ballS ball symm temporal (hs.front ht') valid hδ.1
  have can : Reset s n δ d η := by
    intro l hl y hy hv
    obtain ⟨z, zb, zs, zt, zv, zm⟩ := reset hl hy.close hy.symm hy.temporal hv
    exact ⟨z, ⟨⟨zs, zt, zb, (zm.mono hl.1).trans hy.agrees⟩, zv⟩, zm⟩
  -- Start state by resetting straight from auxiliary data, with nothing retained past
  -- the protected region.
  have seed : s.good (t (n + 1)) η (traceData s.g (t (n + 1))) :=
    ⟨symm, temporal, by rw [sub_self]; exact DataBall.zero hη.le, Match.refl _ _ _⟩
  obtain ⟨z, hz, _⟩ := can 0 ⟨le_rfl, hd.le⟩ _ seed valid
  obtain ⟨d', hd', prop⟩ := block.valid hd
  exact ⟨⟨ε, δ, η, d, d', evolve, hη, hd, hd', block, K _ hδ.2 d, ⟨z, hz⟩,
    can, fun _ hy => prop hy.1 hy.2⟩, rfl⟩

theorem stages [ResetAPI] [BlockAPI] (hs : s.Protected) (ε : ℝ) (he : 0 < ε) :
    ∃ a : ∀ n, Stage s n, (a 0).ε = ε ∧ ∀ n, (a (n + 1)).ε = (a n).η := by
  choose stage spec using exists_stage hs
  let a : ∀ n, Stage s n :=
    Nat.rec (stage 0 ε he) fun n p => stage (n + 1) p.η p.η_pos
  exact ⟨a, spec 0 ε he, fun n => spec (n + 1) (a n).η (a n).η_pos⟩

variable (a : ∀ n, Stage s n)

/-- The width through which we demand matching at the beginning of stage n. Both
the reset and the preceding evolution can give valid data through this width. -/
def overlap (n : ℕ) := min (a n).d (a (n + 1)).d'

theorem overlap_pos (n : ℕ) : 0 < overlap a n :=
  lt_min (a n).d_pos (a (n + 1)).d'_pos

theorem trajectory (ha : ∀ n, (a (n + 1)).ε = (a n).η) :
    ∃ y : ℕ → Data, (∀ n, y n ∈ states s n (a n).δ (a n).d) ∧
      ∀ n, Match (s.b (t (n + 1))) (overlap a n) (y n)
        (traceData ((a (n + 1)).evolve (y (n + 1))) (t (n + 1))) := by
  let S (n : ℕ) := states s n (a n).δ (a n).d
  have ne (n) : Nonempty ↥(S n) := (a n).nonempty.to_subtype
  have kc (n) : CompactSpace ↥(S n) := isCompact_iff_compactSpace.mp (a n).compact
  let endpoint (n : ℕ) (z : S n) := traceData ((a n).evolve z) (t n)
  let R (n : ℕ) (y : S (n + 1)) (z : S n) :=
    Match (s.b (t (n + 1))) (overlap a n) z (endpoint (n + 1) y)
  have cont (n) : Continuous (endpoint n) :=
    ((a n).block.continuousOn.mono (show S n ⊆ _ from fun _ h => h.1)).domRestrict

  have step (n) (y : S (n + 1)) : ∃ z, R n y z := by
    have good := (a (n + 1)).block.good y.2.1
    rw [ha] at good
    obtain ⟨z, hz, hm⟩ := (a n).reset (overlap a n) ⟨(overlap_pos a n).le, min_le_left ..⟩
      (endpoint (n + 1) y) good
      (DataValid.mono ((a (n + 1)).valid y y.2) (min_le_right ..))
    exact ⟨⟨z, hz⟩, hm⟩
  obtain ⟨y, hy⟩ := exists_trajectory (fun n => S n) R
    (fun n => isClosed_match _ _
      (continuous_subtype_val.comp continuous_snd)
      ((cont (n + 1)).comp continuous_fst)) step
  exact ⟨fun n => y n, fun n => (y n).2, hy⟩

/-! ## Gluing the spacetime germs -/

def index (p : V 4) : ℕ := ⌊-p 0⌋₊

theorem index_lt (p : V 4) : t (index p + 1) < p 0 := by
  rw [t, neg_lt, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

def glue (g : ℕ → V 4 → Mat 4 4) (p : V 4) := g (index p) p

theorem terminal (g : ℕ → V 4 → Mat 4 4) :
    traceData (glue g) 0 = traceData (g 0) 0 := by
  apply traceData_congr
  intro x
  have near : ∀ᶠ p in 𝓝 (tx 0 x), -p 0 < 1 :=
    (continuous_apply _).neg.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [near] with p hp
  rw [glue, index, Nat.floor_eq_zero.mpr hp]

theorem glued [BlockAPI] (hs : s.Protected)
    (y : ℕ → Data) (hy : ∀ n, y n ∈ states s n (a n).δ (a n).d)
    (hm : ∀ n, Match (s.b (t (n + 1))) (overlap a n) (y n)
      (traceData ((a (n + 1)).evolve (y (n + 1))) (t (n + 1)))) :
    s.Result (glue fun n => (a n).evolve (y n)) := by
  constructor
  · intro p hp hd
    exact (a _).block.agrees (hy (index p)).1 ⟨(index_lt p).le, hp⟩ hd
  intro p hp hr hd
  let g (n : ℕ) := (a n).evolve (y n)
  have germ : glue g =ᶠ[𝓝 p] g (index p) := by
    apply germ_glue _ (continuous_apply 0).neg
    intro n hn
    have time : p 0 = t (n + 1) := by simp [t, ← hn]
    apply BlockAPI.unique hs hp
    · exact (a n).block.regular (hy n).1 ⟨time.ge, hp⟩
    · exact (a _).block.regular (hy _).1 ⟨(t_succ _).le.trans time.ge, hp⟩
    have inside : sp p ∈ zone (s.b (p 0)) (overlap a n) :=
      lt_of_le_of_lt hd (overlap_pos a n)
    have openZone := (hs.front (hp.trans hs.topTime_lt)).zone_isOpen (overlap_pos a n).le
    rw [time] at inside openZone ⊢
    filter_upwards [openZone.mem_nhds inside] with x hx
    dsimp only [g]
    rw [(a n).block.trace (hy n).1]
    exact hm n x hx

  have reg : s.Regular (g (index p)) p :=
    (a _).block.regular (hy _).1 ⟨(index_lt p).le, hp⟩
  have vac : s.Vac (g (index p)) p :=
    (a _).block.vac (hy _).1 (a _).d_pos (hy _).2 ⟨index_lt p, hp⟩ hr hd
  filter_upwards [reg, vac, germ.eventuallyEq_nhds] with q h v e
  exact ⟨e.self_of_nhds.symm ▸ h.1, h.2.1.congr_of_eventuallyEq e,
    (FΛ_congr _ .rfl e).trans v.1, (C_congr .rfl e).trans v.2⟩

public theorem makeIterationAPI [ResetAPI] [BlockAPI] : IterationAPI where
  iterate {s} hs {ε} he := by
    obtain ⟨a, rfl, ha⟩ := stages hs ε he
    obtain ⟨y, hy, hm⟩ := trajectory a ha
    refine ⟨_, glued a hs y hy hm, ?_⟩
    rw [terminal]
    have good := (a 0).block.good (hy 0).1
    have valid := (a 0).valid _ (hy 0)
    rw [show t 0 = 0 by simp [t]] at good valid
    exact ⟨good, (a 0).d', (a 0).d'_pos, valid⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Repair.Iteration.makeIterationAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Iteration
