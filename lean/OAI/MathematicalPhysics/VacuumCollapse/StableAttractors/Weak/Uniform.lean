module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Action
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Smooth families and uniformity

We reuse the compactness criterion: on an open set,
bounded smooth families have smooth ultralimits, commuting with taking
derivatives. In particular for a pointwise convergent sequence we know
the only possible limit, so get convergence with derivatives.
(Some proofs use hyper-indexing, but ordinary sequence results have
no such dependency in the statements.)

For the parameter-dependent distribution API of `Weak/Param`,
we use this compactness as follows:

* `Family` on a box (product domain) expresses validity at each
  parameter, with uniform bounds for the parameter derivatives only
  on compacta; no convergence hypothesis on those derivatives.
* On open boxes this matches local validity (`PWOn`): get derivative
  convergence by compactness on the fixed-test probe families; use
  finite partitions of unity to handle the local-to-global direction.
* Then it's easier to prove stability under operations (e.g., a change
  in parameter) by checking `Family` on such boxes than going directly
  through the definition of `PValid`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Filter Topology

set_option linter.unusedSectionVars false -- standard finite dimensional setting throughout

open Internal

variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P]
  [Axes P κ] [Fintype κ]
variable {A B : Type} {s s' : Set P} {p : P}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FDReal W]

/-! ## Ordinary smooth families -/

namespace UniformOn
variable {f g : A → P → V}

theorem mono (h : UniformOn s f) (hs : s' ⊆ s) : UniformOn s' f :=
  ⟨fun a p hp => h.smooth a p (hs hp), fun c d => h.bd c (d.trans hs)⟩

theorem reindex (h : UniformOn s f) (i : B → A) : UniformOn s (fun b => f (i b)) where
  smooth b := h.smooth (i b)
  bd c d w := by
    obtain ⟨x, hx⟩ := h.bd c d w
    exact ⟨x, fun b => hx (i b)⟩

theorem congr (h : UniformOn s f) (hs : IsOpen s) (e : ∀ a, Set.EqOn (f a) (g a) s) :
    UniformOn s g where
  smooth a p hp := (h.smooth a p hp).congr ((e a).eventuallyEq_of_mem (hs.mem_nhds hp)).symm
  bd c d w := by
    obtain ⟨x, hx⟩ := h.bd c d w
    refine ⟨x, fun a p hp => ?_⟩
    rw [← pds_congr w ((e a).eventuallyEq_of_mem (hs.mem_nhds (d hp)))]
    exact hx _ _ hp

theorem add (h : UniformOn s f) (j : UniformOn s g) :
    UniformOn s (fun a p => f a p + g a p) where
  smooth a p hp := (h.smooth a p hp).add (j.smooth a p hp)
  bd c d w := by
    obtain ⟨x, hx⟩ := h.bd c d w
    obtain ⟨y, hy⟩ := j.bd c d w
    refine ⟨x + y, fun a p hp => ?_⟩
    rw [pds_add w ((h.smooth a p (d hp)).lower le_top) ((j.smooth a p (d hp)).lower le_top)]
    exact (norm_add_le ..).trans (add_le_add (hx _ _ hp) (hy _ _ hp))

theorem clm (h : UniformOn s f) (c : V →L[ℝ] W) :
    UniformOn s (fun a p => c (f a p)) where
  smooth a p hp := (h.smooth a p hp).clm c
  bd k d w := by
    obtain ⟨x, hx⟩ := h.bd k d w
    refine ⟨‖c‖ * x, fun a p hp => ?_⟩
    rw [pds_clm c w ((h.smooth a p (d hp)).lower le_top)]
    exact (c.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx _ _ hp) (norm_nonneg c))

theorem neg (h : UniformOn s f) : UniformOn s (fun a p => -f a p) :=
  h.clm (-ContinuousLinearMap.id ℝ V)

theorem sum {t : Finset B} {u : B → A → P → V} (h : ∀ i ∈ t, UniformOn s (u i)) :
    UniformOn s (fun a p => ∑ i ∈ t, u i a p) := by
  have e := Finset.sum_induction u (UniformOn s) (fun _ _ => add)
    (uniform_fixed fun _ _ => CAt.const _) h
  simpa only [← Finset.sum_apply] using e

theorem constant {u : A → V} (x : ℝ) (h : ∀ a, ‖u a‖ ≤ x) :
    UniformOn s (fun a _ => u a) where
  smooth _ _ _ := CAt.const _
  bd _ _ w := by
    rcases eq_or_ne w [] with rfl | hn
    · exact ⟨x, fun a _ _ => h a⟩
    · refine ⟨0, fun _ _ _ => ?_⟩
      simp [pds_const_of_ne_nil w hn]

private theorem sym (h : UniformOn s f) (hs : IsOpen s) (a : ℋ A)
    (p : P) (hp : p ∈ s) (q : ℋ P) (hq : Cv q p) :
    ordinary.Sym (⊤ + 1) (f a) q (fun _ => 1) 1 := by
  obtain ⟨K, c, k, d⟩ := exists_compact_subset hs hp
  have ev := hq.ev (mem_interior_iff_mem_nhds.mp k)
  refine ⟨fun _ _ => ev.mono fun hy => (h.smooth a q (d hy)).lower le_top, fun w _ _ => ?_⟩
  obtain ⟨x, b⟩ := h.bd c d w
  exact .of_const (C := x) (ev.mono fun hy => by simpa using b a q hy)

private theorem of_cvJet (h : ∀ a, COn ⊤ (f a) s)
    (hc : ∀ a : ℋ A, ∀ p ∈ s, ∀ q : ℋ P, Cv q p → ∃ g, CvJet ⊤ (f a) q g p) :
    UniformOn s f where
  smooth := h
  bd {S} c d w := by
    have hh (x : ℋ (A × S)) : ∃ C : ℝ, Ev (‖pds w (f x.1) x.2‖ ≤ C) := by
      obtain ⟨p, hp, cv⟩ := exists_cv_mem c (x := x.2.val) (Ev.all x.2.property)
      obtain ⟨g, hg⟩ := hc x.1 p (d hp) x.2 cv
      exact ⟨_, (hg.cv w le_top).norm.eventually (ge_mem_nhds (lt_add_one _))⟩
    obtain ⟨C, e⟩ := uniform_of_follows (l := ⊤)
      (p := fun C (x : A × S) => ‖pds w (f x.1) x.2‖ ≤ C)
      (fun _ _ le _ hx => hx.trans le) (fun x _ => hh x)
    exact ⟨C, fun a p hp => eventually_top.mp e (a, ⟨p, hp⟩)⟩

variable {Q τ : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FDReal Q]
  [Axes Q τ] [Fintype τ]

theorem comp {r : Set Q} {g : Q → P} (h : UniformOn s f) (hs : IsOpen s)
    (hg : COn ⊤ g r) (hm : Set.MapsTo g r s) :
    UniformOn r (fun a q => f a (g q)) := by
  refine of_cvJet (fun a q hq => (h.smooth a (g q) (hm hq)).comp _ (hg q hq))
    (fun a q hq y hy => ?_)
  obtain ⟨f₀, j⟩ := exists_cvJet hs (h.sym hs a)
  exact ⟨f₀ ∘ g, (j (g q) (hm hq) (g y) (hy.post (hg q hq).continuousAt)).comp
    (.fixed (hg q hq) hy)⟩

/-- Pointwise limits of a uniformly bounded family retain smoothness and bounds.
Derivative convergence even with small variations of position. -/
theorem limit {u : A × ℕ → P → V} (h : UniformOn s u) (hs : IsOpen s)
    (ht : ∀ a p, p ∈ s → Tendsto (fun n => u (a, n) p) atTop (𝓝 (f a p))) :
    UniformOn s f ∧ ∀ a p, p ∈ s → ∀ w,
      Tendsto (fun z : ℕ × P => pds w (u (a, z.1)) z.2) (atTop ×ˢ 𝓝 p)
        (𝓝 (pds w (f a) p)) := by
  have jet a {n : ℋ ℕ} (hn : Follows n atTop) :=
    cvJet_of_pointwise hs (h.sym hs (a, n)) (g := f a)
      (fun p hp => (ht a p hp).comp hn)
  have td a p (hp : p ∈ s) w :
      Tendsto (fun z : ℕ × P => pds w (u (a, z.1)) z.2) (atTop ×ˢ 𝓝 p)
        (𝓝 (pds w (f a) p)) := by
    exact tendsto_of_follows fun z hz =>
      (jet a (n := z.1) (tendsto_fst.comp hz) p hp z.2 (tendsto_snd.comp hz)).cv w le_top
  refine ⟨⟨(fun a p hp => (jet a follows_n p hp p cv_const).reg), ?_⟩, td⟩
  intro R c d w
  obtain ⟨C, b⟩ := h.bd c d w
  exact ⟨C, fun a p hp => le_of_tendsto
    ((td a p (d hp) w).comp (tendsto_id.prodMk tendsto_const_nhds)).norm
    (Eventually.of_forall fun n => b (a, n) p hp)⟩

end UniformOn

/-! ## Product-domain calculus -/

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E ι] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
include ι
variable {D : Set E}
variable {u v : A → 𝒲 (P × E → V)}

namespace Internal

/-- Package of smoothness, distributional validity, and uniformity on a product.
We will also restrict in the parameter or space variable; validity includes
convergence of scalar probes, not just boundedness. -/
structure Family (s : Set P) (D : Set E) (u : A → 𝒲 (P × E → V)) : Prop where
  smooth (a : A) [Tick] : COn ⊤ (u a) (s ×ˢ D)
  valid (a : A) {p} : p ∈ s → Valid D (fun y => u a (p, y))
  uniform {φ} : Test D φ →
    UniformOn s (fun i : A × ℕ => fun p => probe (fun y => seq (u i.1) i.2 (p, y)) φ)

variable {φ : E → ℝ}

theorem probe_derivatives {f : P × E → V} (h : COn ⊤ f (s ×ˢ D)) (hp : p ∈ s) (t : Test D φ) :
    CAt ⊤ (fun q => probe (fun y => f (q, y)) φ) p ∧
    ∀ w : List κ, pds w (fun q => probe (fun y => f (q, y)) φ) p = probe (cut f w p) φ := by
  have := IsAxesVolume.haar E
  have j : IntJet ⊤ volume (fun q y => φ y • f (q, y)) p := by
    refine intJet_compact_support t.compact
      (fun y hy => (t.smooth.contDiffAt.comp _ contDiffAt_snd).smul (h (p, y) ⟨hp, t.supp hy⟩))
      (Eventually.of_forall fun q y hy => subset_tsupport _ ?_)
    exact fun z => hy (by simp [z])
  refine ⟨j.reg, fun w => (j.pds w le_top).trans (integral_congr_ae (ae_of_all _ fun y => ?_))⟩
  change pds w (fun q => φ y • f (q, y)) p = φ y • cut f w p y
  by_cases z : φ y = 0
  · simp [z, pds_zero]
  exact pds_clm (ContinuousLinearMap.lsmul ℝ ℝ (φ y)) w
    (((h (p, y) ⟨hp, t.mem z⟩).lower le_top).comp p (contDiffAt_id.prodMk contDiffAt_const))

theorem cut_smooth {f : P × E → V} (h : COn ⊤ f (s ×ˢ D)) (hp : p ∈ s) (w : List κ) :
    COn ⊤ (cut f w p) D := by
  intro y hy
  have : CAt ⊤ (fun z : P × E => cut f w z.1 z.2) (p, y) := by
    induction w with
    | nil => exact h _ ⟨hp, hy⟩
    | cons i _ ih => exact ih.pd_fst i le_top
  exact this.comp y (contDiffAt_const.prodMk contDiffAt_id)

namespace Family

theorem probeAction (h : Family s D u) :
    ParamAction s D (fun i : A × ℕ => fun p => probe (fun y => seq (u i.1) i.2 (p, y))) :=
  ⟨fun i _ hp => action_probe (@(h.valid i.1 hp).smooth ⟨i.2⟩), fun t => h.uniform t⟩

theorem limit (h : Family s D u) (hs : IsOpen s) (t : Test D φ) :
    UniformOn s (fun a p => pair (fun y => u a (p, y)) φ) ∧
    ∀ a p, p ∈ s → ∀ w : List κ,
      Tendsto (seq (probe (cut (u a) w p) φ)) atTop
        (𝓝 (pds w (fun q => pair (fun y => u a (q, y)) φ) p)) := by
  obtain ⟨hu, ht⟩ := (h.uniform t).limit hs
    (f := fun a p => pair (fun y => u a (p, y)) φ)
    (fun a _ hp => (h.valid a hp).pair_tendsto t)
  exact ⟨hu, fun a p hp w => ((ht a p hp w).comp (tendsto_id.prodMk tendsto_const_nhds)).congr
    fun n => (probe_derivatives (@h.smooth a ⟨n⟩) hp t).2 w⟩

theorem pValid (h : Family s D u) (hs : IsOpen s)
    (c : IsCompact s') (d : s' ⊆ s) : PValid s' D u where
  smooth a _ z hz := h.smooth a z ⟨d hz.1, hz.2⟩
  conv a p hp w φ t := converges_of_tendsto ((h.limit hs t).2 a p (d hp) w)
  bounded w φ t := by
    obtain ⟨C, b⟩ := (h.uniform t).bd c d w
    refine ⟨C, fun a i p hp => ?_⟩
    rw [← (probe_derivatives (h.smooth a) (d hp) t).2 w]
    exact b (a, i.n) p hp

theorem pwAt {x : E} (h : Family s D u) (hs : IsOpen s) (hp : p ∈ s) (hd : D ∈ 𝓝 x) :
    PWAt u p x := by
  obtain ⟨_, c, k, d⟩ := exists_compact_subset hs hp
  exact ⟨_, mem_interior_iff_mem_nhds.mp k, _, hd, h.pValid hs c d⟩

theorem mono {D' : Set E} (h : Family s D u) (hs : s' ⊆ s) (hd : D' ⊆ D) : Family s' D' u :=
  ⟨fun a _ z hz => h.smooth a z ⟨hs hz.1, hd hz.2⟩,
    fun a _ hp => (h.valid a (hs hp)).mono hd,
    fun t => (h.uniform (t.mono hd)).mono hs⟩

theorem of_compact
    (h : ∀ ⦃r⦄, IsCompact r → r ⊆ s → PValid r D u) : Family s D u := by
  have single {p} (hp : p ∈ s) := h isCompact_singleton (Set.singleton_subset_iff.mpr hp)
  have sm (a : A) [Tick] : COn ⊤ (u a) (s ×ˢ D) :=
    fun z hz => (single hz.1).smooth a z ⟨rfl, hz.2⟩
  refine ⟨sm, fun a p hp => ⟨cut_smooth (sm a) hp [], fun t =>
    (single hp).conv a (p := p) rfl [] t⟩, fun t =>
      ⟨fun i _ hp => (probe_derivatives (@sm i.1 ⟨i.2⟩) hp t).1, fun c d w => ?_⟩⟩
  obtain ⟨C, b⟩ := (h c d).bounded w t
  refine ⟨C, fun i p hp => ?_⟩
  simp only [seq]
  rw [(probe_derivatives (@sm i.1 ⟨i.2⟩) (d hp) t).2 w]
  exact @b i.1 ⟨i.2⟩ p hp

end Family

/-! ### Compactness in both variables -/

omit ι in
theorem uniform_compact {X : Type} [TopologicalSpace X] {S : Set X}
    (hc : IsCompact S) (f : A → X → ℝ)
    (h : ∀ p ∈ S, ∃ C, ∀ᶠ q in 𝓝 p, q ∈ S → ∀ a, f a q ≤ C) :
    ∃ C, ∀ p ∈ S, ∀ a, f a p ≤ C := by
  have e : ∀ᶠ z : ℝ × X in atTop ×ˢ 𝓝ˢ S, z.2 ∈ S → ∀ a, f a z.2 ≤ z.1 := by
    refine hc.mem_prod_nhdsSet_of_forall fun p hp => ?_
    obtain ⟨C, b⟩ := h p hp
    exact ((eventually_ge_atTop C).prod_mk b).mono fun _ hz hq a => (hz.2 hq a).trans hz.1
  obtain ⟨C, hC⟩ := e.curry.exists
  exact ⟨C, fun p hp => hC.self_of_nhdsSet p hp hp⟩

theorem cut_valid (h : PWOn u s D) (a : A) (hp : p ∈ s) (w : List κ) :
    Valid D (cut (u a) w p) := by
  refine WOn.valid (fun x hx => ?_)
  obtain ⟨r, hr, S, hS, g⟩ := h p hp x hx
  have k := mem_of_mem_nhds hr
  exact ⟨S, hS, cut_smooth (g.smooth a) k w, fun t => g.conv a k w t⟩

theorem compact_valid (h : PWOn u s D) (c : IsCompact s') (d : s' ⊆ s) : PValid s' D u where
  smooth a _ z hz := by
    obtain ⟨r, hr, S, hS, g⟩ := h _ (d hz.1) _ hz.2
    exact g.smooth a z ⟨mem_of_mem_nhds hr, mem_of_mem_nhds hS⟩
  conv a _ hp w _ t := (cut_valid h a (d hp) w).conv t
  bounded w φ t := by
    let F (i : A × ℕ) p := ‖probe (cut (seq (u i.1) i.2) w p) φ‖
    suffices ∃ C, ∀ p ∈ s', ∀ i, F i p ≤ C by
      obtain ⟨C, b⟩ := this
      exact ⟨C, fun a n p hp => b p hp (a, n.n)⟩
    refine uniform_compact c F (fun p hp => ?_)
    choose r hr S hS v using fun x : D => h p (d hp) x x.property
    obtain ⟨l, ψ, tψ, e⟩ := t.partition (U := S) fun x hx => ⟨_, hS ⟨x, hx⟩⟩
    choose C b using fun x => (v x).bounded w ((tψ x).mono Set.inter_subset_right)
    refine ⟨∑ x ∈ l, C x, ?_⟩
    filter_upwards [(eventually_all_finset l).mpr (fun x _ => hr x)] with q hq hqs i
    let : Tick := ⟨i.2⟩
    change ‖probe (cut (u i.1) w q) φ‖ ≤ _
    have tl := probe_linear (cut_valid h i.1 (d hqs) w).smooth
    rw [e, tl.sum (fun x _ => (tψ x).mono Set.inter_subset_left)]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun x hx => b x i.1 q (hq x hx))

end Internal

theorem PWOn.family (h : PWOn u s D) : Family s D u :=
  .of_compact (fun _ => compact_valid h)

/-! ### Operator actions -/

namespace Internal.Family

theorem opProbeAction (h : Family s D u) (hs : IsOpen s) :
    ParamAction s D (fun i : A × ℕ => fun p =>
      opProbe (W := W) (fun y => seq (u i.1) i.2 (p, y))) where
  action i p hp := action_opProbe (@(h.valid i.1 hp).smooth ⟨i.2⟩)
  uniform t := by
    let b := Module.finBasis ℝ (V →L[ℝ] W)
    have g := UniformOn.sum (t := Finset.univ) (fun i _ =>
      (h.uniform (t.clm (coeff b i))).clm (b i))
    exact g.congr hs (fun i _ hp =>
      (opProbe_expand (@(h.valid i.1 hp).smooth ⟨i.2⟩) t b).symm)

end Internal.Family

theorem Test.to_family {φ : E → V} (h : Test D φ)
    {g : P × E → W} (c : COn ⊤ g (s ×ˢ D))
    (z : ∀ p y, φ y = 0 → g (p, y) = 0) : TestFamily s D g where
  smooth := by
    intro w hw
    by_cases hy : w.2 ∈ tsupport φ
    · exact c _ ⟨hw.1, h.supp hy⟩
    · exact (CAt.const 0).congr ((continuousAt_snd.tendsto.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hy)).mono fun _ he => z _ _ he)
  supp := ⟨_, h.compact, h.supp, fun p _ y ne => subset_tsupport _ fun e => ne (z p y e)⟩

theorem Test.mul_family {φ : E → ℝ} (h : Test D φ)
    {g : P × E → W} (c : COn ⊤ g (s ×ˢ D)) :
    TestFamily s D (fun z => φ z.2 • g z) :=
  h.to_family (fun z hz => (h.smooth.contDiffAt.comp z contDiffAt_snd).smul (c z hz))
    (fun _ _ e => by simp [e])

/-! ### Operations preserving families -/

namespace Internal

theorem slice_smooth {f : P × E → V} (c : COn ⊤ f (s ×ˢ D)) (hp : p ∈ s) :
    COn ⊤ (fun y => f (p, y)) D :=
  fun y hy => (c (p, y) ⟨hp, hy⟩).comp y (contDiffAt_const.prodMk contDiffAt_id)

namespace Family

theorem op {g : P × E → V →L[ℝ] W} (h : Family s D u) (hs : IsOpen s)
    (c : COn ⊤ g (s ×ˢ D)) :
    Family s D (fun a => fun z => g z (u a z)) where
  smooth a _ z hz := (c z hz).clm_apply (h.smooth a z hz)
  valid a _ hp := (h.valid a hp).op (slice_smooth c hp)
  uniform t := ((h.opProbeAction hs).test_family hs (t.mul_family c) :)

theorem add (h : Family s D u) (g : Family s D v) (hs : IsOpen s) :
    Family s D (fun a => u a + v a) where
  smooth a _ z hz := (h.smooth a z hz).add (g.smooth a z hz)
  valid a _ hp := (h.valid a hp).add (g.valid a hp)
  uniform {φ} t := by
    refine ((h.uniform t).add (g.uniform t)).congr hs fun i p hp => ?_
    simp only [probe, seq, Pi.add_apply, smul_add]
    exact (integral_add
      (t.smul_right (@(h.valid i.1 hp).smooth ⟨i.2⟩)).integrable
      (t.smul_right (@(g.valid i.1 hp).smooth ⟨i.2⟩)).integrable).symm

theorem pdSnd (h : Family s D u) (hs : IsOpen s) (i : ι) :
    Family s D (fun a => fun z => pd i (fun y => u a (z.1, y)) z.2) where
  smooth a _ z hz := (h.smooth a z hz).pd_snd i le_top
  valid a _ hp := (h.valid a hp).pd i
  uniform t := (h.uniform (t.pd i)).neg.congr hs fun j _ hp =>
    (probe_pd (@(h.valid j.1 hp).smooth ⟨j.2⟩) t i).symm

theorem pdFst (h : Family s D u) (hs : IsOpen s) (i : κ) :
    Family s D (fun a => fun z => pd i (fun q => u a (q, z.2)) z.1) where
  smooth a _ z hz := (h.smooth a z hz).pd_fst i le_top
  valid a _ hp :=
    ⟨cut_smooth (h.smooth a) hp [i],
      fun t => converges_of_tendsto ((h.limit hs t).2 a _ hp [i])⟩
  uniform t := ((h.uniform t).pd i).congr hs fun j _ hp =>
    (probe_derivatives (@h.smooth j.1 ⟨j.2⟩) hp t).2 [i]

theorem congr (h : Family s D u) (hs : IsOpen s) (hd : IsOpen D)
    (e : ∀ a [Tick], Set.EqOn (u a) (v a) (s ×ˢ D)) : Family s D v where
  smooth a _ z hz := (h.smooth a z hz).congr
    ((e a).eventuallyEq_of_mem ((hs.prod hd).mem_nhds hz)).symm
  valid a _ hp := (h.valid a hp).congr (fun _ hy =>
    eventually_of_mem (hd.mem_nhds hy) fun _ hz => e a ⟨hp, hz⟩)
  uniform t := (h.uniform t).congr hs fun i p hp =>
    probe_congr (fun y hy => @e i.1 ⟨i.2⟩ (p, y) ⟨hp, hy⟩) t

theorem of_valid {f : 𝒲 (E → V)} (h : Valid D f) :
    Family s D (fun _ : A => fun z => f z.2) where
  smooth _ _ z hz := (h.smooth _ hz.2).comp z contDiffAt_snd
  valid _ _ _ := h
  uniform {φ} t := by
    obtain ⟨C, b⟩ := (h.pair_tendsto t).norm.bddAbove_range
    exact .constant (u := fun i : A × ℕ => probe (seq f i.2) φ) C
      (fun i => b ⟨i.2, rfl⟩)

variable {Q τ : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FDReal Q]
  [Axes Q τ] [Fintype τ]

theorem reparam {r : Set Q} {g : Q → P} (h : Family s D u) (hs : IsOpen s)
    (c : COn ⊤ g r) (hm : Set.MapsTo g r s) :
    Family r D (fun a => fun z => u a (g z.1, z.2)) where
  smooth a _ z hz := (h.smooth a (g z.1, z.2) ⟨hm hz.1, hz.2⟩).comp z
    (((c _ hz.1).comp z contDiffAt_fst).prodMk contDiffAt_snd)
  valid a _ hp := h.valid a (hm hp)
  uniform t := (h.uniform t).comp hs c hm

theorem reindex (h : Family s D u) (i : B → A) : Family s D (fun b => u (i b)) where
  smooth b := h.smooth (i b)
  valid b _ hp := h.valid (i b) hp
  uniform t := (h.uniform t).reindex (fun j : B × ℕ => (i j.1, j.2))

theorem fixed {f : A → P × E → V} (h : UniformOn (s ×ˢ D) f) :
    Family s D (fun a => f a) where
  smooth a := h.smooth a
  valid a _ hp := valid_fixed (slice_smooth (h.smooth a) hp)
  uniform {φ} t := by
    refine ⟨fun i _ hp => (probe_derivatives (h.smooth i.1) hp t).1, fun {R} c d w => ?_⟩
    obtain ⟨C, b⟩ := h.bd (c.prod t.compact) (Set.prod_mono d t.supp) (w.map Sum.inl)
    refine ⟨∫ y, ‖φ y‖ * C, fun i p hp => ?_⟩
    simp only [seq]
    rw [(probe_derivatives (h.smooth i.1) (d hp) t).2 w]
    refine norm_integral_le_of_norm_le (t.integrable.norm.mul_const C) (ae_of_all _ fun y => ?_)
    simp only [norm_smul]
    by_cases hy : φ y = 0
    · simp [hy]
    rw [cut, pds_left w ((h.smooth i.1 (p, y) ⟨d hp, t.mem hy⟩).lower le_top)]
    exact mul_le_mul_of_nonneg_left (b i.1 _ ⟨hp, subset_tsupport _ hy⟩) (norm_nonneg _)

end Family
end Internal

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
