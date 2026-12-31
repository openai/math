module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Avoidance
import Mathlib.Topology.ContinuousMap.Compact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Prescribing a product of balls

Topological ingredient for the record theorem (also wall records).
Rows are continuous outputs attained (in the secant slope sense) by
inputs in respective subspaces. They have triangular dependence: after
solving a row, can still solve all lower-index ones without affecting it.

`fusion`: continuous right inverse on a product of closed balls.
`fusionG`: refinement landing in a Gδ, used to impose separation from
an auxiliary marker even across distinct records.

We first use a contraction to solve each row in isolation, in a fixed
finite-dimensional slice. Then inductively solve prefixes. When adding
a row, make its radius small enough that the old finitely many solvers
still apply, and the prefix solutions move little in a complete metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

set_option autoImplicit false

noncomputable section
open scoped RealArith
open Set Filter Topology TopologicalSpace Metric

section Local

variable {X Y : Type} [TopologicalSpace X] [MetricSpace Y] [ProperSpace Y]

-- Localized contraction with parameter.

lemma local_fixed {g : X → Y → Y} {a : X} {b : Y} (h : g a b = b)
    (hg : ∀ᶠ z in 𝓝 (a, b, b), ContinuousAt (Function.uncurry g) (z.1, z.2.1) ∧
      dist (g z.1 z.2.1) (g z.1 z.2.2) ≤ dist z.2.1 z.2.2 / 2) :
    ∃ w : X → Y, w a = b ∧ ∀ᶠ x in 𝓝 a, ContinuousAt w x ∧ g x (w x) = w x := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hg
  obtain ⟨r, hr, hV⟩ := nhds_basis_closedBall.mem_iff.mp hV
  let K := closedBall b r
  have hb : b ∈ K := mem_closedBall_self hr.le
  have hg x (hx : x ∈ U) y (hy : y ∈ K) z (hz : z ∈ K) :
      ContinuousAt (Function.uncurry g) (x, y) ∧ dist (g x y) (g x z) ≤ dist y z / 2 :=
    @hUV (x, y, z) ⟨hx, hV (by rw [mem_closedBall, Prod.dist_eq]; exact max_le hy hz)⟩
  have ht : Tendsto (g · b) (𝓝 a) (𝓝 b) := by
    have ht := (hg a (mem_of_mem_nhds hU) b hb b hb).1.tendsto
    simp only [Function.uncurry_apply_pair, h] at ht
    exact ht.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  obtain ⟨S, hS, ho, ha⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hU (ht (closedBall_mem_nhds b (half_pos hr))))
  have hex (x) (hx : x ∈ S) : ∃ y ∈ K, g x y = y := by
    obtain ⟨hu, hd : dist (g x b) b ≤ r / 2⟩ := hS hx
    have hc : ContinuousOn (g x) K := fun y hy =>
      ((hg x hu y hy b hb).1.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    obtain ⟨y, hy, hm⟩ := (isCompact_closedBall b r).exists_isMinOn ⟨b, hb⟩
      (continuous_fst.dist continuous_snd |>.comp_continuousOn (hc.prodMk continuousOn_id))
    refine ⟨y, hy, ?_⟩
    have hgy : g x y ∈ K := (dist_triangle (g x y) (g x b) b).trans
      (by rarith [hd, (hg x hu y hy b hb).2, show dist y b ≤ r from hy])
    have le : dist (g x y) y ≤ dist (g x y) y / 2 :=
      (hm hgy).trans (hg x hu _ hgy y hy).2
    exact dist_le_zero.mp (by rarith [le])
  have : Nonempty Y := ⟨b⟩
  choose! w hw he using hex
  have bound (x) (hx : x ∈ S) (y) (hy : y ∈ K) : dist (w x) y ≤ 2 * dist (g x y) y := by
    have h := (hg x (hS hx).1 _ (hw x hx) _ hy).2
    rw [he x hx] at h
    rarith [h, dist_triangle (w x) (g x y) y]
  refine ⟨w, ?_, ?_⟩
  · apply dist_le_zero.mp
    simpa [h] using bound a ha b hb
  filter_upwards [ho.mem_nhds ha] with x hx
  refine ⟨tendsto_iff_dist_tendsto_zero.mpr ?_, he x hx⟩
  have hc : ContinuousAt (g · (w x)) x :=
    (hg x (hS hx).1 _ (hw x hx) _ hb).1.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((eventually_mem_set.mpr (ho.mem_nhds hx)).mono fun z hz => bound z hz _ (hw x hx))
  simpa [he x hx] using (hc.tendsto.dist (tendsto_const_nhds (x := w x))).const_mul 2

end Local

variable {E : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

section Row

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : E → Y} {B : Submodule ℝ E} {U : Set E}

lemma local_correct (hU : U ∈ 𝓝 0) (hc : ContinuousOn F U)
    (ha : ∀ y, Attain B F 0 y) :
    ∃ (s : Set E) (φ : E × Y → E), s.Finite ∧ φ (0, F 0) = 0 ∧
      ∀ᶠ p in 𝓝 (0, F 0), ContinuousAt φ p ∧ F (φ p) = p.2 ∧
        φ p - p.1 ∈ B ∧ φ p - p.1 ∈ Submodule.span ℝ s := by
  -- Solve in a finite-dimensional slice with increments close to identity:
  -- want F (x + L y) = b, iterate y ↦ b + y - F (x + L y).
  obtain ⟨L, hL, h⟩ := slice_of_span Submodule.span_univ (fun y _ => ha y)
  let q : E × Y := (0, F 0)
  let r := (q, (0 : Y), (0 : Y))
  let g (p : E × Y) (y : Y) := p.2 + y - F (p.1 + L y)
  have hg : ∀ᶠ z in 𝓝 r, ContinuousAt (Function.uncurry g) (z.1, z.2.1) ∧
      dist (g z.1 z.2.1) (g z.1 z.2.2) ≤ dist z.2.1 z.2.2 / 2 := by
    have ht : Tendsto (fun z => (z.1.1 + L z.2.1, z.2.2 - z.2.1)) (𝓝 r) (𝓝 (0, 0)) := by
      have h : Continuous (fun z : (E × Y) × Y × Y => (z.1.1 + L z.2.1, z.2.2 - z.2.1)) := by fun_prop
      simpa only [r, q, L.map_zero, add_zero, sub_self] using h.tendsto r
    filter_upwards [ht.eventually h, ht.fst_nhds.eventually (eventually_eventually_nhds.mpr hU)]
    rintro ⟨⟨x, y⟩, u, v⟩ he hx
    dsimp only at he hx ⊢
    constructor
    · refine (continuousAt_fst.snd.add continuousAt_snd).sub ?_
      exact (hc.continuousAt hx).tendsto.comp
        (continuousAt_fst.fst.add (L.continuous.comp continuous_snd).continuousAt)
    · rw [L.map_sub, add_sub, add_right_comm, add_sub_cancel_right, ← dist_eq_norm_sub v,
          dist_comm v] at he
      unfold g
      rw [dist_eq_norm, show y + u - _ - (y + v - _) = F (x + L v) - F (x + L u) - (v - u) by abel]
      exact he
  obtain ⟨w, hw₀, hw⟩ := local_fixed (by simp only [g, q, add_zero, L.map_zero, sub_self]) hg
  let b := Module.finBasis ℝ Y
  refine ⟨range (fun i => L (b i)), fun p => p.1 + L (w p), finite_range _, ?_, ?_⟩
  · dsimp [q] at hw₀
    simp only [hw₀, L.map_zero, add_zero]
  filter_upwards [hw] with p hp
  rw [add_sub_cancel_left]
  refine ⟨continuousAt_fst.add (L.continuous.continuousAt.comp hp.1), ?_, hL _, ?_⟩
  · have he := sub_eq_iff_eq_add.mp hp.2
    rw [add_comm] at he
    exact (add_left_cancel he).symm
  · rw [← b.sum_repr (w p), map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [L.map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

public lemma image_mem_of_attain (hU : U ∈ 𝓝 0) (hc : ContinuousOn F U)
    (ha : ∀ y, Attain B F 0 y) : F '' U ∈ 𝓝 (F 0) := by
  obtain ⟨_, φ, -, hφ, he⟩ := local_correct hU hc ha
  have ht := he.self_of_nhds.1.tendsto
  rw [hφ] at ht
  have h : Tendsto (fun y : Y => ((0 : E), y)) (𝓝 (F 0)) (𝓝 (0, F 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [h.eventually he, (ht.comp h) hU] with y hy hU
  exact ⟨_, hU, hy.2.1⟩

end Row

variable {ι : Type} {Y : ι → Type}
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

namespace Fusion

abbrev Box (Y : ι → Type) [∀ i, NormedAddCommGroup (Y i)] :=
  ∀ i, closedBall (0 : Y i) 1

/-- Solver so far: given sufficiently small tail input x, correct all rows
to date, leaving higher-index rows unchanged. -/
structure State (e : ι ≃ ℕ) (F : ∀ i, E → Y i) (A : Submodule ℝ E)
    (U : Set E) (n : ℕ) where
  H : E × Box Y → E
  r : ι → ℝ
  pos : ∀ i, 0 < r i
  spec : ∀ᶠ x in 𝓝 0, ∀ p, ContinuousAt H (x, p) ∧ H (x, p) ∈ U ∧
    H (x, p) - x ∈ A ∧
    (∀ i, e i < n → F i (H (x, p)) = F i 0 + r i • (p i).val) ∧
    (∀ i, n ≤ e i → F i (H (x, p)) = F i x)

variable {e : ι ≃ ℕ} {F : ∀ i, E → Y i} {A : Submodule ℝ E} {U : Set E}

lemma state_zero (hU : U ∈ 𝓝 0) : Nonempty (State e F A U 0) := by
  refine ⟨⟨Prod.fst, fun _ => 1, fun _ => zero_lt_one, ?_⟩⟩
  filter_upwards [hU] with x hx
  exact fun p => ⟨continuousAt_fst, hx, by simp, by simp, fun _ _ => rfl⟩

def Can (e : ι ≃ ℕ) (F : ∀ i, E → Y i) (A : Submodule ℝ E) (k : ι) : Prop :=
  ∃ φ : E × Y k → E, φ (0, F k 0) = 0 ∧ ∀ᶠ z in 𝓝 (0, F k 0),
    ContinuousAt φ z ∧ F k (φ z) = z.2 ∧ φ z - z.1 ∈ A ∧
    ∀ i, e k < e i → F i (φ z) = F i z.1

variable [∀ i, FiniteDimensional ℝ (Y i)]

lemma step (k : ι) (hc : Can e F A k) (s : State e F A U (e k))
    {W : Set (E × E)} (hw : IsOpen W) (hd : ∀ p, (s.H (0, p), s.H (0, p)) ∈ W) :
    ∃ t : State e F A U (e k + 1),
      (∀ i, e i < e k → t.r i = s.r i) ∧
      ∀ p, (s.H (0, p), t.H (0, p)) ∈ W := by
  classical
  obtain ⟨φ, hφ, hc⟩ := hc
  have ht := hc.self_of_nhds.1.tendsto
  rw [hφ] at ht
  have hw' : ∀ᶠ x in 𝓝 0, ∀ p ∈ univ, (s.H (0, p), s.H (x, p)) ∈ W := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro p _
    have h := (s.spec.self_of_nhds p).1.tendsto
    exact ((h.comp (tendsto_const_nhds.prodMk_nhds (continuous_snd.tendsto (0, p)))).prodMk_nhds h)
      (hw.mem_nhds (hd p))
  -- Take the new output target close enough: row k correction lands
  -- sufficiently close to zero to apply old solver with small change
  -- (as set by W). Chain them to get the next state.
  obtain ⟨D, hD, V, hV, h⟩ :=
    mem_nhds_prod_iff.mp (hc.and (ht.eventually (s.spec.and hw')))
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.mp hV
  let R := Function.update s.r k r
  have hR i (hi : e i < e k) : R i = s.r i := Function.update_of_ne (ne_of_apply_ne _ hi.ne) ..
  let y (p : Box Y) := F k 0 + r • (p k).val
  have hy p : y p ∈ V := by
    apply hrV
    rw [mem_closedBall, dist_eq_norm, show y p = _ + _ from rfl,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have hn : ‖(p k).val‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using (p k).property
    exact mul_le_of_le_one_right hr.le hn
  let z (a : E × Box Y) := (a.1, y a.2)
  have hz : Continuous z :=
    continuous_fst.prodMk (continuous_const.add (continuous_const.smul
      ((continuous_apply k).comp continuous_snd).subtype_val))
  refine ⟨⟨fun a => s.H (φ (z a), a.2), R, ?_, ?_⟩, hR, ?_⟩
  · intro i
    by_cases hi : i = k <;> simp [R, hi, hr, s.pos]
  · filter_upwards [hD] with x hx
    intro p
    obtain ⟨⟨hcφ, hk, ha, he⟩, hs, -⟩ := @h (z (x, p)) ⟨hx, hy p⟩
    obtain ⟨hcH, hu, ha', hl, hg⟩ := hs p
    refine ⟨hcH.tendsto.comp ((hcφ.comp hz.continuousAt).prodMk continuousAt_snd),
      hu, ?_, ?_, fun i hi => (hg i (le_of_lt hi)).trans (he i hi)⟩
    · simpa only [sub_add_sub_cancel] using A.add_mem ha' ha
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · rw [hR i hi]
      exact hl i hi
    · obtain rfl : i = k := e.injective hi
      dsimp only [R]
      rw [Function.update_self]
      exact (hg _ le_rfl).trans hk
  · exact fun p => (@h (z (0, p)) ⟨mem_of_mem_nhds hD, hy p⟩).2.2 p trivial

-- The abstract limit step. Shadows of all stages land in G, and we can
-- make the next shadow arbitrarily close. Keep the limit in G as well.

lemma chain {X : Type} [MetricSpace X] [CompleteSpace X] {G : Set X} (hg : IsGδ G)
    {S : ℕ → Type} (f : ∀ n, S n → X) (hf : ∀ n s, f n s ∈ G)
    (R : ∀ n, S n → S (n + 1) → Prop) (hz : Nonempty (S 0))
    (hr : ∀ n s, ∀ D ∈ 𝓝 (f n s), ∃ t, R n s t ∧ f _ t ∈ D) :
    ∃ s : ∀ n, S n, (∀ n, R n (s n) (s (n + 1))) ∧
      ∃ x ∈ G, Tendsto (fun n => f n (s n)) atTop (𝓝 x) := by
  obtain ⟨g, ho, rfl⟩ := hg.eq_iInter_nat
  let T (n) := {p : S n × Set X // p.2 ∈ 𝓝 (f n p.1) ∧ IsClosed p.2}
  have next (n) (s : T n) : ∃ t : T (n + 1), R n s.val.1 t.val.1 ∧
      t.val.2 ⊆ s.val.2 ∩ g n ∧
      dist (f n s.val.1) (f _ t.val.1) ≤ 1 * (1 / 2) ^ n := by
    obtain ⟨D, hD, hDc, hDs⟩ := exists_mem_nhds_isClosed_subset
      (inter_mem s.property.1 ((ho n).mem_nhds (mem_iInter.mp (hf _ _) n)))
    obtain ⟨t, ht, hDt, hd⟩ := hr _ _ _ (inter_mem (eventually_eventually_nhds.mpr hD)
      (closedBall_mem_nhds _ (by positivity : (0 : ℝ) < 1 * (1 / 2) ^ n)))
    exact ⟨⟨(t, D), hDt, hDc⟩, ht, hDs, by rw [dist_comm]; exact hd⟩
  choose step hs using next
  obtain ⟨s₀⟩ := hz
  let s : ∀ n, T n := Nat.rec ⟨(s₀, univ), univ_mem, isClosed_univ⟩ step
  have anti : Antitone (fun n => (s n).val.2) :=
    antitone_nat_of_succ_le fun n => (hs _ (s n)).2.1.trans inter_subset_left
  have hc : CauchySeq (fun n => f n (s n).val.1) :=
    cauchySeq_of_le_geometric (1 / 2) 1 (by rarith) fun n => (hs n (s n)).2.2
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨fun n => (s n).val.1, fun n => (hs n (s n)).1, x, mem_iInter.mpr fun n => ?_, hx⟩
  suffices x ∈ (s (n + 1)).val.2 from ((hs n (s n)).2.1 this).2
  exact (s (n + 1)).property.2.mem_of_tendsto hx ((eventually_ge_atTop (n + 1)).mono
    fun m hm => anti hm (mem_of_mem_nhds (s m).property.1))

lemma solve [IsCompletelyMetrizableSpace E]
    (hU : IsOpen U) (h0 : 0 ∈ U) (hc : ∀ i, ContinuousOn (F i) U)
    (hk : ∀ i, Can e F A i)
    {G : Set E} (hg : IsGδ G) (ha : U ∩ A ⊆ G) :
    ∃ (r : ι → ℝ) (s : Box Y → E),
      (∀ i, 0 < r i) ∧ Continuous s ∧
      ∀ p, s p ∈ U ∩ G ∧ ∀ i, F i (s p) = F i 0 + r i • (p i).val := by
  let := upgradeIsCompletelyMetrizable E
  let f n (s : State e F A U n) : C(Box Y, E) := ⟨fun p => s.H (0, p),
    continuous_iff_continuousAt.mpr fun p =>
      (s.spec.self_of_nhds p).1.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)⟩
  let R n (s : State e F A U n) (t : State e F A U (n + 1)) :=
    ∀ i, e i < n → t.r i = s.r i
  -- Apply chain in the space of continuous maps; the condition
  -- of landing in G (for every parameter) is again Gδ there.
  let Z := {g : C(Box Y, E) | MapsTo g univ (U ∩ G)}
  have hz : IsGδ Z := by
    obtain ⟨v, ho, hv⟩ := (hU.isGδ.inter hg).eq_iInter_nat
    apply isGδ_iff_eq_iInter_nat.mpr
    refine ⟨_, fun n => ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (ho n), ?_⟩
    ext
    simp only [Z, hv, mem_ofPred, mem_iInter, mapsTo_iInter]
  have hf n s : f n s ∈ Z := by
    intro p _
    obtain ⟨-, hu, h, -⟩ := s.spec.self_of_nhds p
    rw [sub_zero] at h
    exact ⟨hu, ha ⟨hu, h⟩⟩
  have hr n s : ∀ D ∈ 𝓝 (f n s), ∃ t, R n s t ∧ f _ t ∈ D := by
    obtain ⟨k, rfl⟩ := e.surjective n
    intro D hD
    obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.mem_iff.mp hD
    have hw : IsOpen {z : E × E | dist z.1 z.2 < ε} :=
      isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
    obtain ⟨t, ht, hd⟩ := step k (hk k) s hw (fun _ => by simpa only [mem_ofPred, dist_self])
    refine ⟨t, ht, h ?_⟩
    rw [mem_closedBall, dist_comm]
    exact (ContinuousMap.dist_le hε.le).mpr fun p => le_of_lt (hd p)
  obtain ⟨s, hs, g, hg, ht⟩ := chain hz f hf R (state_zero (hU.mem_nhds h0)) hr
  let r i := (s (e i + 1)).r i
  refine ⟨r, g, fun i => (s _).pos i, g.continuous, fun p =>
    ⟨hg (mem_univ p), fun i => ?_⟩⟩
  have he (n) (hn : e i + 1 ≤ n) : (s n).r i = r i := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hs n i hn).trans ih
  have hc' := (hc i).continuousAt (hU.mem_nhds (hg (mem_univ p)).1)
  apply tendsto_nhds_unique (hc'.tendsto.comp (ht.eval tendsto_const_nhds))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (e i)] with n hn
  rw [← he n hn]
  exact (((s n).spec.self_of_nhds p).2.2.2.1 i hn).symm

end Fusion

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [IsCompletelyMetrizableSpace E]

/-- Triangular prescription with optional Gδ constraint. Row order given by
`e`. A row is attained in `B i`, and changes there don't affect later rows
(all at the germ level, uniformly over later rows). Then a continuous section
on a product of balls exists.

Moreover there is an algebraically countable-dimensional subspace such that,
given any Gδ containing that subspace intersected with the domain,
we can choose the section landing in the Gδ. -/
public theorem fusionG [∀ i, FiniteDimensional ℝ (Y i)]
    (e : ι ≃ ℕ) {F : ∀ i, E → Y i} {U : Set E}
    (hU : U ∈ 𝓝 0) (hc : ∀ i, ContinuousOn (F i) U)
    (B : ι → Submodule ℝ E) (ha : ∀ i y, Attain (B i) (F i) 0 y)
    (ht : ∀ i, ∀ᶠ p : E × E in 𝓝 (0, 0),
      p.2 - p.1 ∈ B i → ∀ j, e i < e j → F j p.2 = F j p.1) :
    ∃ v : Set E, v.Countable ∧ ∀ G : Set E, IsGδ G → U ∩ Submodule.span ℝ v ⊆ G →
      ∃ (r : ι → ℝ) (s : (∀ i, closedBall (F i 0) (r i)) → E),
        (∀ i, 0 < r i) ∧ Continuous s ∧ ∀ p, s p ∈ U ∩ G ∧ ∀ i, F i (s p) = (p i).val := by
  choose w φ hw h₀ h using fun i => local_correct hU (hc i) (ha i)
  have := e.injective.countable
  let v := ⋃ i, w i
  refine ⟨v, countable_iUnion (fun i => (hw i).countable), fun G hg hv => ?_⟩
  have hk i : Fusion.Can e F (Submodule.span ℝ v) i := by
    refine ⟨φ i, h₀ i, ?_⟩
    have hd := (h i).self_of_nhds.1.tendsto
    rw [h₀] at hd
    filter_upwards [h i, (continuousAt_fst.tendsto.prodMk_nhds hd).eventually (ht i)]
    rintro z ⟨hc, he, hb, hw⟩ ht
    exact ⟨hc, he, Submodule.span_mono (subset_iUnion w i) hw, ht hb⟩
  obtain ⟨r, s, hr, hs, h⟩ := Fusion.solve isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
    (fun i => (hc i).mono interior_subset) hk hg
    (fun _ hx => hv ⟨interior_subset hx.1, hx.2⟩)
  let N (p : ∀ i, closedBall (F i 0) (r i)) : Fusion.Box Y := fun i =>
    ⟨(r i)⁻¹ • ((p i).val - F i 0), by
      rw [mem_closedBall, dist_zero_right, norm_smul, ← dist_eq_norm_sub,
        Real.norm_of_nonneg (inv_nonneg.mpr (hr i).le), inv_mul_le_iff₀ (hr i), mul_one]
      exact (p i).property⟩
  have hN : Continuous N := continuous_pi fun i => (continuous_const.smul
    ((continuous_apply i).subtype_val.sub continuous_const)).subtype_mk _
  refine ⟨r, s ∘ N, hr, hs.comp hN, fun p => ?_⟩
  obtain ⟨⟨hu, hg⟩, he⟩ := h (N p)
  refine ⟨⟨interior_subset hu, hg⟩, fun i => (he i).trans ?_⟩
  dsimp only [N]
  rw [smul_inv_smul₀ (hr i).ne', add_sub_cancel]

/-- Triangular prescription. -/
public theorem fusion {Y : ℕ → Type}
    [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
    [∀ n, FiniteDimensional ℝ (Y n)]
    {F : ∀ n, E → Y n} {U : Set E}
    (hU : U ∈ 𝓝 0) (hc : ∀ n, ContinuousOn (F n) U)
    (B : ℕ → Submodule ℝ E) (ha : ∀ n y, Attain (B n) (F n) 0 y)
    (ht : ∀ n, ∀ᶠ p : E × E in 𝓝 (0, 0), p.2 - p.1 ∈ B n → ∀ j > n, F j p.2 = F j p.1) :
    ∃ (r : ℕ → ℝ) (s : (∀ n, closedBall (F n 0) (r n)) → E),
      (∀ n, 0 < r n) ∧ Continuous s ∧ ∀ p, s p ∈ U ∧ ∀ n, F n (s p) = (p n).val := by
  obtain ⟨v, -, h⟩ := fusionG (Equiv.refl ℕ) hU hc B ha ht
  simpa only [inter_univ] using h univ isOpen_univ.isGδ (subset_univ _)

/-- Order rows by decreasing weight (e.g., time of measurement). -/
public lemma row_order [Infinite ι] {α : Type} [LinearOrder α] {w : ι → α}
    (hw : Function.Injective w)
    (hf : ∀ i, Set.Finite {j | w i ≤ w j}) :
    ∃ e : ι ≃ ℕ, ∀ i j, e i < e j → w j < w i := by
  let r i := Set.ncard {j | w i ≤ w j}
  have hr {i j} (h : w i < w j) : r j < r i := ncard_lt_ncard
    ⟨fun _ hk => h.le.trans hk, fun h' => h.not_ge (@h' i (le_refl (w i)))⟩ (hf _)
  have hi : Function.Injective r := by
    intro i j hij
    apply hw
    exact le_antisymm (le_of_not_gt fun h => (hr h).ne hij)
      (le_of_not_gt fun h => (hr h).ne hij.symm)
  have := (infinite_range_of_injective hi).to_subtype
  let g := (Nat.Subtype.orderIsoOfNat (range r)).symm
  refine ⟨(Equiv.ofInjective r hi).trans g.toEquiv, fun i j h => ?_⟩
  have hij : r i < r j := (g.lt_iff_lt (x := ⟨r i, mem_range_self i⟩)
    (y := ⟨r j, mem_range_self j⟩)).mp h
  exact lt_of_le_of_ne (le_of_not_gt fun h => hij.not_gt (hr h))
    (fun h => hij.ne (congrArg r (hw h).symm))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
