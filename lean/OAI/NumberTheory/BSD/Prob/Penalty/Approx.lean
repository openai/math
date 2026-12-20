module
public import OAI.NumberTheory.BSD.Prob.Penalty.OK
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

public section
set_option autoImplicit false

open Filter Topology Set OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

namespace Penalty

variable {L : Type*} [PseudoMetricSpace L]

theorem seq_closure {p : Penalty L} {s : Set L} (hp : ∀ x ∈ p, x ∈ closure s) :
    ∃ f : ℕ → L → L, (∀ n, ∀ x ∈ p.push (f n), x ∈ s) ∧
      ∀ x ∈ p, Tendsto (fun n => f n x) atTop (𝓝 x) := by
  classical
  have h (x : L) : ∃ g : ℕ → L, (x ∈ p → ∀ n, g n ∈ s) ∧ Tendsto g atTop (𝓝 x) := by
    by_cases hx : x ∈ p
    · obtain ⟨g, h, hg⟩ := mem_closure_iff_seq_limit.mp (hp x hx)
      exact ⟨g, fun _ => h, hg⟩
    · exact ⟨_, fun hx' => (hx hx').elim, tendsto_const_nhds⟩
  choose g hg ht using h
  refine ⟨fun n x => g x n, fun n x hx => ?_, fun x _ => ht x⟩
  obtain ⟨x,hxp,rfl⟩ := (mem_push ..).mp hx
  exact hg x hxp n

theorem tendsto_sum_dist {α ι : Type*} {l : Filter ι} {p : Penalty α}
    {f : ι → α → L} {g : α → L}
    (hf : ∀ x ∈ p, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun i => p.sum (fun x => dist (f i x) (g x))) l (𝓝 0) := by
  simpa only [Penalty.sum_const, mul_zero] using
    p.tendsto_sum (f := fun i x => dist (f i x) (g x)) (g := fun _ => 0)
      (fun x hx => tendsto_iff_dist_tendsto_zero.mp (hf x hx))

theorem approx {p : Penalty L} {s : Set L} (hp : ∀ x ∈ p, x ∈ closure s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : L → L, (∀ x ∈ p.push f, x ∈ s) ∧ p.sum (fun x => dist (f x) x) < ε := by
  obtain ⟨f,hf,ht⟩ := seq_closure hp
  obtain ⟨n,hn⟩ := ((tendsto_sum_dist ht).eventually (gt_mem_nhds hε)).exists
  exact ⟨_, hf n, hn⟩

end Penalty

namespace PressureAx

variable {L : Type*} [RankLat L] {α ι : Type*} {l : Filter ι}
variable {W : ℝ → Penalty L → ℝ}

theorem dist_push_le (h : PressureAx len W) (t : ℝ) (p : Penalty α) (f g : α → L) :
    dist (W t (p.push f)) (W t (p.push g)) ≤ p.sum (fun x => dist (f x) (g x)) := by
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · refine (h.move_push t p f g).trans (p.sum_mono (fun x _ => ?_))
    rw [dist_eq_d1]
    exact gap_le_d1 _ _
  · refine (h.move_push t p g f).trans (p.sum_mono (fun x _ => ?_))
    rw [dist_comm, dist_eq_d1]
    exact gap_le_d1 _ _

theorem tendsto_push (h : PressureAx len W) (t : ℝ) (p : Penalty α)
    {f : ι → α → L} {g : α → L} (hf : ∀ x ∈ p, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun i => W t (p.push (f i))) l (𝓝 (W t (p.push g))) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => h.dist_push_le t p _ _) (Penalty.tendsto_sum_dist hf))

theorem tendsto_push_id (h : PressureAx len W) (t : ℝ) (p : Penalty L)
    {f : ι → L → L} (hf : ∀ x ∈ p, Tendsto (fun i => f i x) l (𝓝 x)) :
    Tendsto (fun i => W t (p.push (f i))) l (𝓝 (W t p)) := by
  simpa only [Penalty.push_id] using h.tendsto_push t p (g := id) hf

theorem eq_closure (h : PressureAx len W) {V : ℝ → Penalty L → ℝ} (h' : PressureAx len V)
    {s : Set L} (t : ℝ)
    (he : ∀ p, (∀ x ∈ p, x ∈ s) → W t p = V t p)
    (p : Penalty L) (hp : ∀ x ∈ p, x ∈ closure s) :
    W t p = V t p := by
  obtain ⟨_, hs, ht⟩ := Penalty.seq_closure hp
  exact tendsto_nhds_unique (h.tendsto_push_id t p ht)
    ((h'.tendsto_push_id t p ht).congr (fun n => (he _ (hs n)).symm))

/-- Continuity in parameters extends to penalties on the closure. -/
theorem continuous_closure {X : Type*} [TopologicalSpace X]
    {W : X → ℝ → Penalty L → ℝ} {t : X → ℝ} {s : Set L}
    (h : ∀ x, PressureAx len (W x))
    (hc : ∀ p, (∀ a ∈ p, a ∈ s) → Continuous (fun x => W x (t x) p))
    (p : Penalty L) (hp : ∀ a ∈ p, a ∈ closure s) :
    Continuous (fun x => W x (t x) p) := by
  obtain ⟨f, hs, ht⟩ := Penalty.seq_closure hp
  apply TendstoUniformly.continuous
    (p := atTop) (F := fun n x => W x (t x) (p.push (f n)))
  · refine Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)
    filter_upwards [(Penalty.tendsto_sum_dist ht).eventually (gt_mem_nhds hε)]
      with n hn x
    rw [dist_comm]
    simpa using ((h x).dist_push_le (t x) p (f n) id).trans_lt hn
  · exact (Eventually.of_forall fun n => hc _ (hs n)).frequently

end PressureAx

end OAI.NumberTheory.BSD
