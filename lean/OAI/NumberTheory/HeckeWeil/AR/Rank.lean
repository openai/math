module

public import OAI.NumberTheory.HeckeWeil.AR.Gap
public import OAI.NumberTheory.HeckeWeil.AR.SortMetric

/-!
# Metric completeness and rank lattices

Analysis on `RankLat` via `SortMetric` — in particular the constructor
`RankLat.of` from metric completeness, and sup/inf convergence instances.
Also more generally the `ContinuousLen` property and continuity API.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter
open scoped Topology

section

class ContinuousLen (L : Type*) [TopologicalSpace L] [Len L] : Prop where
  continuous_len : Continuous (len : L → ℝ)

export ContinuousLen (continuous_len)
attribute [fun_prop] ContinuousLen.continuous_len

variable {L : Type*} [TopologicalSpace L]

section
variable [Len L] [ContinuousLen L]

lemma _root_.Filter.Tendsto.len {ι : Type*} {l : Filter ι}
    {f : ι → L} {a : L}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => len (f i)) l (𝓝 (len a)) :=
  (continuous_len.tendsto _).comp hf

@[fun_prop] lemma _root_.Continuous.len {ι : Type*} [TopologicalSpace ι]
    {f : ι → L}
    (hf : Continuous f) :
    Continuous (fun i => len (f i)) :=
  continuous_len.comp hf

end

variable [ValLat L] [ContinuousLen L] [ContinuousInf L]

@[fun_prop] lemma continuous_gap : Continuous (fun p : L × L => gap p.1 p.2) :=
  continuous_fst.len.sub (continuous_fst.inf continuous_snd).len

lemma _root_.Filter.Tendsto.gap {ι : Type*} {l : Filter ι}
    {f : ι → L} {g : ι → L} {a : L} {b : L}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => gap (f i) (g i)) l (𝓝 (gap a b)) :=
  (continuous_gap.tendsto _).comp (hf.prodMk_nhds hg)

@[fun_prop] lemma _root_.Continuous.gap {ι : Type*} [TopologicalSpace ι]
    {f : ι → L} {g : ι → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => gap (f i) (g i)) :=
  continuous_gap.comp (hf.prodMk hg)

@[fun_prop] lemma continuous_d1 : Continuous (fun p : L × L => d1 p.1 p.2) :=
  continuous_gap.add (continuous_snd.gap continuous_fst)

lemma _root_.Filter.Tendsto.d1 {ι : Type*} {l : Filter ι}
    {f : ι → L} {g : ι → L} {a : L} {b : L}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => d1 (f i) (g i)) l (𝓝 (d1 a b)) :=
  (continuous_d1.tendsto _).comp (hf.prodMk_nhds hg)

@[fun_prop] lemma _root_.Continuous.d1 {ι : Type*} [TopologicalSpace ι]
    {f : ι → L} {g : ι → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => d1 (f i) (g i)) :=
  continuous_d1.comp (hf.prodMk hg)

end

section
variable (L : Type*) [ValLat L]

/-- If no metric is given we can use d1. -/
abbrev rankMetric [Strict L] : MetricSpace L where
  dist := d1
  dist_self := d1_self
  dist_comm := d1_comm
  dist_triangle := d1_triangle
  eq_of_dist_eq_zero := d1_eq_zero.mp

variable [MetricSpace L]

lemma rankSortMetric (h : ∀ x y : L, dist x y = d1 x y) : SortMetric L where
  dist_sq_chain {x y z} hx hy := by
    have htri : dist x z = dist x y + dist y z := by
      rw [h, h, h, d1_of_le (hx.trans hy), d1_of_le hx, d1_of_le hy]
      ring
    rw [htri]
    nlinarith [mul_nonneg (dist_nonneg (x := x) (y := y)) (dist_nonneg (x := y) (y := z))]
  dist_inf_right_le x y z := by simpa only [h] using d1_inf_right_le x y z
  dist_sup_right_le x y z := by simpa only [h] using d1_sup_right_le x y z

/-- Constructor. -/
abbrev RankLat.of [BoundedOrder L] [CompleteSpace L] (bot : len (⊥ : L) = 0)
    (h : ∀ x y : L, dist x y = d1 x y) : RankLat L where
  toCompleteLattice := letI := rankSortMetric L h; SortMetric.complete
  len_mono := AR.len_mono
  len_val := AR.len_val
  toMetricSpace := inferInstance
  len_bot := bot
  dist_eq_d1 := h
  strict := ⟨fun {x y} hxy => by
    rw [← sub_pos, ← d1_of_le hxy.le, ← h]
    exact dist_pos.mpr hxy.ne⟩
  complete := inferInstance

end

variable {L : Type*} [RankLat L]

instance : SortMetric L := rankSortMetric L dist_eq_d1
instance : TopologicalLattice L := SortMetric.topo
instance : OrderClosedTopology L := SortMetric.closed
instance : SupConvergenceClass L := SortMetric.supConvergence
instance : InfConvergenceClass L := SortMetric.infConvergence

lemma rankLen_lipschitz : LipschitzWith 1 (len : L → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_eq_d1, Real.dist_eq] using abs_sub_le_d1 x y

instance : ContinuousLen L := ⟨rankLen_lipschitz.continuous⟩

@[simp] lemma len_bot_eq : len (⊥ : L) = 0 := len_bot (L := L)

@[simp] lemma len_top : len (⊤ : L) = total L := rfl

lemma len_nonneg (x : L) : 0 ≤ len x := (len_bot (L := L)) ▸ len_mono (bot_le (a := x))

lemma len_le_total (x : L) : len x ≤ total L := len_mono le_top

lemma total_nonneg (L : Type*) [RankLat L] : 0 ≤ total L := len_nonneg _

lemma dist_le_total (x y : L) : dist x y ≤ total L := by
  rw [dist_eq_d1, d1_eq_sub]
  exact (sub_le_self _ (len_nonneg _)).trans (len_le_total _)

lemma len_eq_zero {x : L} : len x = 0 ↔ x = ⊥ := by
  rw [← len_bot (L := L)]
  exact ⟨fun h => (eq_of_len_eq bot_le h.symm).symm, congrArg _⟩

lemma len_eq_total {x : L} : len x = total L ↔ x = ⊤ :=
  ⟨fun h => eq_of_len_eq le_top h, congrArg _⟩

@[simp] lemma dist_bot (x : L) : dist x ⊥ = len x := by
  rw [dist_eq_d1, d1_of_ge bot_le, len_bot, sub_zero]

@[simp] lemma dist_top (x : L) : dist x ⊤ = total L - len x := by
  rw [dist_eq_d1, d1_of_le le_top, len_top]

lemma dist_rank_of_le {x y : L} (h : x ≤ y) : dist x y = len y - len x := by
  rw [dist_eq_d1, d1_of_le h]

end OAI.NumberTheory.HeckeWeil.AR
