module

public import OAI.NumberTheory.Langlands.RankedDegree
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Optimization on ranked lattices via stable filters

Sup/inf stability of a filter is preserved under focusing at near-maximal
values of a supermodular function. Focusing on rank forces the resulting
filter to be Cauchy, so we get cluster points even in the absence of compactness.

This packages and slightly generalizes the optimizer arguments used in
P1 ambient and P5 projection.
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands

open Filter Topology

variable {L : Type*} [Lattice L]

/-- A filter stable under pairwise joins and meets. -/
structure LatticeStable (p : Filter L) : Prop where
  sup : Tendsto (fun x : L × L => x.1 ⊔ x.2) (p ×ˢ p) p
  inf : Tendsto (fun x : L × L => x.1 ⊓ x.2) (p ×ˢ p) p

namespace LatticeStable

variable {p : Filter L}

theorem top : LatticeStable (⊤ : Filter L) := ⟨tendsto_top, tendsto_top⟩

/-- Focus a stable filter where a supermodular objective approaches an asymptotic upper
bound `v`. If both factors are near optimal, their join and meet are also near optimal. -/
theorem focus (hp : LatticeStable p) {f : L → EReal} (hf : Supermodular f)
    {v : EReal} (hv : limsup f p ≤ v) (hv' : v ≠ ⊤) :
    LatticeStable (p ⊓ comap f (𝓝 v)) := by
  let q := p ⊓ comap f (𝓝 v)
  have hq : Tendsto f q (𝓝 v) := tendsto_comap.mono_left inf_le_right
  have hs : Tendsto (fun x : L × L => f x.1 + f x.2) (q ×ˢ q) (𝓝 (v+v)) :=
    Tendsto.comp (EReal.continuousAt_add (p := (v,v)) (.inl hv') (.inr hv'))
      ((hq.comp tendsto_fst).prodMk_nhds (hq.comp tendsto_snd))
  suffices ∀ g h : L × L → L, Tendsto g (p ×ˢ p) p → Tendsto h (p ×ˢ p) p →
      (∀ x, f x.1 + f x.2 ≤ f (g x) + f (h x)) → Tendsto g (q ×ˢ q) q by
    exact ⟨this _ _ hp.sup hp.inf (fun _ => hf ..),
      this _ _ hp.inf hp.sup (fun x => (hf x.1 x.2).trans_eq (add_comm ..))⟩
  intro g h hg hh hgh
  have hl : q ×ˢ q ≤ p ×ˢ p := prod_mono inf_le_left inf_le_left
  refine tendsto_inf.mpr ⟨hg.mono_left hl, tendsto_comap_iff.mpr ?_⟩
  refine tendsto_order.2 ⟨?_, fun _ hy =>
    (hg.mono_left hl).eventually (eventually_lt_of_limsup_lt (hv.trans_lt hy))⟩
  intro y hy
  -- Choose c > v with y+c < v+v.
  obtain ⟨b, hyb, hb⟩ := EReal.exists_between_coe_real hy
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, v = ↑a :=
    ⟨_, (EReal.coe_toReal hv' (bot_le.trans_lt hy).ne').symm⟩
  obtain ⟨c, hc, hc'⟩ := exists_between (show a < a+a-b by
    rw [lt_sub_iff_add_lt]
    exact add_lt_add_right (EReal.coe_lt_coe_iff.mp hb) _)
  have H : (b : EReal) + c < ↑a + (a : EReal) := by
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff, add_comm]
    exact (lt_sub_iff_add_lt).mp hc'
  filter_upwards [hs.eventually (lt_mem_nhds H),
    (hh.mono_left hl).eventually (eventually_lt_of_limsup_lt
      (hv.trans_lt (EReal.coe_lt_coe_iff.mpr hc)))] with x hx hx'
  exact lt_of_not_ge fun H => hx.not_ge ((hgh x).trans (add_le_add (H.trans hyb.le) hx'.le))

omit [Lattice L] in
theorem neBot_focus [p.NeBot] (f : L → EReal) :
    (p ⊓ comap f (𝓝 (limsup f p))).NeBot := by
  rw [neBot_inf_comap_iff_map, inf_comm]
  exact MapClusterPt.limsup

variable [Ranked L] [MetricSpace L] [RankMetric L]

theorem sup_cluster (hp : LatticeStable p) {x y} (hx : ClusterPt x p) (hy : ClusterPt y p) :
    ClusterPt (x ⊔ y) p := by
  have hz : ClusterPt (x, y) (p ×ˢ p) := by
    have := hx.neBot
    have := hy.neBot
    rw [ClusterPt, nhds_prod_eq, prod_inf_prod]
    infer_instance
  exact hz.map lipschitz_rk_sup.continuous.continuousAt hp.sup

theorem cauchy (hp : LatticeStable p) [p.NeBot] {r : ℝ} (h : Tendsto rk p (𝓝 r)) :
    Cauchy p := by
  have h' : Tendsto (fun x : L × L => dist x.1 x.2) (p ×ˢ p) (𝓝 0) := by
    simpa only [dist_eq_rdist, rdist_eq, Function.comp_apply, sub_self] using
      (h.comp hp.sup).sub (h.comp hp.inf)
  refine ⟨inferInstance, Metric.uniformity_basis_dist.ge_iff.mpr fun ε hε => ?_⟩
  exact h' (Iio_mem_nhds hε)

open scoped RankMetric

variable [BoundedOrder L] [RankCC L]

/-- Existence of an extremal cluster point. No compactness assumption. -/
theorem exists_greatest_cluster (hp : LatticeStable p) [p.NeBot] :
    ∃ x, IsGreatest {x | ClusterPt x p} x := by
  let f : L → EReal := fun x => rk x
  have hcf : Continuous f := continuous_coe_real_ereal.comp continuous_rk
  have hm : Monotone f := fun _ _ h => EReal.coe_le_coe_iff.mpr (rk_mono h)
  have hf : Supermodular f := by
    intro x y
    simp only [f, ← EReal.coe_add, rk_sup_add_rk_inf, le_refl]
  let v := limsup f p
  have hup : v ≠ ⊤ :=
    ne_top_of_le_ne_top (b := f ⊤) (EReal.coe_ne_top _)
      (limsup_le_of_le (h := .of_forall fun _ => hm le_top))
  have hlo : v ≠ ⊥ := by
    have : f ⊥ ≤ v := by
      rw [← limsup_const (f := p) (f ⊥)]
      exact limsup_le_limsup (.of_forall fun _ => hm bot_le)
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) this
  let q := p ⊓ comap f (𝓝 v)
  have hs : LatticeStable q := hp.focus hf le_rfl hup
  have : q.NeBot := neBot_focus _
  have ht : Tendsto f q (𝓝 v) := tendsto_comap.mono_left inf_le_right
  have hc : Cauchy q := by
    apply hs.cauchy (r := v.toReal)
    rw [← EReal.tendsto_coe, EReal.coe_toReal hup hlo]
    exact ht
  obtain ⟨x, hx⟩ := CompleteSpace.complete hc
  have hfx : f x = v := tendsto_nhds_unique ((hcf.tendsto x).mono_left hx) ht
  have hx' : ClusterPt x p := NeBot.mono this (le_inf hx inf_le_left)
  refine ⟨x, hx', fun y hy => ?_⟩
  have hy' := hp.sup_cluster hx' hy
  have hxy : f (x ⊔ y) ≤ f x := by
    rw [hfx]
    exact (hcf.continuousAt.mapClusterPt hy').le_limsup
  exact le_sup_right.trans_eq
    (eq_of_le_of_rk_ge le_sup_left (EReal.coe_le_coe_iff.mp hxy)).symm

theorem exists_least_cluster (hp : LatticeStable p) [p.NeBot] :
    ∃ x, IsLeast {x | ClusterPt x p} x :=
  @exists_greatest_cluster Lᵒᵈ _ p _ _ _ _ _ ⟨hp.inf, hp.sup⟩ ‹p.NeBot›

end LatticeStable

/-- USC evaluation inequality at a cluster point of a focused filter. -/
theorem le_eval_of_cluster {X : Type*} [TopologicalSpace X] {p : Filter X}
    {f : X → EReal} {x : X} (hx : ClusterPt x p)
    (hu : UpperSemicontinuousAt f x) {v : EReal} (ht : Tendsto f p (𝓝 v)) : v ≤ f x := by
  have := hx.neBot
  have h : limsup f (𝓝 x ⊓ p) ≤ f x :=
    le_trans (limsup_le_limsup_of_le inf_le_left) hu.limsup_le
  rwa [(ht.mono_left inf_le_right).limsup_eq] at h

namespace LatticeStable

variable {p : Filter L} [Ranked L] [MetricSpace L] [RankMetric L] [BoundedOrder L] [RankCC L]

theorem exists_cluster_limsup_le (hp : LatticeStable p) [p.NeBot] {f : L → EReal}
    (hf : Supermodular f) (hu : UpperSemicontinuous f) (hb : limsup f p ≠ ⊤) :
    ∃ x, ClusterPt x p ∧ limsup f p ≤ f x := by
  have := neBot_focus (p := p) f
  obtain ⟨x, hx, -⟩ := (hp.focus hf le_rfl hb).exists_greatest_cluster
  exact ⟨x, hx.of_inf_left, le_eval_of_cluster hx (hu x) (tendsto_comap.mono_left inf_le_right)⟩

end LatticeStable

end OAI.Combinatorics.Langlands
