module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.RankLimit.RelaxExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular

/-!
# Stable families of cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {A : ∀ i, (R i).Bundle}

/-- Approximate upper supports to d, with slope bound uniform along a large set.

A quantitative formulation of "no lost degree" on a representative of
a limiting rational cut. We can define this before even giving the data
for a limit; it makes sense including for principal ultrafilters. -/
def Stable (U : UFrame I) (A : ∀ i, (R i).Bundle) (X : ∀ i, (A i).Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, ∀ᶠ i in U.f, ∀ Y,
    (A i).d Y ≤ (A i).d (X i) + (ε + t * dist (X i) Y : ℝ)

variable {M : Type} [Lattice M] [BoundedOrder M] [Ranked M] [MetricSpace M] [RankMetric M]
  {T : RankLimit U (fun i => (A i).Cut) 1 M} {d : M → EReal}

private theorem usc_price {E : Type} [MetricSpace E] {d : E → EReal}
    (hb : ∃ c : ℝ, ∀ y, d y ≤ c) (hu : UpperSemicontinuous d)
    (x : E) (hx : d x ≠ ⊥) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, ∀ y, d y < d x + (ε + t * dist x y : ℝ) := by
  obtain ⟨c, hc⟩ := hb
  obtain ⟨a, ha⟩ : ∃ a : ℝ, d x = a :=
    ⟨_, (EReal.coe_toReal ((hc x).trans_lt (EReal.coe_lt_top _)).ne hx).symm⟩
  have hac : a ≤ c := EReal.coe_le_coe_iff.mp (ha ▸ hc x)
  have he' : d x < (a + ε : ℝ) := ha.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  obtain ⟨δ, hδ, hv⟩ := Metric.eventually_nhds_iff.mp (hu x _ he')
  refine ⟨(c - a) / δ, fun y => ?_⟩
  have ht : 0 ≤ (c - a) / δ := div_nonneg (by linarith) hδ.le
  rw [ha, ← EReal.coe_add, dist_comm]
  by_cases hy : dist y x < δ
  · exact (hv hy).trans_le (EReal.coe_le_coe_iff.mpr
      (by linarith [mul_nonneg ht (dist_nonneg (x := y) (y := x))]))
  refine (hc y).trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
  have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hy) ht
  rw [div_mul_cancel₀ _ hδ.ne'] at hh
  linarith

/-- Under relaxation, stability is equivalent to attaining a finite maximum. -/
theorem stable_iff_gets (h : T.Relaxes (fun i => (A i).d) d)
    (hb : ∃ c : ℝ, ∀ y, d y ≤ c) (hu : UpperSemicontinuous d)
    (X : ∀ i, (A i).Cut) :
    Stable U A X ↔ T.Gets (fun i => (A i).d) d X (T X) := by
  let v := T.val (fun i => (A i).d)
  have lim (Y) : Tendsto (fun i => (A i).d (Y i)) U.f (𝓝 (v Y)) := by
    simpa using T.tendsto_val (fun i => (A i).d) Y
  have lim' (Y) (ε t : ℝ) :
      Tendsto (fun i => (A i).d (X i) + (ε + t * dist (X i) (Y i) : ℝ)) U.f
        (𝓝 (v X + (ε + t * dist (T X) (T Y) : ℝ))) := by
    have ld : Tendsto (fun i => dist (X i) (Y i)) U.f (𝓝 (dist (T X) (T Y))) := by
      simpa [dist_eq_rdist] using T.tendsto_rdist X Y
    exact Tendsto.comp (EReal.continuousAt_add
        (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
      ((lim X).prodMk_nhds (EReal.tendsto_coe.mpr (tendsto_const_nhds.add (ld.const_mul _))))
  constructor
  · intro hx
    have step (Y) (ε : ℝ) (he : 0 < ε) :
        ∃ t, v Y ≤ v X + (ε + t * dist (T X) (T Y) : ℝ) := by
      obtain ⟨t, hh⟩ := hx ε he
      exact ⟨_, le_of_tendsto_of_tendsto (lim Y) (lim' Y ε t) (hh.mono fun _ hi => hi _)⟩
    have vz : v ⊥ = 0 := tendsto_nhds_unique (lim ⊥)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (A i).d_bot.symm))
    have hs : ⊥ < v X := by
      obtain ⟨t, hh⟩ := step ⊥ 1 one_pos
      rw [vz] at hh
      exact bot_lt_iff_ne_bot.mpr (fun e => by simp [e] at hh)
    have hn := hs.trans_le (h.le X)
    refine ⟨rfl, hn.ne', (h.le X).antisymm ?_⟩
    obtain ⟨Y, hy⟩ := h.exists_gets hn.ne'
    have lv : Tendsto (fun ε : ℝ => v X + ε) (𝓝[>] 0) (𝓝 (v X)) := by
      have hh : Tendsto (fun ε : ℝ => v X + ε) (𝓝 0) (𝓝 (v X + (0 : ℝ))) := by
        have k := Tendsto.comp (EReal.continuousAt_add (p := (v X, (0 : ℝ)))
          (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
          (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr tendsto_id))
        exact k
      simpa using hh.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine ge_of_tendsto lv ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    obtain ⟨t, hh⟩ := step Y ε he
    rw [hy.lim, dist_self, mul_zero, add_zero] at hh
    exact hy.val.symm.trans_le hh
  intro hx ε he
  obtain ⟨t, ht⟩ := usc_price hb hu (T X) hx.ne he
  refine ⟨t, ?_⟩
  by_contra hn
  rw [← Ultrafilter.eventually_not] at hn
  simp only [not_forall, not_le] at hn
  obtain ⟨Y, hy⟩ := U.eventually_exists.mp hn
  have hh := le_of_tendsto_of_tendsto (lim' Y ε t) (lim Y) (hy.mono fun _ hi => hi.le)
  rw [show v X = d (T X) from hx.val] at hh
  exact (ht (T Y)).not_ge (hh.trans (h.le Y))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
