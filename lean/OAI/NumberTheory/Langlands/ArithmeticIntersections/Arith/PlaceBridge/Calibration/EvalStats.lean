module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LenStat.EvalPressure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.BoundPair

/-!
# Bounded linear tests converging on edge coordinates also converge on products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


namespace PlaceBridge.Calibration

open Filter Set _root_.MeasureTheory Place Place.LenStat

variable {S : Arith} {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
  {br : PlaceBridge p v w}

structure Gauge (br : PlaceBridge p v w) where
  A : ∀ i, (R i).Bundle
  B : S.Bundle
  q : Bridge p A B
  x : ∀ i, (v i).Lat (A i)
  y : ∀ i, (v i).Lat (A i)
  s : w.Lat B
  t : w.Lat B
  xs : br.BoundPair q x s
  yt : br.BoundPair q y t
  xy : ∀ i, x i ≤ y i

namespace Gauge

variable (g h : Gauge br)

theorem st : g.s ≤ g.t := g.xs.latPair.mono g.yt.latPair (.of_forall g.xy)

theorem bounded :
    ∃ b : ℝ, 0 ≤ b ∧ (∀ i, g.y i ≤ BT.shift (g.x i) b) ∧ g.t ≤ BT.shift g.s b := by
  obtain ⟨a,b,x,y⟩ := g.xs.both g.yt
  have m (i) : g.y i ≤ BT.shift (g.x i) (max (b-a) 0) := calc
    _ ≤ BT.shift (0 : (v i).Lat (g.A i)) b := (y i).2
    _ = BT.shift (BT.shift 0 a) (b-a) := by rw [shift_shift]; congr 1; ring
    _ ≤ _ := shift_mono (x i).1 (le_max_left ..)
  exact ⟨_,le_max_right ..,m,g.yt.latPair.mono (g.xs.shift _).latPair (.of_forall m)⟩

def tensor : Gauge br :=
  ⟨_,_,g.q.tensor h.q,_,_,_,_,g.xs.tensor h.xs,g.yt.tensor h.yt,
    fun i => Lat.tensor_mono (g.xy i) (h.xy i)⟩

def atLeft (i) := edge (g.x i) (g.y i)
def atRight := edge g.s g.t

theorem norm_isBounded :
    U.f.IsBoundedUnder (· ≤ ·) (fun i => ‖g.atLeft i‖) := by
  obtain ⟨b,hb,h,_⟩ := g.bounded
  apply (g.q.tendsto_rank.mul_const b).isBoundedUnder_le.mono_le
  exact .of_forall fun i => norm_edge_le _ _ (g.xy i) hb (h i)

end Gauge

/-- A calibration: bounded linear tests that converge on the gauges. -/
structure Calibrated (br : PlaceBridge p v w)
    (lhs : ∀ i, C((v i).Eval, ℝ) →L[ℝ] ℝ) (rhs : C(w.Eval, ℝ) →L[ℝ] ℝ) : Prop where
  bound : U.f.IsBoundedUnder (· ≤ ·) (fun i => ‖lhs i‖)
  unit : Tendsto (fun i => lhs i 1) U.f (𝓝 (rhs 1))
  edge (g : Gauge br) :
    Tendsto (fun i => lhs i (g.atLeft i)) U.f (𝓝 (rhs g.atRight))

variable {L : ∀ i, C((v i).Eval, ℝ) →L[ℝ] ℝ} {K : C(w.Eval, ℝ) →L[ℝ] ℝ}

private theorem interval_tendsto {l : Filter I} {f : I → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : Continuous g)
    (h : ∀ x, Tendsto (fun p : I × ℝ => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x))) (b : ℝ) :
    Tendsto (fun i => ∫ x in Ioc 0 b, f i x) l (𝓝 (∫ x in Ioc 0 b, g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,small⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * volume.real (Ioc 0 b) < ε := by
    have t := (continuous_id.tendsto (0 : ℝ)).mul_const (volume.real (Ioc 0 b))
    rw [id_eq,zero_mul] at t
    exact ((eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))).and
      ((t.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε))).exists
  have m : {p : I × ℝ | dist (f p.1 p.2) (g p.2) < δ} ∈ l ×ˢ 𝓝ˢ (Icc 0 b) := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro x _
    have := (h x).dist ((hg.tendsto x).comp tendsto_snd)
    rw [dist_self] at this
    exact this.eventually (gt_mem_nhds hδ)
  obtain ⟨s,hs,t,ht,k⟩ := mem_prod_iff.mp m
  filter_upwards [hs] with i hi

  rw [dist_eq_norm, ← integral_sub ((hf i).intervalIntegrable 0 b).1
    (hg.intervalIntegrable 0 b).1]
  apply lt_of_le_of_lt _ small
  apply norm_setIntegral_le_of_norm_le_const (by simp)
  intro x hx
  rw [← dist_eq_norm]
  exact le_of_lt (k (a := (i,x)) ⟨hi,subset_of_mem_nhdsSet ht ⟨hx.1.le,hx.2⟩⟩)

variable [GoodModelAPI]

theorem Calibrated.cost (c : Calibrated br L K) (g : Gauge br) (b) :
    Tendsto (fun i => L i (cost (g.x i) (g.y i) b)) U.f (𝓝 (K (cost g.s g.t b))) := by
  simp_rw [LenStat.cost, ← ContinuousLinearMap.integral_comp_comm _ (integrable_call ..)]
  apply interval_tendsto (fun i => (L i).continuous.comp (continuous_call ..))
    (K.continuous.comp (continuous_call ..))
  intro z
  have t := c.edge ⟨_,_,g.q,_,_,_,_, (g.xs.shift z).inf g.yt,g.yt,fun _ => inf_le_right⟩
  change Tendsto (fun i => L i (call (g.x i) (g.y i) z)) U.f (𝓝 (K (call g.s g.t z))) at t
  apply (t.comp tendsto_fst).congr_dist
  obtain ⟨M,hM⟩ := c.bound
  change ∀ᶠ i in U.f, ‖L i‖ ≤ M at hM
  have t' : Tendsto (fun p : I × ℝ => M * ((g.A p.1).rank * dist z p.2))
      (U.f ×ˢ 𝓝 z) (𝓝 0) := by
    have k : Tendsto Prod.snd (U.f ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
    simpa using ((g.q.tendsto_rank.comp tendsto_fst).mul
      ((tendsto_const_nhds (x := z)).dist k)).const_mul M
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ t'
  filter_upwards [tendsto_fst.eventually hM] with p hp
  exact ((L p.1).lipschitzWith.dist_le_mul ..).trans
    (mul_le_mul hp (call_dist ..) dist_nonneg ((norm_nonneg (L p.1)).trans hp))

theorem Calibrated.product [EvalSimplex] (c : Calibrated br L K) (g h : Gauge br) :
    Tendsto (fun i => L i (g.atLeft i * h.atLeft i)) U.f
      (𝓝 (K (g.atRight * h.atRight))) := by
  obtain ⟨a,_,ha,ha'⟩ := g.bounded
  obtain ⟨b,_,hb,hb'⟩ := h.bounded
  obtain ⟨d,_,hd,hd'⟩ := (g.tensor h).bounded
  simp_rw [Gauge.atLeft,Gauge.atRight]
  simp_rw [fun i => LenStat.product _ _ _ _ (g.xy i) (h.xy i) (ha i) (hb i) (hd i),
    LenStat.product _ _ _ _ g.st h.st ha' hb' hd',
    map_sub,map_add,map_smul,smul_eq_mul]
  exact (c.cost (g.tensor h) d).sub
    ((h.q.tendsto_rank.mul (c.cost g a)).add (g.q.tendsto_rank.mul (c.cost h b)))

end PlaceBridge.Calibration
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
