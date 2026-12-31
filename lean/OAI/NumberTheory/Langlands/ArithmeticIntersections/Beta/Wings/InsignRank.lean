module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings.Insign.InsignOps
import OAI.NumberTheory.Langlands.BLine.PSH

/-!
# Valuation difference comparison on wings
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings

open CategoryTheory.Langlands
open BLine LForm Jensen

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}]
  {Ω : Type} {b : Box K}
  {W : Wings b (FB.system C)} {s : Stage b Ω}
  {P : FG C} {A : LForm P}
  {x y : Ω → Cell A} {σ : Rack.Side}

open Filter Topology

omit [Subsingleton (Eval C)] in
public lemma continuous_rank_of_approx
    {v} (hv : v ∈ b.bd) {z} (hz : pt z ∈ W.U v)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : Ω → Cell A,
      ContinuousAt (fun a => rk (t (s.read v a))) z ∧
      ∀ i, W.Active s i → rdist (x i) (t i) ≤ ε) :
    ContinuousAt (fun a => rk (x (s.read v a))) z := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε he
  obtain ⟨t,ht,d⟩ := h (ε/3) (by positivity)
  have e {a} (ha : pt a ∈ W.U v) :
      dist (rk (x (s.read v a))) (rk (t (s.read v a))) ≤ ε / 3 :=
    (abs_rk_sub_le_rdist ..).trans (d _ (.collar hv ha))
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by positivity),
    continuous_pt.continuousAt ((W.isOpen v hv).mem_nhds hz)]
    with a ha ha'
  have e' := add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (e ha') ha)
    ((dist_comm ..).le.trans (e hz))
  exact (dist_triangle4 ..).trans_lt (e'.trans_eq (by ring))

public lemma Insign.continuous_rank (h : W.Insign s σ x)
    {v} (hv : v ∈ b.bd) {z} (hz : pt z ∈ W.U v) :
    ContinuousAt (fun a => rk (x (s.read v a))) z := by
  apply continuous_rank_of_approx hv hz
  intro ε he
  obtain ⟨t,ht,d⟩ := h ε he
  exact ⟨t, BTMetric.lipschitz_rk.continuous.continuousAt.comp
    ((ht.collar v hv).reg.cont z hz), d⟩

variable [IsAlgClosed K] [CompleteSpace K]

omit [GenericKit] [LengthComplete C] [Subsingleton (Eval C)] in
public lemma Comparison.minus {f g} (hf : W.Comparison s f) (hg : W.Prescription s g) :
    W.Comparison s (fun i => f i - g i) := by
  simp only [sub_eq_add_neg]
  refine ⟨fun v hv => (hf.wpsh v hv).add (hg.harm v hv).neg.wpshOn,?_⟩
  rw [hg.center]
  apply (add_le_add hf.le le_rfl).trans_eq
  simp only [Stage.edge, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← mul_neg, ← mul_add]
  have h := hg.harm v hv v (W.mem v hv)
  rw [← h.extend_neg, ← (hf.wpsh v hv v (W.mem v hv)).extend_add h.neg.wpshAt]
  rfl

/-- Also applies when x is sum of y with a family of images. -/
public lemma Insign.marginal [Rack.NatTransferWorks.{0,0}]
    (h : W.Insign s .pos x) (k : W.Prescription s (fun i => rk (y i))) :
    W.Comparison s (fun i => rk (x i) - rk (y i)) :=
  Comparison.minus h.rank k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings
