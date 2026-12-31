module

import OAI.NumberTheory.Langlands.Tensor.ComparisonCompact
import OAI.NumberTheory.Langlands.Tensor.Price.Compare

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Runway.Ready.Exposure
public import OAI.NumberTheory.Langlands.Tensor.ScoreBudgetAPI.Budget
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Transfer from local budgets to raw prices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep


open Tensor MeasureTheory Filter
open scoped Classical Topology

namespace Runway

variable {S : Type} [PseudoMetricSpace S] {F : Type} [Field F]
  {R T C : Type} [Fintype R] [Fintype T] [Fintype C]

/-- Add row scores. -/
def bid (x : Tri F R T C) (s : R → ℝ) (i : R × T × C) : ℝ :=
  x.scores i + s i.1

omit [PseudoMetricSpace S] [Field F] [Fintype R] [Fintype T] [Fintype C] in
lemma bid_local (r : Runway S) (J : ℝ) (D : Format S T)
    (x : Tri F R T C) (s : R → ℝ) :
    (r.fmt J D).LocalSum (bid x s) :=
  .add (r.scores_local ..) (.site (r.far J)
    (fun _ _ e => congrArg s (e.1 (Finset.mem_singleton_self _))))

namespace Good

variable [ScoreAPI] {r : Runway S} {g : Price S F} (h : r.Good g .trivial)
  (D : Format S T) {x : Tri F R T C}

include h

lemma bid_bound (hx : x.Sound) :
    ∃ B, ∀ J : ℝ, 0 ≤ J → ∀ s : R → ℝ,
      g.score (r.fmt J D) x.entries (bid x s) ≤ ↑(softReal J s + B) := by
  obtain ⟨d,hd⟩ := (Set.finite_range x.score).bddAbove
  refine ⟨(r.shelf g D).unbotD 0 + d, fun J hj s => ?_⟩
  have hs : (r.fmt J D).LocalSum (fun i : R × T × R × T => s i.1) :=
    .site (r.far J) (fun _ _ e => congrArg s (e.1 (Finset.mem_singleton_self _)))
  have v := h.score_col_le D (x:=Tri.base F R T) (y:=x) x.mat ?_ hs (bid_local r J D x s) d ?_
  · have := hx.1
    rw [h.base_score D, abs_of_nonneg hj, ← coe_softReal] at v
    rw [← add_assoc,WithBot.coe_add,WithBot.coe_add]
    exact v.trans (add_le_add_left (add_le_add_right (WithBot.le_coe_unbotD _ _) _) _)
  · ext
    simp [Tri.base, Matrix.mul_apply]
  · intro i j k l
    change (_ : WithBot ℝ) + ↑(x.score j + s k) ≤ ↑(s k) + ↑d
    by_cases e : x.mat i j = 0
    · simp [e]
    rw [Tariff.charge_trivial e, zero_add, add_comm (x.score _), WithBot.coe_add]
    exact add_le_add_right (WithBot.coe_le_coe.mpr (hd (Set.mem_range_self j))) _

omit [PseudoMetricSpace S] [ScoreAPI] h in
private lemma scale_le {u : WithBot ℝ} {v a : ℝ} (hu : u ≤ ↑v) (ha : 0 < a) :
    ↑a * u ≤ ↑(a * v) := by
  cases u
  · simp [ha.ne']
  · rw [← WithBot.coe_mul]
    exact WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (WithBot.coe_le_coe.mp hu) ha.le)

lemma penalty (hx : x.Sound) (s : R → ℝ)
    {u : ℝ → ℝ} {v} (hu : Tendsto (fun J => u J - J * Real.log (Fintype.card R)) atTop (𝓝 v))
    (hb : ∀ J, g.score (r.fmt J D) x.entries (bid x (-s)) ≤ ↑(u J)) :
    (r.ofPrice g).val D x ≤ v + (∑ i, s i) / Fintype.card R := by
  have := hx.1
  obtain ⟨B,hB⟩ := h.bid_bound D hx
  let m := (∑ i, s i) / Fintype.card R
  have z : Tendsto (fun b => (1-b) * (v+m) + b * B) (𝓝[>] (0 : ℝ)) (𝓝 (v+m)) := by
    have i : Tendsto (fun b => b) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub i).mul_const
      (v+m)).add (i.mul_const B)
  refine ge_of_tendsto z ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with b hb'
  let a := 1-b
  let t i := a/b * s i
  have ha : 0 < a := sub_pos.mpr hb'.2
  have bp := hb'.1
  have eq : a * (v+m) + b * B = a * v + b * ((∑ i, t i) / Fintype.card R + B) := by
    simp only [m,t,← Finset.mul_sum]
    field_simp; ring
  change _ ≤ a * (v+m) + b * B
  rw [eq]
  refine le_of_tendsto_of_tendsto (h.tendsto D hx)
    ((hu.const_mul a).add (((tendsto_softReal_average
      (w := fun j => j) tendsto_id t).add_const B).const_mul b)) ?_
  filter_upwards [eventually_ge_atTop 0] with J hj
  have c := (h.score.convex x.entries (bid_local r J D x (-s))
    (bid_local r J D x t) ha.le bp.le (sub_add_cancel ..)).trans
      (add_le_add (scale_le (hb J) ha) (scale_le (hB J hj t) bp))
  have ee : (fun i => a * bid x (-s) i + b * bid x t i) = x.scores := by
    funext i
    simp [bid,t,a]
    field_simp; ring
  rw [ee,h.priced D hx, ← WithBot.coe_add, WithBot.coe_le_coe] at c
  unfold net
  dsimp only [a] at c ⊢
  linarith only [c]

end Good

variable [NumberField F]

/-- A geometric and a local volume source constrained by the gap budget. -/
structure Tandem (r : Runway S) (g : Price S F)
    (μ : ProbabilityMeasure (Price S F)) (v : FinPlace F) (c : ℝ) : Prop where
  pos : 0 < c
  geo : r.Good g .trivial
  support : Price.LawCompares μ g (.id F) (v.toPlace.tariffAt c pos)
  budget : g.Budget (fun _ : Unit ↦ v.toPlace) (fun _ ↦ .id F)
    (fun _ ↦ v.toPlace.tariffAt c pos) (fun _ ↦ μ)

namespace Tandem

variable {r : Runway S} {g : Price S F} {μ : ProbabilityMeasure (Price S F)}
  {v : FinPlace F} {c : ℝ} (h : r.Tandem g μ v c)

include h

lemma ready : r.Ready μ (v.toPlace.tariffAt c h.pos) :=
  h.support.ae.mono fun _ w => ⟨h.geo.iso,w.toMetricLaw,rfl⟩

lemma charge {z : F} (hz : IsIntegral ℤ z) :
    (v.toPlace.tariffAt c h.pos).charge z ≤ 0 := by
  rw [Tariff.charge_le_iff,Tariff.size_zero]
  exact v.abv_int_le_one ⟨z,hz⟩

variable [ScoreAPI] (D : Format S T) {x : Tri F R T C}

open _root_.NumberField in
lemma majorize (hx : x.Sound) {d : F} (hd : d ≠ 0)
    (integ : ∀ i, IsIntegral ℤ (d * x.entries i)) :
    (r.mean μ).val D x ≤ (r.ofPrice g).val D x - c * Real.log (v.toPlace.abv d) := by
  have ee (a b : ℝ) : a-b = ∫ _p : Price S F, a-b ∂μ := by simp
  rw [ee]
  refine integral_mono_ae (h.ready.intgr D hx) (integrable_const _) ?_
  filter_upwards [h.ready.ae,h.support.ae] with p hp hcmp
  refine le_of_tendsto_of_tendsto' (hp.tendsto D hx) ((h.geo.tendsto D hx).sub_const _) ?_
  intro J
  let f := algebraMap (RingOfIntegers F) F
  let t : _ → RingOfIntegers F := fun i => ⟨d * x.entries i,integ i⟩
  have a := hp.law.toLaw.score_le_of_ring h.geo.law.toLaw f f ?_ t (r.scores_local J D x)
  · have eq : (v.toPlace.tariffAt c h.pos).charge d = ↑(c * Real.log (v.toPlace.abv d)) := by
      change ↑c * wlog (v.toPlace.abv d) = _
      rw [wlog,ite_eq_left (v.toPlace.abv.pos hd),WithBot.coe_mul]
    have e : f ∘ t = fun i => d * x.entries i := rfl
    rw [e,hp.score.scalar_mul,h.geo.score.scalar_mul,hp.priced D hx,h.geo.priced D hx,
      Tariff.charge_trivial hd,zero_add,eq,← WithBot.coe_add,WithBot.coe_le_coe] at a
    unfold net
    linarith
  · intro α _ A t'
    exact (hcmp.bound A (f ∘ t')).trans (add_le_of_nonpos_right
      ((Tariff.vec_le_nonarch _ rfl).mpr (fun i => h.charge (t' i).property)))

lemma transfer [ScoreBudgetAPI] (hx : x.Sound) [Nonempty T] [Nonempty C]
    (integ : ∀ i, IsIntegral ℤ (x.entries i))
    (b : ℝ) (l : R → ℝ)
    (arch : ∀ (σ : F →+* ℂ) i, ‖σ (x.entries i)‖ ≤ Real.exp (b + l i.1)) :
    (r.ofPrice g).val D x ≤ (r.mean μ).val D x + c / v.toPlace.weight *
      (b + Real.log (Fintype.card (R × T × C)) + (∑ i, l i) / Fintype.card R) := by
  let w := v.toPlace.weight
  let E := b + Real.log (Fintype.card (R × T × C))
  let s i := c / w * l i
  have := hx.1
  have hw : 0 < w := v.toPlace.weight_pos
  have hc := h.pos
  rw [mul_add,← add_assoc,← mul_div_assoc,Finset.mul_sum]
  refine h.geo.penalty D hx s (u := fun J => (∫ p, r.priced p D x J ∂μ) + c/w*E) ?_ ?_
  · refine ((h.ready.meanLaw.tendsto D hx).add_const _).congr (fun J => ?_)
    simp [w,E,net,integral_sub (h.ready.meanLaw.integrable_priced D hx J) (integrable_const _)]
    ring
  intro J
  have a := ScoreBudgetAPI.le h.geo.law (fun _ : Unit => v)
    (fun _ _ _ => Subsingleton.elim ..) (fun _ => h.support) h.budget (fun _ _ => rfl)
    hc (fun _ => rfl) (t:=x.entries) (r.scores_local J D x) (bid_local r J D x (-s))
    (fun v' i => v'.abv_int_le_one ⟨_,integ i⟩) (E:=E) ?_
    (fun _ p => r.priced p D x J) (fun _ => h.ready.meanLaw.integrable_priced D hx J)
    (fun _ => h.ready.ae.mono (fun _ hp => (hp.priced D hx).le))
  · apply a.trans
    apply WithBot.coe_le_coe.mpr
    rw [Fintype.sum_unique,Fintype.sum_unique]
    change (_ * _ + _)/ w ≤ _
    apply le_of_eq
    field_simp
    dsimp [w]; ring
  intro σ
  rw [finsum_eq_sum_of_fintype,Fintype.sum_unique (fun _ : Unit => _)]
  apply (Finset.sum_le_sum (g := fun _ => Real.exp (2*b)) ?_).trans
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    dsimp [E]
    rw [mul_add, Real.exp_add, mul_comm]
    gcongr
    conv_lhs => rw [← Real.exp_log (by positivity : (0 : ℝ) < Fintype.card (R × T × C))]
    rw [Real.exp_le_exp]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ Fintype.card (R × T × C)
      by exact_mod_cast Fintype.card_pos)]
  intro i _
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (arch σ i) 2)
    (Real.exp_pos _).le).trans
  apply le_of_eq
  rw [sq,← Real.exp_add,← Real.exp_add]
  congr 1
  change _ + _ * w / c = _
  simp [bid,s]
  field_simp; ring

end Tandem
end Runway
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
