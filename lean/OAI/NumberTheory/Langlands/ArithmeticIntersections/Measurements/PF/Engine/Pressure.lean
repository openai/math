module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Gas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Inputs
public import OAI.NumberTheory.Langlands.Bose.NuAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.ExpPenalty

/-!
# The head contact bound in paying for pressure penalties
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

open Tensor.Penalty.Amplify Bose Filter _root_.MeasureTheory
open scoped RealInnerProductSpace Topology

namespace Plan
variable {I J W L : Type} {K : GField}
variable (p : Plan I J W L K)

def fill (i : I) (w : Option W) := w.elim (p.head i) fun _ => p.u i
def bump (i : I) (w : Option W) := w.elim (p.head i + p.b i) fun _ => p.u i

lemma rate_tendsto (i) : Tendsto (fun k => p.rate k i) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (k.factorial : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono Nat.self_le_factorial tendsto_id)).inv_tendsto_atTop
  simpa [rate,Mask.step] using h.mul_const (p.o.n i : ℝ)

namespace Valid
variable [Fintype I] [Fintype J]
variable {p} (hp : p.Valid)

def gas (hp : p.Valid) (i : I) (k : ℕ) : Gas W where
  r := (0, p.v i)
  y w := p.t • w.elim p.m.point p.m.w
  β := (p.rate k i)⁻¹
  pos := by
    simp only [rate, Mask.step]
    have := hp.quoteOK.disk.gauges.pos i
    positivity

variable (i : I) (k : ℕ)

lemma bump_lt (w) : p.bump i w < (hp.gas i k).r.2 := by
  change _ < p.v i
  cases w <;> simp only [bump,Option.elim,v,u,head] <;>
    linarith [hp.small i, hp.toReady.near i, hp.toReady.b_pos i]

lemma fill_lt (w) : p.fill i w < (hp.gas i k).r.2 := by
  refine lt_of_le_of_lt ?_ (hp.bump_lt i k w)
  cases w
  · exact le_add_of_nonneg_right (hp.toReady.b_pos i).le
  · exact le_rfl

variable [Fintype W] [Nonempty W]

lemma contact_bump {x} (h : (hp.gas i k).peak (p.bump i) x ≤ aff ((hp.gas i k).leg (p.bump i) none) x) :
    x ∈ p.m.aperture i (p.η i) := by
  change p.m.g x ≤ _
  refine ciSup_le fun w => ?_
  have leg := ((Scalar.peak_le_iff ..).mp h).2 w
  change ⟪p.t • p.m.w w,x⟫ + p.u i ≤ ⟪p.t • p.m.point,x⟫ + (p.head i + p.b i) at leg
  rw [real_inner_smul_left, real_inner_smul_left, u, head] at leg
  unfold Wide.Model.head
  apply le_of_mul_le_mul_left _ hp.t_pos
  linarith [hp.collar i,hp.small i,hp.toReady.b_pos i]

lemma kernel_bump (x) :
    (hp.gas i k).kernel (p.bump i) x - (hp.gas i k).kernel (p.fill i) x ≤
    (p.m.aperture i (p.η i)).indicator (fun _ => p.b i) x := by
  have peak : (hp.gas i k).peak (p.fill i) x = (hp.gas i k).peak (p.bump i) x := rfl
  have bp := hp.toReady.b_pos i
  unfold Gas.kernel
  rw [peak, sub_sub_sub_cancel_right]
  rcases le_total ((hp.gas i k).peak (p.bump i) x) (aff ((hp.gas i k).leg (p.bump i) none) x) with h|h
  · have eq : aff ((hp.gas i k).leg (p.bump i) none) x = aff ((hp.gas i k).leg (p.fill i) none) x + p.b i := by
      simp [aff,Gas.leg,bump,fill,add_assoc]
    rw [Set.indicator_of_mem (hp.contact_bump i k h), max_eq_right h, eq]
    linarith [le_max_right ((hp.gas i k).peak (p.bump i) x) (aff ((hp.gas i k).leg (p.fill i) none) x)]
  · rw [max_eq_left h]
    exact (sub_nonpos.mpr (le_max_left ..)).trans (Set.indicator_nonneg (fun _ _ => bp.le) _)

variable [ScalarAPI] [NuAPI] {q : ℕ} [Fact q.Prime] {N : Type} (c : LocalScene q N) (a : Apt N)

include c a in
lemma integral_bump :
    (hp.gas i k).integral (p.bump i) - (hp.gas i k).integral (p.fill i) ≤
      (p.o.A i + p.κ) * p.b i := by
  have m := p.m.measurableSet_aperture i (p.η i)
  have f := p.m.aperture_lt (hp.gap i)
  let g := hp.gas i k
  have le := ((NuAPI.law _).le g.β) (p.m.aperture i (p.η i))
  have f' := le.trans_lt f
  unfold Gas.integral
  have ib := (g.law c a (hp.bump_lt i k)).2
  have ii := (g.law c a (hp.fill_lt i k)).2
  rw [← integral_sub ib ii]
  refine le_trans (integral_mono (ib.sub ii)
    ((integrable_indicator_iff m).mpr (integrableOn_const f'.ne)) (hp.kernel_bump i k)) ?_
  rw [integral_indicator m, setIntegral_const]
  exact mul_le_mul_of_nonneg_right
    ((ENNReal.toReal_mono f.ne le).trans (hp.aperture i)) (hp.toReady.b_pos i).le

variable [Gas.Bridge] [API] [Finite L]

lemma model_loss (hk : p.rate k i ≤ p.κ) :
    (hp.gas i k).model c a (p.fill i) 0 ≤
      (hp.gas i k).model c a (p.fill i) (p.penalty k i) + ↑(p.charge i) := by
  obtain ⟨d,hd,slope,loss⟩ := (hp.gas i k).amplify c a (hp.fill_lt i k) (hp.bump_lt i k)
    (fun _ => rfl) (hp.penalty_slow k i)
  have diff : (p.bump i none - p.fill i none) / (hp.gas i k).β = p.b i * p.rate k i := by
    simp [bump,fill,gas]
  rw [diff] at slope
  have le : p.rate k i * d ≤ p.o.A i + p.κ := by
    apply le_of_mul_le_mul_right _ (hp.toReady.b_pos i)
    linarith [hp.integral_bump i k c a]
  exact loss.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
    (hp.geo_penalty_le i k hd (by linarith))))

end Valid
end Plan

theorem pressureLemma [ScalarAPI] [NuAPI] [Gas.Bridge] [API] : PressureLemma where
  pressure hp B N nt a q σ c := by
    rename_i p
    have ev : ∀ᶠ k in atTop, ∀ i, p.rate k i ≤ p.κ :=
      eventually_all.mpr fun i => (p.rate_tendsto i).eventually (ge_mem_nhds hp.κ_pos)
    filter_upwards [ev] with k hk
    exact ⟨hp.penalty_mono k, fun i => hp.model_loss i k c a (hk i)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
