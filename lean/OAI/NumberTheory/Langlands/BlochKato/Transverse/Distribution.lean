module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Glass
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Density
import OAI.Probability.Langlands.Call
import Mathlib.MeasureTheory.Function.L2Space

/-! Integrability of displacement moments. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands
open Section Fam Model _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


variable {C : FlagChain F.Generic n}

namespace Shadow

variable {o : Shadow F} {s : ℝ} {Y : ℝ → F} {i : Fin n}

private lemma Reports.payoff {μ} (h : o.Reports s Y C i μ) (t) :
    callPayoff μ t = o.call s Y C i (-t) := by
  rw [h.call,callPayoff]
  simp only [sub_eq_add_neg,max_comm]

lemma Reports.eq {μ} (h : o.Reports s Y C i μ) : μ = o.displacement s Y C i := by
  have k : o.Reports s Y C i (o.displacement s Y C i) :=
    Classical.epsilon_spec ⟨_,h⟩
  have := h.finite; have := k.finite
  exact measure_ext_of_callPayoff h.integrable k.integrable
    (fun t => (h.payoff t).trans (k.payoff t).symm)

namespace Displacement
variable (d : o.Displacement s Y C) (i : Fin n)

local notation "μ" => o.displacement s Y C i
local notation "m₀" => o.step s Y C i
local notation "v" => o.variance s Y C i
local notation "c" => o.call s Y C i

include d

lemma reports : o.Reports s Y C i μ := by
  obtain ⟨ν,fin,_,mem,pay,_⟩ := d.law i
  have h : o.Reports s Y C i ν := ⟨fin,mem.integrable (by norm_num),pay⟩
  exact h.eq ▸ h

lemma variance_nonneg : 0 ≤ v := by
  obtain ⟨_,_,_,_,_,_,e⟩ := d.law i
  rw [← e]
  exact integral_nonneg fun _ => sq_nonneg _

lemma call_nonneg (a) : 0 ≤ c a := by
  rw [(d.reports i).call]
  exact integral_nonneg fun _ => le_max_left ..

private lemma cost (hi : 0 < C.mass i) (a) :
    (∫ x, x^2 ∂μ) = v + m₀^2 / C.mass i ∧
    c a ≤ (∫ x, x^2 ∂μ) + C.mass i * (1+|a|) := by
  obtain ⟨ν,fin,mass,mem,pay,mean,variance⟩ := d.law i
  have int := mem.integrable (by norm_num)
  have sq := mem.integrable_sq
  have h : o.Reports s Y C i ν := ⟨fin,int,pay⟩
  rw [← h.eq,pay]
  constructor
  · let b := m₀ / C.mass i
    have iden : v = (∫ x, x^2 ∂ν) - (2*b)*m₀ + C.mass i*b^2 := by
      calc
        _ = ∫ x, x^2 - (2*b)*x + b^2 ∂ν := variance.symm.trans (by congr 1; ext; dsimp [b]; ring)
        _ = _ := by
          rw [integral_add,integral_sub sq (int.const_mul _),integral_const_mul,
            mean,integral_const,mass,smul_eq_mul]
          · exact sq.sub (int.const_mul _)
          · exact integrable_const _
    rw [iden]
    unfold b; field_simp; ring
  · rw [← mass, ← smul_eq_mul, ← integral_const,← integral_add sq (integrable_const _)]
    refine integral_mono ?_ (sq.add (integrable_const _)) ?_
    · exact (integrable_const _).sup (int.add (integrable_const _))
    · intro x
      apply max_le (by positivity)
      linarith only [sq_nonneg (x-1/2),le_abs_self a]

lemma left : Tendsto (fun a => c (-a)) atTop (𝓝 0) := by
  have h := d.reports i; have := h.finite
  exact (tendsto_callPayoff_atTop h.integrable).congr h.payoff

lemma right : Tendsto (fun a => c a - C.mass i * a) atTop (𝓝 m₀) := by
  obtain ⟨ν,fin,mass,mem,pay,mean,_⟩ := d.law i
  have h : o.Reports s Y C i ν := ⟨fin,mem.integrable (by norm_num),pay⟩
  rw [← mean]
  exact ((tendsto_callPayoff_add_atBot h.integrable).comp tendsto_neg_atTop_atBot).congr fun _ => by
    rw [Function.comp_apply,mass,h.payoff,neg_neg,mul_neg,sub_eq_add_neg]

end Displacement

end Shadow

variable {R : Radar F} {M : F.Model} {p : Nat.Primes} {b : Basin F p}

lemma Basin.eval_mean (s : b.m.Index) (i z) :
    (b.curve R M C i z).eval s.val = b.mean R M C s i z := by
  simp only [curve,mean,Curve.eval_sub,Shadow.profile,Shadow.step,Curve.eval_valueEquiv_symm]

theorem moments [F.Sound] [AxisAPI] [BasicAPI] [RRAPI]
    (jet : R.JetLaws) (hm : M.Admissible) : MomentFacts R M := by
  intro p hp b h n C hc k s i
  have clean := Shadow.clean_ae jet hm hc hp
  let μ := legMeasure G p
  have d := k.displacement.mono (fun _ hz => hz s)
  have step : MemLp (b.mean R M C s i) 2 μ := by
    refine ((innerSL ℝ (Curve.tent s)).comp_memLp' (k.memLp i)).ae_eq ?_
    exact Eventually.of_forall fun _ => (Curve.inner_tent_left ..).trans (Basin.eval_mean ..)
  have sc : Integrable (b.scatter R M C s i) μ := by
    refine (k.spread s).mono' (h.meas_scatter clean s i).aestronglyMeasurable ?_
    filter_upwards [d] with z dz
    change ‖(shadow R M p z).variance s.val (b.Y z s) C i‖ ≤ _
    rw [Real.norm_of_nonneg (dz.variance_nonneg i)]
    exact Finset.single_le_sum (fun j _ => dz.variance_nonneg j) (Finset.mem_univ i)
  have sq : Integrable (fun z => ∫ x, x^2 ∂(b.law R M C s i z)) μ :=
    (sc.add (step.integrable_sq.div_const _)).congr
      (d.mono fun _ dz => (dz.cost i (hc.2 i) 0).1.symm)
  have meas a : AEMeasurable (b.payoff R M C s i a) μ := h.meas_call clean s i a
  refine ⟨d.mono fun _ dz _ => ⟨Shadow.Reports.eq, fun e => e.symm ▸ dz.reports i⟩,step,sc,
    fun a => ?_,sq, fun a => ?_⟩
  · refine (sq.add (integrable_const (C.mass i * (1+|a|)))).mono'
      (meas a).aestronglyMeasurable ?_
    filter_upwards [d] with z dz
    rw [Real.norm_of_nonneg (show 0 ≤ b.payoff R M C s i a z from dz.call_nonneg i a)]
    exact (dz.cost i (hc.2 i) a).2
  · refine aemeasurable_of_tendsto_metrizable_ae (𝓝[>] a)
      (f := fun t z => ENNReal.ofReal (-((b.payoff R M C s i (-t) z -
          b.payoff R M C s i (-a) z)/(t-a))))
      (fun t => (((meas _).sub (meas _)).div_const _).neg.ennreal_ofReal) ?_
    filter_upwards [d] with z dz
    have h' : (shadow R M p z).Reports s.val (b.Y z s) C i (b.law R M C s i z) := dz.reports i
    have := h'.finite
    have t := ENNReal.tendsto_ofReal
      ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp
        ((callSecants_callPayoff h'.integrable).right a)).neg
    simp only [neg_neg, _root_.slope_def_field, h'.payoff] at t
    rw [← ofReal_measureReal]
    exact t
