module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemGrouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Sample.Eval
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Sectorial small errors sampled at a picking evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate
open MeasureTheory Filter _root_.Topology Arith

variable {R : Arith} [GroupingEval R] [HaveSys] [SystemGrouping R]
  {u v : R.Place} (h : v.SectorOf u)

include h

private theorem dist_integral {A : Row R.B} {x y : u.system A}
    (hx : u.sections.Good x) (hy : u.sections.Good y) :
    ∫ e in {e : u.Eval | e.Picks v}, dist (u.sections.rep x e) (u.sections.rep y e) ^ 2 ∂u.law =
    (ENNReal.ofReal (v.weight / u.weight)).toReal * dist (u.res v x) (u.res v y) ^ 2 := by
  have hc : Continuous (fun i => dist (u.sections.rep x i) (u.sections.rep y i) ^ 2) :=
    (u.sections.continuous_dist hx hy).pow 2
  rw [h.eval.restrict_law, integral_smul_measure,
    integral_map h.eval.continuous_expand.measurable.aemeasurable
      hc.measurable.aestronglyMeasurable, smul_eq_mul,
    ← v.sections.integral_dist_sq (u.res v x) (u.res v y)]
  obtain ⟨f,_,_,_,he⟩ := h.system.eval
  simp_rw [← (he hx).2, ← (he hy).2, LMS.Embedding.dist_map]

variable {I : Type} {U : UFrame I} {p : Passage U (fun _ => R) R}
  {b : PlaceBridge p (fun _ => u) u} {e : u.Eval} (w : b.Sample e)
  (picks : ∀ᶠ z in w.V.f, z.2.Picks v) {A : I → Row R.B}

include picks

private theorem sample_dist {x y : ∀ i, u.system (A i)}
    (hx : ∀ i, u.sections.Good (x i)) (hy : ∀ i, u.sections.Good (y i))
    (small : Tendsto (fun i => dist (u.res v (x i)) (u.res v (y i))) U.f (𝓝 0)) :
    Tendsto (fun z => dist (u.sections.rep (x z.1) z.2) (u.sections.rep (y z.1) z.2))
      w.V.f (𝓝 0) := by
  suffices Tendsto (fun z => dist (u.sections.rep (x z.1) z.2) (u.sections.rep (y z.1) z.2)^2)
      w.V.f (𝓝 0) by simpa using this.sqrt
  rw [Metric.tendsto_nhds]
  intro ε hε
  let f i e := dist (u.sections.rep (x i) e) (u.sections.rep (y i) e)^2
  let ν := u.law.restrict {e : u.Eval | e.Picks v}
  have hf i : Integrable (f i) ν :=
    (u.sections.integrable_dist_sq _ _).restrict
  have int : Tendsto (fun i => ∫ e, f i e ∂ν) U.f (𝓝 0) := by
    simp_rw [f, ν, dist_integral h (hx _) (hy _)]
    simpa using (small.pow 2).const_mul (ENNReal.ofReal (v.weight / u.weight)).toReal

  let Z i := {e | ε ≤ f i e} ∩ {e | e.Picks v}
  have null : Tendsto (fun i => u.law (Z i)) U.f (𝓝 0) := by
    suffices Tendsto (fun i => u.law.real (Z i)) U.f (𝓝 0) by
      simpa only [ofReal_measureReal (measure_ne_top u.law _), ENNReal.ofReal_zero]
        using ENNReal.tendsto_ofReal this
    refine squeeze_zero (fun i => measureReal_nonneg)
      (g := fun i => (∫ e, f i e ∂ν)/ε) ?_ (by simpa using int.div_const ε)
    intro i
    rw [le_div_iff₀' hε, show u.law.real (Z i) = ν.real {e | ε ≤ f i e} from by
      simp [ν, Measure.real, Measure.restrict_apply' h.eval.clopen.1.measurableSet, Z]]
    exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun e => sq_nonneg _) (hf i) ε
  filter_upwards [picks, w.ignore Z null] with z hp hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  exact lt_of_not_ge fun ge => hz ⟨ge,hp⟩

theorem sample_gap {x : ∀ i, u.system (A i)}
    (hx : ∀ i, u.sections.Good (x i))
    (small : Tendsto (fun i => dist (u.res v (x i)) (u.res v (x i) ⊔ 0)) U.f (𝓝 0)) :
    Tendsto (fun z => gap 0 (u.sections.rep (x z.1) z.2)) w.V.f (𝓝 0) := by
  have sd := sample_dist h w picks hx (fun i => (hx i).sup (u.sections.good_zero _))
    (by simpa only [h.system.res_sup, h.system.res_zero])
  simp_rw [(hx _).rep_sup (u.sections.good_zero _), LMS.Sections.rep_zero_exact] at sd
  apply squeeze_zero (fun _ => gap_nonneg ..) _ sd
  intro z
  rw [gap_eq, sup_comm, dist_comm]
  let a := u.sections.rep (x z.1) z.2
  simpa only [gap, show (a ⊔ 0) ⊓ a = a from inf_eq_right.mpr le_sup_left,
      LMS.mass, Real.sqrt_one, one_mul]
    using BTMetric.gap_le_dist (a ⊔ 0) a

end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
