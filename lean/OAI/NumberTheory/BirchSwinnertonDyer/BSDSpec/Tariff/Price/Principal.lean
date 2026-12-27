module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price.Runoff
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Rebate

/-!
# Harmonic principal term; Laplace identification
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price

open Abelian Trace Moon Sonar Real Filter MeasureTheory
open scoped Topology

variable {K : Type} [Field K] [NumberField K]
open BSD.Sonar Cut

local notation "γ" => Real.eulerMascheroniConstant

private lemma limit {R : ℝ → ℝ} {C η : ℝ} (p : 0 < η)
    (k : ∀ a : ℝ, log 2 ≤ a → ∀ b, a ≤ b →
      dist (R b) (R a) ≤ C * exp (-η*a)) :
    ∃ c, Cools fun a => R a - c := by
  have h : ∃ c, Tendsto R atTop (𝓝 c) := by
    rw [← cauchy_map_iff_exists_tendsto,Metric.cauchy_iff]
    refine ⟨by infer_instance, fun ε hε => ?_⟩
    have t : Tendsto (fun a => C * exp (-η*a)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 η p).const_mul C
    obtain ⟨a,l,j⟩ := ((eventually_ge_atTop (log 2)).and
      (t.eventually (gt_mem_nhds (half_pos hε)))).exists
    refine ⟨Metric.ball (R a) (ε/2), ?_, ?_⟩
    · exact show ∀ᶠ b in atTop, dist (R b) (R a) < ε/2 from
        (eventually_ge_atTop a).mono (fun b hb => (k a l b hb).trans_lt j)
    · intro x hx y hy
      exact (dist_triangle_right x y (R a)).trans_lt
        ((add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)).trans_eq
          (add_halves _))
  obtain ⟨c,t⟩ := h
  refine ⟨c,η,p,.of_bound C ?_⟩
  filter_upwards [eventually_ge_atTop (log 2)] with a ha
  rw [← dist_eq_norm,dist_comm,Real.norm_of_nonneg (exp_pos _).le]
  exact le_of_tendsto (t.dist tendsto_const_nhds) ((eventually_ge_atTop a).mono (k a ha))

private lemma levels_step (f : FinitePrime K → ℂ) {a b : ℝ} (h : a ≤ b) :
    (∑ᶠ v ∈ {v | log (q v) ∈ Set.Ioc a b}, f v).re =
      front level (fun v => (f v).re) b - front level (fun v => (f v).re) a := by
  classical
  have j := levels K
  have s : j.top a ⊆ j.top b :=
    fun _ hv => j.mem_top.mpr ((j.mem_top.mp hv).trans h)
  have e : {v | log (q v) ∈ Set.Ioc a b} =
      (↑(j.top b \ j.top a) : Set (FinitePrime K)) := by
    ext
    simp [j.mem_top,level,and_comm]
  rw [e,j.front_self,j.front_self,
    finsum_mem_eq_sum_of_subset _ (Set.inter_subset_left) le_rfl,
    Complex.re_sum, Finset.sum_sdiff_eq_sub s]

variable {f : FinitePrime K → ℝ} {m c : ℝ}

theorem Fast.annuity {g : FinitePrime K → ℂ} (h : Fast g m)
    (eq : ∀ v, f v = (g v / q v).re) :
    ∃ c, Cools fun y => front level f y - m * log y - c := by
  obtain ⟨Z,r⟩ := h
  obtain ⟨η,p,j⟩ := exists_between (Scan.saving_pos r.Z_nonneg)
  obtain ⟨C,_,k⟩ := Scan.rebate (goodQ_q K) r p j
  refine limit (C:=C) p (fun a l b d => ?_)
  have pa := Scan.logFloor.trans_le l
  have t := (Complex.abs_re_le_norm _).trans (k a l b d)
  rw [Complex.sub_re,levels_step _ d,← Complex.ofReal_mul,Complex.ofReal_re,
    log_div (pa.trans_le d).ne' pa.ne',mul_sub,← funext eq] at t
  rwa [Real.dist_eq,sub_sub_sub_comm]

@[expose] def collect (f : FinitePrime K → ℝ) (z : ℝ) : ℝ :=
  ∑' v, f v * sizeAt (-z) v

theorem Fee.collect_sum (h : Fee (-1) f) {z : ℝ} (hz : 0 < z) :
    HasSum (fun v => f v * sizeAt (-z) v) (collect f z) :=
  ((h.mul (.size (-z))).summable (by linarith)).hasSum

theorem pins (b : Fee (-1) f)
    (h : Cools fun y => front level f y - m * log y - c) :
    Tendsto (fun z => collect f z + m * log z) (𝓝[>] 0) (𝓝 (c - γ * m)) := by
  have t := (h.light
    ((((levels K).measurable_front f).sub
      (measurable_const.mul measurable_id.log)).sub measurable_const)
    (fun _ hp => (((levels K).int_front f hp).sub
      (intervalIntegral.intervalIntegrable_log'.const_mul m)).sub intervalIntegrable_const)).tendsto
  have u := t.add_const (c - γ * m)
  rw [zero_add] at u
  refine u.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have j := (b.collect_sum hz).congr_fun
    (g := fun v => f v * exp (-z*level v)) (fun v => by rw [size_exp])
  rw [((((levels K).dip_front hz j).sub ((Dip.logarithm hz).mul m)).sub
    (Dip.const hz c)).val]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price
