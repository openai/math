module

public import OAI.NumberTheory.BSD.C11.F.Opt.Mass
public import OAI.NumberTheory.BSD.Prob.Label.Ops
public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import OAI.NumberTheory.BSD.C11.F.Resolve.Basic
import OAI.NumberTheory.BSD.Prob.Label.Joint
import OAI.NumberTheory.BSD.Prob.ThresholdAPI
import OAI.NumberTheory.BSD.Prob.Label.Construct
import OAI.NumberTheory.BSD.Prob.Degree.Law
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

public section

open Set Filter MeasureTheory OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

namespace OAI.NumberTheory.BSD.C11

variable {L : Type*} [RankLat L]

/-- A synopsis has central cells, and recovers the vector mass on
each cut by integrating against that cut's measure. -/
structure Synopsis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] (b : L → V) (x : Label L V) : Prop where
  preserves (u : L) : x.Preserves u
  integrable : Integrable (fun v => v) x.mass
  mean (u : L) : (∫ v, v ∂(x.massOn u)) = b u

/-! ## Consequences -/

namespace Synopsis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V]
  {b : L → V} {x : Label L V} (h : Synopsis b x)

include h

lemma integrableOnMass (u : L) : Integrable (fun v => v) (x.massOn u) :=
  h.integrable.mono_measure (x.massOn_le u)

lemma integral (s : Set V) :
    (∫ v in s, v ∂x.mass) = b (x.ev s) := by
  rw [← x.massOn_ev, h.mean]

variable [FiniteDimensional ℝ V]

lemma mean_eval (f : V →ₗ[ℝ] ℝ) (u : L) :
    (∫ v, f v ∂(x.massOn u)) = f (b u) := by
  rw [← h.mean]
  exact f.toContinuousLinearMap.integral_comp_comm (h.integrableOnMass _)


/-- Get resolution on a target lattice. We suppose cuts can be
evaluated there preserving lengths, giving the target label on
events and realizing the prescribed linear function of b for degree.
To control calls, we only require that the evaluated cuts suffice
for guaranteeing upper bounds. -/
lemma resolved {N : Type*} [RankLat N]
    (D : Degree N) (y : Label N V) (f : V →ₗ[ℝ] ℝ)
    (e : L → N)
    (he : ∀ u, len (e u) = len u) (hp : x.Push e y)
    (hr : ∀ u, D.reg (e u)) (hd : ∀ u, D.d (e u) = f (b u))
    (hc : ∀ t r, (∀ u, D.d (e u) - t * len (e u) ≤ r) → D.call t ≤ r) :
    D.Resolved y f := by
  have hm : y.mass = x.mass := by
    ext s
    rw [← y.ofReal_len_ev, hp.ev, he, x.ofReal_len_ev]
  have hf : Integrable (fun v => f v) x.mass :=
    f.toContinuousLinearMap.integrable_comp h.integrable
  have density : D.EventDensity y f := by
    refine ⟨hm.symm ▸ hf, fun s => ?_, fun {s} _ => ?_⟩
    · rw [hp.ev]; exact hr _
    · rw [hp.ev, hd, hm, ← x.massOn_ev, h.mean_eval]

  refine density.resolved fun t => ?_
  rw [hm]
  refine hc _ _ fun u => ?_
  have hfu := hf.mono_measure (x.massOn_le u)
  calc
    _ = ∫ v, f v - t ∂(x.massOn u) := by
      rw [integral_sub hfu (integrable_const _), h.mean_eval, integral_const,
        (h.preserves u).massOn_real, x.ev_univ, inf_top_eq,
        hd, he, smul_eq_mul, mul_comm]
    _ ≤ ∫ v, max (f v - t) 0 ∂(x.massOn u) :=
      integral_mono (hfu.sub (integrable_const _)) (integrableCall hfu t) fun _ => le_max_left ..
    _ ≤ _ := integral_mono_measure (x.massOn_le u)
      (ae_of_all _ fun _ => le_max_right ..) (integrableCall hf t)

/-- Values satisfy any closed-cone constraint satisfied on cuts.
Average over closed balls of positive mass. -/
lemma ae [BorelSpace V] {s : Set V} (hs : IsClosed s)
    (hb : ∀ c : ℝ, 0 ≤ c → ∀ u, c • b u ∈ s) :
    ∀ᵐ v ∂x.mass, v ∈ s := by
  filter_upwards [Measure.support_mem_ae] with v hv
  rw [← hs.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr, hlt⟩ := exists_between hε
  have hp := (Measure.mem_support_iff_forall v).mp hv _ (Metric.closedBall_mem_nhds v hr)
  have hmem := (convex_closedBall v r).set_average_mem Metric.isClosed_closedBall hp.ne'
    (measure_ne_top _ _) (ae_restrict_mem measurableSet_closedBall)
    h.integrable.integrableOn
  rw [setAverage_eq, h.integral, Metric.mem_closedBall, dist_comm] at hmem
  exact ⟨_, hb _ (inv_nonneg.mpr measureReal_nonneg) _, hmem.trans_lt hlt⟩

end Synopsis

/-- To discharge cofinality in `Synopsis.resolved`, it suffices to
produce optimizers at padded tests. -/
lemma call_le_of_padded {S : Type*}
    (D : Degree L) (P : ℝ → Degree L) (e : S → L)
    (hr : ∀ c, (P c).reg = D.reg)
    (hd : ∀ c x, (P c).d x = c^2 * D.d x + (P 0).d x)
    (ho : ∀ c t, ∃ u, (P c).Opt t (e u))
    (t r : ℝ) (hub : ∀ u, D.d (e u) - t * len (e u) ≤ r) :
    D.call t ≤ r := by
  obtain ⟨C, hC⟩ := (P 0).bdd_all
  apply D.call_le
  intro x hx
  by_contra! hgt
  have hpow : Tendsto (fun c : ℝ => c^2) atTop atTop := tendsto_pow_atTop (by decide)
  obtain ⟨c, hc⟩ := ((hpow.atTop_mul_const (sub_pos.mpr hgt)).eventually
    (eventually_gt_atTop (C - (P 0).d x))).exists
  obtain ⟨u, hu⟩ := ho c (c^2 * t)
  have hm := hu.max (show (P c).reg x from (hr c).symm ▸ hx) bot_le le_top
  cash only [hc, hm, hd c x, hd c (e u), sq_nonneg c, hub u, hC (e u)]

/-! ## Combining scalar synopses -/

namespace Synopsis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

lemma map {b : L → V} {x : Label L V} (h : Synopsis b x)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]
    (f : V →ₗ[ℝ] W) :
    Synopsis (f ∘ b) (x.map f) := by
  have hf := f.continuous_of_finiteDimensional.measurable
  refine ⟨fun u => (h.preserves u).map hf, ?_, fun u => ?_⟩
  · rw [x.mass_map hf,
      integrable_map_measure measurable_id'.aestronglyMeasurable hf.aemeasurable]
    exact f.toContinuousLinearMap.integrable_comp h.integrable
  · rw [(h.preserves u).massOn_map hf,
      integral_map hf.aemeasurable measurable_id'.aestronglyMeasurable,
      Function.comp_apply, ← h.mean]
    exact f.toContinuousLinearMap.integral_comp_comm (h.integrableOnMass _)

lemma of_coords {ι : Type*} [Fintype ι]
    {b : L → ι → ℝ} {x : Label L (ι → ℝ)}
    (hp : ∀ u, x.Preserves u)
    (he : ∀ i, Synopsis (fun u => b u i) (x.map (fun z => z i))) :
    Synopsis b x := by
  have hm (i : ι) : Measurable (fun z : ι → ℝ => z i) := measurable_pi_apply i
  have hi i : Integrable (fun z => z i) x.mass := by
    have h := (he i).integrable
    rwa [x.mass_map (hm i),
      integrable_map_measure measurable_id'.aestronglyMeasurable
        (hm i).aemeasurable] at h
  refine ⟨hp, integrable_pi_iff.mpr hi, fun u => funext fun i => ?_⟩
  rw [eval_integral (f := fun z => z)
    (fun j => (hi j).mono_measure (x.massOn_le _))]
  have h := (he i).mean u
  rwa [(hp u).massOn_map (hm i),
    integral_map (hm i).aemeasurable measurable_id'.aestronglyMeasurable] at h

omit [MeasurableSpace V] [BorelSpace V] in
private lemma finite_inverse {ι : Type*} (F : ι → V →ₗ[ℝ] ℝ)
    (hf : ∀ v, (∀ i, F i v = 0) → v = 0) :
    ∃ (s : Finset ι) (g : (s → ℝ) →ₗ[ℝ] V), ∀ v, g (fun i => F i v) = v := by
  let U i := {v | F i v ≠ 0}
  have cover : Metric.sphere (0 : V) 1 ⊆ ⋃ i, U i := by
    intro v hv
    have hv' : v ≠ 0 := by rintro rfl; simp at hv
    exact mem_iUnion.mpr (not_forall.mp (mt (hf v) hv'))
  obtain ⟨s, hs⟩ := (isCompact_sphere _ _).elim_finite_subcover U
    (fun i => isOpen_ne_fun (F i).continuous_of_finiteDimensional continuous_const) cover
  let f := LinearMap.pi (fun i : s => F i)
  have hk : f.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun v hv => ?_
    by_contra hn
    have him : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
      simp [norm_smul, hn]
    obtain ⟨i, hi, hv'⟩ := mem_iUnion₂.mp (hs him)
    apply hv'
    rw [map_smul, show F i v = 0 from congrFun hv ⟨i,hi⟩, smul_zero]
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hk
  exact ⟨s, g, fun v => LinearMap.congr_fun hg v⟩

end Synopsis

/-! ## Existence -/

namespace MassTest.Checked

lemma synopsis {M : MassTest L} (H : M.Checked) {x : Label L ℝ}
    (hx : ∀ t, x.cell (Ici t) = H.threshold t) : Synopsis M.b x := by
  have hp (u : L) : x.Preserves u := by
    apply Label.preserves_of_generateFrom (borel_eq_generateFrom_Ici ℝ)
    rintro _ ⟨t, rfl⟩
    rw [hx]
    exact H.preserves t u
  have he u : x.massOn u = ((M.deg true).lawOn u).μ := by
    apply Measure.ext_of_Ici
    intro t
    rw [(hp u).massOn_apply, ← x.yes_cell, hx, H.inf_yes,
      ← (M.closed true).tail'_lawOn (M.reg true u), Law.tail', ofReal_measureReal]
  refine ⟨hp, ?_, fun u => ?_⟩
  · rw [← x.massOn_top, he]
    exact Law.int _
  · rw [he]
    exact ((M.closed true).mean_lawOn (M.reg true u)).trans (M.d_true u)


lemma exists_synopsis {M : MassTest L} (H : M.Checked) :
    ∃ x, Synopsis M.b x := by
  refine ⟨Label.ofThreshold H.threshold, H.synopsis (fun t =>
    Label.ofThreshold_cell_Ici H.anti ?_ ?_ t ?_)⟩
  · exact H.bot.yes.len
  · simpa using H.top.yes.len
  · rw [← continuousWithinAt_Iio_iff_Iic]
    exact (H.left t).yes.len

end MassTest.Checked

namespace Synopsis

lemma exists_pi {ι : Type*} [Fintype ι]
    (b : L → ι → ℝ)
    (h : ∀ i, ∃ x, Synopsis (fun u => b u i) x) :
    ∃ x, Synopsis b x := by
  choose x hx using h
  have hc : Label.Compatible x :=
    fun i j s t => ⟨(hx i).preserves _ s, (hx i).preserves _ s⟩
  refine ⟨Label.joint x, of_coords (fun u => hc.preserves_joint (fun i => (hx i).preserves u)) ?_⟩
  intro i
  rw [hc.eval]
  exact hx i

/-- A synopsis exists if separating tests satisfy the scalar criterion. -/
theorem exists_of_tests {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (b : L → V) {ι : Type*} (F : ι → V →ₗ[ℝ] ℝ)
    (hf : ∀ v, (∀ i, F i v = 0) → v = 0)
    (h : ∀ i, ∃ M : MassTest L, (∀ u, F i (b u) = M.b u) ∧ M.Checked) :
    ∃ x, Synopsis b x := by
  obtain ⟨s, g, hg⟩ := finite_inverse F hf
  let b₀ u (i : s) := F i (b u)
  have hs (i : s) : ∃ x, Synopsis (fun u => b₀ u i) x := by
    obtain ⟨M, he, hm⟩ := h i
    rw [show (fun u => b₀ u i) = M.b from funext he]
    exact hm.exists_synopsis
  obtain ⟨x, hx⟩ := exists_pi b₀ hs
  have e : g ∘ b₀ = b := funext fun u => hg (b u)
  rw [← e]
  exact ⟨_, hx.map g⟩

end Synopsis

end OAI.NumberTheory.BSD.C11
