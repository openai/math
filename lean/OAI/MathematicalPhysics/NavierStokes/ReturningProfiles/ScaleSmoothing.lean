module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ScaleEvolution

/-! # Smoothing at positive scale time

Change units at launch so the final dilation disappears. Useful to
transport estimates and continuity in stronger norms (e.g., sup norm).
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

open Filter
open scoped Topology

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open FlowTheory
open Real (exp)
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

/-! ## Spatial decay in the regular evolution -/

section Decay
open _root_.MeasureTheory Metric

variable {f : E}

public lemma GoodRep.tendsto (rep : GoodRep f) (h : UniformContinuous f.bcf) :
    Tendsto f.bcf (cocompact R3) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨r, hr, unif⟩ := Metric.uniformContinuous_iff.mp h (ε / 2) (half_pos he)
  -- The ε/2 superlevel set has finite volume; outside a compact
  -- set there's not enough volume left to contain an r-ball.
  have hi := MemLp.integrable_norm_pow (p := 4) ((Lp.memLp _).ae_eq rep.ae) (by decide)
  obtain ⟨K, -, hK, small⟩ := MeasurableSet.exists_isCompact_sdiff_lt
    (measurableSet_le measurable_const (h.continuous.norm.measurable.pow_const 4))
    (hi.measure_ge_lt_top (show 0 < (ε / 2) ^ 4 by positivity)).ne
    (measure_ball_pos volume (0 : R3) hr).ne'
  filter_upwards [(hK.cthickening (r := r)).compl_mem_cocompact] with x hx
  by_contra! high
  rw [volume.addHaar_ball _ hr.le, ← volume.addHaar_ball x hr.le] at small
  refine small.not_ge (measure_mono fun y hy => ?_)
  have d : dist x y < r := dist_comm y x ▸ mem_ball.mp hy
  refine ⟨pow_le_pow_left₀ (half_pos he).le ?_ _,
    fun h => hx (mem_cthickening_of_dist_le x y r K h d.le)⟩
  rw [← dist_zero_right]
  linarith only [high, unif d, dist_triangle (f.bcf x) (f.bcf y) 0]

public lemma tendsto_bcf_S [SpaceTheory] [FlowTheory] {t : ℝ} (ht : 0 < t) (hl : ↑t < life f) :
    Tendsto (S t f).bcf (cocompact R3) (𝓝 0) := by
  refine GoodRep.tendsto (bcf_ae ht hl) (Metric.uniformContinuous_iff.mpr fun ε he => ?_)
  -- Uniform continuity follows just from translation covariance.
  have h : ContinuousAt (fun z => (S t (translate z f)).bcf) 0 :=
    ContinuousAt.comp (g := fun p : ℝ × E => (S p.1 p.2).bcf)
      (f := fun z => (t, translate z f))
      (by simpa using (analytic_bcf ht hl).continuousAt) (by fun_prop)
  obtain ⟨r, hr, high⟩ := Metric.continuousAt_iff.mp h ε he
  refine ⟨r, hr, fun {x y} d => ?_⟩
  have eq := (BoundedContinuousFunction.dist_coe_le_dist y).trans_lt
    (high (show dist (x - y) 0 < r by rwa [dist_zero_right, ← dist_eq_norm]))
  simpa [S_translate, bcf_translate] using eq

end Decay

/-! ## Restart in final units -/

variable {s h : ℝ} {x : E}

lemma present_elapsed (s : ℝ) : exp (-s) ^ 2 * -elapsed (-s) = elapsed s := by
  have e := elapsed_add s (-s)
  rw [add_neg_cancel, elapsed_zero] at e
  linear_combination e

public lemma past_elapsed_pos (hs : 0 < s) : 0 < -elapsed (-s) :=
  neg_pos.mpr (by simpa using strictMono_elapsed (neg_lt_zero.mpr hs))

variable [FlowTheory]

public lemma Regular.present (h : Regular s x) :
    ((-elapsed (-s) : ℝ) : EReal) < life (dilate (exp (-s)) x) := by
  rw [lt_life_dilate (Real.exp_pos _), present_elapsed]
  exact h.2

public lemma F_present (hs : 0 ≤ s) (x : E) :
    F s x = S (-elapsed (-s)) (dilate (exp (-s)) x) := by
  rw [F_of_nonneg hs, S_dilate (Real.exp_pos _), present_elapsed]

public lemma Regular.goodRep (h : Regular s x) (hs : 0 < s) : GoodRep (F s x) := by
  rw [F_present h.1]
  exact bcf_ae (past_elapsed_pos hs) h.present

variable [SpaceTheory]

public lemma Regular.decay (h : Regular s x) (hs : 0 < s) :
    Tendsto (F s x).bcf (cocompact _) (𝓝 0) := by
  rw [F_present h.1]
  exact tendsto_bcf_S (past_elapsed_pos hs) h.present

public lemma F_present_add (hs : 0 ≤ s + h) (x : E) :
    F (s + h) x = dilate (exp (-h))
      (S (-elapsed (-s) + elapsed h) (dilate (exp (-s)) x)) := by
  rw [F_of_nonneg hs, S_dilate (Real.exp_pos _), dilate_dilate, mul_add, present_elapsed,
    ← elapsed_add, neg_add_rev, Real.exp_add]

public lemma continuousAt_F_present (hs : 0 < s) {Y : Type*} [TopologicalSpace Y]
    (φ : E → Y) (h : ContinuousAt (fun p : ℝ × E => φ (S p.1 p.2))
      (-elapsed (-s), dilate (exp (-s)) x)) :
    ContinuousAt (fun p : ℝ × E => φ (F p.1 p.2)) (s, x) := by
  refine (ContinuousAt.comp (f := fun p : ℝ × E => (-elapsed (-p.1), dilate (exp (-p.1)) p.2))
    (x := (s, x)) h (by fun_prop)).congr ?_
  filter_upwards [(continuousAt_fst (p := (s, x))).eventually (Ici_mem_nhds hs)] with p hp
  rw [F_present hp]
  rfl

public lemma Regular.continuousAt_bcf (h : Regular s x) (hs : 0 < s) :
    ContinuousAt (fun p : ℝ × E => (F p.1 p.2).bcf) (s, x) :=
  continuousAt_F_present hs E.bcf (analytic_bcf (past_elapsed_pos hs) h.present).continuousAt

public lemma Regular.continuousAt_spatialJet (h : Regular s x) (hs : 0 < s) (j : ℕ) :
    ContinuousAt (fun p : ℝ × E => spatialJet j (F p.1 p.2)) (s, x) :=
  continuousAt_F_present hs (spatialJet j)
    (analytic_spatialJet (past_elapsed_pos hs) h.present j).continuousAt

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
