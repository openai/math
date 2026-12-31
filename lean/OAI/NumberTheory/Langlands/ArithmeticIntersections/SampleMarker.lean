module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Thermometer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.NeutralSample
public import OAI.NumberTheory.Langlands.STFun.LocalTensor.SampleEmbedding
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormalSpec
public import OAI.NumberTheory.Langlands.FBLMSCell
public import OAI.NumberTheory.Langlands.LocalMarks
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreLaw
public import OAI.Geometry.Langlands.SimilarSq
import OAI.NumberTheory.Langlands.SlideLimit
import OAI.NumberTheory.Langlands.CAT0Line
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Specialization of thermal markers

Sample a Gaussian lift in a local model after an evaluation. Assuming
compatibility of velocities with specialization (`sample_ray` in a
separate file), the thermometer transported along `nSampleGen`
marks the temperature line of the sample.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} {v : R.Place} [v.Central] (s : Specialization v) [s.Good]
variable [GenericSeed.{0}] [EvalRank] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] {F : AF v.Tors C} (h : F.LocalExact)

/-- On generic cuts lifted from neutrals, `spGen` agrees with the
exact functor to FG. -/
theorem spGen_nGen_sub (e : v.Eval) (k : ∀ X, len C (F X) = e.length X)
    (A : R.N) (U : Sb A) :
    s.spGen h (R.ofN A) (R.nGen.sub U) = (v.nSampleGen h).sub U := by
  refine Eq.symm (eq_of_le_of_rk_ge ?_ ?_)
  · have hs : (R.nGen.map U.incl).Sends ⊤ (R.nGen.sub U) := by
      rw [Mor.sends_iff_push, Mor.push_top]
      exact le_rfl
    have ht := s.spGen_sends h (R.ofN U.obj) ⊤ (R.ofN A) (R.nObj.map U.incl) _ hs
    rw [Mor.sends_iff_push, spGen_top, Mor.push_top] at ht
    exact ht
  · rw [s.spGenRank_eval h e k (R.ofN A)]
    exact ((R.scales_nGen.sb_eq U).trans ((v.nSampleGen_scales h e k).sb_eq U).symm).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open CategoryTheory.Langlands Geometry.Langlands Langlands

open Langlands.EN Arith

variable {K : LabelKit} {R : Arith} [HaveSys] [Coherent R] {N : Sky K R}
    (G : GLift N) (t : PosReal)
variable {v : R.Place} [v.Central] [SlopeTensor R]
variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {F : STFun v.Tors C} (h : F.LocalTensor)
    (e : v.Eval) (k : ∀ X, len C (F X) = e.length X)

/-- Sample an eval fiber in the local geometric space. -/
def sample {A : Lab K} (x : State (N.fiber e) A) :
    (LForm.base (h.fb (v.formal (G.row t A).bdl))).Cell :=
  ((h.rows e k).row (G.row t A)).asCell (h.emb e k (G.fiber t e x))

def sampleLine (A : Lab K) (u : ℝ) :=
  G.sample t h e k (anchor (N.fiber e) A u)

theorem sample_zero (A : Lab K) : G.sample t h e k (A := A) 0 = 0 := by
  rw [sample, Print.map_zero, LMS.Embedding.map_zero, Row.asCell_zero]

theorem similar_sample (A : Lab K) :
    SimilarSq t (G.sample t h e k (A := A)) := by
  have hd : ((h.rows e k).row (G.row t A)).dim = 1 :=
    ((h.rows e k).dim _).trans (G.dim t A)
  intro x y
  rw [sample, sample, Row.dist_asCell, hd, Real.sqrt_one, one_mul, LMS.Embedding.dist_map,
    Print.dist_sq]

theorem line_sampleLine (A : Lab K) : IsGeoLine (G.sampleLine t h e k A) := by
  refine .of_dist (√t.val * √(rate (N.fiber e) A)) ?_
  intro r s
  rw [sampleLine, sampleLine, (G.similar_sample t h e k A).dist_eq, dist_anchor, mul_left_comm]

open _root_.Filter

-- Similarity-image variant of PrintMetric.map_warm (same proof)
omit [HaveSys] [GenericKit.{0}] in
private theorem similar_warm {D : Geo K} {A : Lab K} {X : Type} [MetricSpace X] [CAT0 X]
    [CompleteSpace X] {p : State D A → X} {t : PosReal} (hp : SimilarSq t p)
    (hl : IsGeoLine (fun u => p (anchor D A u))) (x : State D A) (r : ℝ) :
    p (warm x r) = slide (fun u => p (anchor D A u)) (p x) r := by
  refine tendsto_nhds_unique ?_ (hl.tendsto_interp_slide (p x) r)
  have h := (tendsto_const_nhds (x := x)).interp (tendsto_const_nhds (x := 0))
    tendsto_inv_atTop_zero
  rw [interp_zero] at h
  refine ((hp.continuous.tendsto _).comp (h.warm (tendsto_const_nhds (x := r)))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hpos := zero_lt_one.trans_le hR
  have he := interp_warm x 0 0 (r * R) (inv_nonneg.mpr hpos.le) (inv_le_one_of_one_le₀ hR)
  rw [warm_zero, mul_zero, zero_add, mul_left_comm R⁻¹ r,
      inv_mul_cancel₀ hpos.ne', mul_one, zero_warm] at he
  rw [← hp.interp, he]
  rfl

theorem sample_warm {A : Lab K} (x : State (N.fiber e) A) (u : ℝ) :
    G.sample t h e k (warm x u) =
      slide (G.sampleLine t h e k A) (G.sample t h e k x) u := by
  have := BT.cat (LForm.base (h.fb (v.formal (G.row t A).bdl))).Cell
  exact similar_warm (G.similar_sample t h e k A) (G.line_sampleLine t h e k A) x u

theorem parallel_sample {A : Lab K} (x : State (N.fiber e) A) :
    GeoParallel (G.sampleLine t h e k A) (G.sample t h e k x) := by
  have := BT.cat (LForm.base (h.fb (v.formal (G.row t A).bdl))).Cell
  rw [(G.line_sampleLine t h e k A).parallel_iff zero_lt_one,
    ← sample_warm, ← sample_warm, warm_neg]

variable (s : Specialization v) [s.Good] [EvalRank] [VelocityKit.{0}]

/-- Specialize a generic flag of a Gaussian lift to the FG score space. -/
def sampleFlag {A : Lab K} (x : State N.gen A) :=
  (s.spGenMono h.toLocalExact (G.row t A).bdl
    (s.spGenRank_eval h.toLocalExact e k)).mapScore2 (G.flag t x)

/-- Compatibility of sampling with solar velocities. -/
def SampleRay : Prop :=
  ∀ (A : Lab K) (x : State N.gen A) (u : ℝ),
    G.sample t h e k (N.fiberSun e (dilate u x)) =
      ((LForm.base _).velocity (G.sampleFlag t h e k s x)).ray 0 u

variable [NeutralTensor R] [G.Sound]

/-- The thermometer transported to the local generic category. -/
def sampleMeter (A : Lab K) :=
  ((G.thermometer t).m A).push
    ((v.nSampleGen_scales h.toLocalExact e k).rankHom _)

omit [G.Sound] [Subsingleton (Eval C)] [VelocityKit.{0}] in
private lemma pushScore (A : Lab K) (S : Score (Sb ((G.regs t).onNeutral A)))
    (x : State N.gen A)
    (hx : (R.scales_nGen.rankHom _).mapScore S = (G.flag t x).toScore) :
    (G.sampleFlag t h e k s x).toScore =
      ((v.nSampleGen_scales h.toLocalExact e k).rankHom _).mapScore S := by
  apply Score.ext
  funext u
  change s.spGen h.toLocalExact (G.row t A).bdl ((G.flag t x).toScore.ge u) = _
  rw [← hx]
  exact s.spGen_nGen_sub h.toLocalExact e k _ (S.ge u)

omit [VelocityKit.{0}] [Subsingleton (Eval C)] in
theorem sampleMeter_score (A : Lab K) :
    (G.sampleMeter t h e k A).score =
      (G.sampleFlag t h e k s (anchor N.gen A 1)).toScore := by
  rw [sampleMeter, Meter.score_push]
  exact (G.pushScore t h e k s A _ _ (G.thermometer_pos t A)).symm

omit [VelocityKit.{0}] [Subsingleton (Eval C)] in
theorem sampleMeter_negScore (A : Lab K) :
    (G.sampleMeter t h e k A).negScore =
      (G.sampleFlag t h e k s (anchor N.gen A (-1))).toScore := by
  rw [sampleMeter, Meter.negScore_push]
  exact (G.pushScore t h e k s A _ _ (G.thermometer_neg t A)).symm

theorem marks_of_sampleRay (hr : G.SampleRay t h e k s) (A : Lab K) :
    (G.sampleMeter t h e k A).Marks (G.sampleLine t h e k A) := by
  have : N.Blue := Sound.blue (G := G)
  let L := LForm.base (h.fb (v.formal (G.row t A).bdl))
  have := BT.cat L.Cell
  let f := G.sampleLine t h e k A
  have hl : IsGeoLine f := G.line_sampleLine t h e k A
  have h0 : f 0 = 0 := by unfold f; rw [sampleLine, anchor_zero, sample_zero]
  have hz : N.fiberSun e (0 : State N.gen A) = 0 :=
    dist_eq_zero.mp (by rw [Solar.norm, dist_self])
  have hm (c) : N.fiberSun e (anchor N.gen A c) = anchor _ _ c := by
    rw [anchor, Solar.map_warm, hz]; rfl
  have eq (c u) (hu : 0 ≤ u) :
      (L.velocity (G.sampleFlag t h e k s (anchor N.gen A c))).ray (f 0) u = f (u * c) := by
    rw [h0, ← hr, dilate_anchor _ _ _ hu, hm]
    rfl
  refine ⟨hl, ?_, ?_⟩
  · have he : titsEnd f = L.velocity (G.sampleFlag t h e k s (anchor N.gen A 1)) :=
      Tits.unique (f 0) fun u hu => by rw [hl.end_ray 0 hu, eq _ _ hu, zero_add, mul_one]
    rw [sampleMeter_score G t h e k s, he, IsometryEquiv.symm_apply_apply]
  · have he : titsBack f = L.velocity (G.sampleFlag t h e k s (anchor N.gen A (-1))) :=
      Tits.unique (f 0) fun u hu => by rw [hl.back_ray 0 hu, eq _ _ hu, zero_sub, mul_neg_one]
    rw [sampleMeter_negScore G t h e k s, he, IsometryEquiv.symm_apply_apply]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
