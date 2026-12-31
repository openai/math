module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Transfer
import OAI.NumberTheory.Langlands.DiffLaw
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.Probability.Langlands.Call

/-! # A pulse yields a beam -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands Probability.Langlands

open ArithmeticIntersections _root_.Filter _root_.Topology
open scoped Ac
open Measurements ProbabilityTheory
open scoped NNRat

section

variable {A B : Type} [CompleteLattice A] [Ranked A] [CutOK A]
    [CompleteLattice B] [Ranked B] [CutOK B]

private lemma swap_of_calls (x y : Score2 A) (v : NNReal)
    (h : ∀ k, gap y (shift x k) = callPayoff (gaussianReal 0 v) k) :
    x.diffLaw y = gaussianReal 0 v := by
  have hi : MeasureTheory.Integrable id (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have e : y.diffLaw x = gaussianReal 0 v := by
    refine measure_ext_of_callPayoff (Score.integrable_diffLaw y.l2.l1 x.l2.l1) hi ?_
    intro k
    rw [Score.callPayoff_diffLaw y.l2.l1 x.l2.l1, ← h, gap_eq]
    rfl
  rw [← Score.map_neg_diffLaw, e, gaussianReal_map_neg, neg_zero]

private lemma half (x y p : Score2 A) {d : ℝ} (hd : dist x y = d)
    (hx : dist x p = d/2) (hy : dist y p = d/2) : interp x y (1/2) = p := by
  refine (eq_interp (by norm_num) (by norm_num) ?_ ?_).symm
  · rw [hd, dist_comm, hx]; linarith
  · rw [hd, dist_comm, hy]; linarith

private lemma combine_of_dist (f : RankHom A B) (hf : f.scale = 1)
    (x y : Score2 A) (z p : Score2 B) (d : ℝ)
    (hd : dist x y = d)
    (hx : dist (f.mapScore2 x) p = d/2)
    (hy : dist (f.mapScore2 y) p = d/2)
    (hz : dist 0 z = d)
    (h₀ : dist 0 p = d/2)
    (h₁ : dist z p = d/2) :
    f.mapScore2 (x+y) = z := by
  have e : f.mapScore2 (x+y) = f.mapScore2 x + f.mapScore2 y :=
    Score2.toScore_injective (f.mapScore_add _ _)
  have hd' : dist (f.mapScore2 x) (f.mapScore2 y) = d := by
    rw [f.dist_mapScore2, hf, Real.sqrt_one, one_mul, hd]
  rw [e, ← Score2.coneAdd_eq, coneAdd, half _ _ _ hd' hx hy, ← half _ _ _ hz h₀ h₁,
    interp_zero_left _ (by norm_num) (by norm_num), dilate_dilate _ (by norm_num) (by norm_num),
    show (2:ℝ)*(1/2) = 1 by norm_num, one_dilate]

end

variable [LMS.RevalueAPI.{0}] [Serre.Available.{0}]
    {I J : Type} {c : Clock I} {V : UFrame J}
    {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [QLinear C]
    {K : Ribbon C} {hK : Tempered K}
    {R : Arith} [R.Full] {v : R.Place} {e : v.Eval}
    {s : Loom c.U V C e} {p : Pack s}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


namespace Pulse

variable (P : Pulse c K hK p E) (S : Station s)
local notation "Ω" => bean c K hK
local notation "F" => Frame.obs c K hK
local notation "q" => Spool.q c.U C
local notation "W" => S.sys p
local notation "on" a:max => q (Bean.X a)

def beamX (t : ℚ≥0) (y : E) : Score2 ((W).pred (on (Ω t))) :=
  S.give p (P.tip S.w t y)

lemma beam_zero (t : ℚ≥0) : P.beamX S t 0 = 0 := by rw [beamX, P.tip_zero, S.give_zero]

lemma beam_dist (t : ℚ≥0) (y z : E) :
    dist (P.beamX S t y) (P.beamX S t z) = radius t (y - z) := by
  rw [beamX, beamX, S.give_dist, P.tip_dist]

lemma beam_rad (t : ℚ≥0) (y : E) : dist 0 (P.beamX S t y) = radius t y := by
  rw [dist_comm, ← P.beam_zero, P.beam_dist, sub_zero]

def first (t t' : ℚ≥0) (y : E) : Score2 ((W).pred (on (Ω t * Ω t'))) :=
  ((W).rankCyl (on (Ω t'))).mapScore2 (P.beamX S t y)

def second (t t' : ℚ≥0) (y : E) : Score2 ((W).pred (on (Ω t * Ω t'))) :=
  ((W).rankLCyl (on (Ω t))).mapScore2 (P.beamX S t' y)

variable (t t' : ℚ≥0) (y z : E)

lemma first_eq : P.first S t t' y = S.give p (P.port S.w t t' y) :=
  S.give_cyl p (P.tip S.w t y) (Ω t')

lemma second_eq : P.second S t t' y = S.give p (P.star S.w t t' y) :=
  S.give_lcyl p (Ω t) (P.tip S.w t' y)

lemma beam_orth : dist (P.first S t t' y) (P.second S t t' z) =
    √(varSq t y + varSq t' z) := by
  rw [P.first_eq, P.second_eq, S.give_dist, P.tip_orth]

private lemma beam_swap : (P.first S t t y).diffLaw (P.second S t t y) =
    gaussianReal 0 (2 * varSq t y).toNNReal := by
  refine swap_of_calls _ _ _ fun k => ?_
  rw [P.first_eq, P.second_eq, ← S.give_shift, S.give_gap, P.tip_call]

lemma beam_combine (i : IsoA (on (Ω t * Ω t')) (on (Ω (t+t'))))
    (h : (q).map (P.join t t').f = i.hom) :
    ((W).rankIso i).mapScore2 (P.first S t t' y + P.second S t t' y) =
      P.beamX S (t+t') y := by
  have half : radius (t+t') ((1/2 : ℝ) • y) = radius (t+t') y / 2 := by
    rw [radius_smul, abs_of_pos (by norm_num)]; ring
  refine combine_of_dist _ rfl _ _ _ (P.beamX S (t+t') ((1/2 : ℝ) • y))
    (radius (t+t') y) ?_ ?_ ?_ (P.beam_rad ..) ((P.beam_rad ..).trans half) ?_
  · rw [P.beam_orth, radius, varSq_add]
  · rw [P.first_eq, S.give_spin p _ _ h, beamX, S.give_dist]
    exact (P.tip_join ..).1
  · rw [P.second_eq, S.give_spin p _ _ h, beamX, S.give_dist]
    exact (P.tip_join ..).2
  · have h := sub_smul (1:ℝ) (1/2) y
    rw [one_smul, show (1:ℝ)-1/2 = 1/2 by norm_num] at h
    rw [P.beam_dist, ← h, half]


def beam : Beam F E W where
  x := P.beamX S
  zero := P.beam_zero S
  dist_sq t y z := by
    rw [Clock.duration_binary]
    exact (congrArg (· ^ 2) (P.beam_dist S t y z)).trans
      ((radius_sq ..).trans (by rw [dist_eq_norm, varSq]))
  orth t t' y z := by
    rw [Clock.duration_binary, Clock.duration_binary]
    exact (congrArg (· ^ 2) (P.beam_orth S t t' y z)).trans
      (Real.sq_sqrt (add_nonneg (varSq_nonneg ..) (varSq_nonneg ..)))
  swap t y := by rw [Clock.duration_binary]; exact P.beam_swap S t y
  combine t t' := by
    obtain ⟨i, h⟩ := P.glowing t t'
    exact ⟨i, fun y => P.beam_combine S t t' y (((F).mul _ _).trans i.toIsoA) h⟩
  invariant t y a m hm := by
    obtain ⟨g, -, h, fix⟩ := P.tip_gate S.w t y m hm
    have r := S.spin_ge p g (P.tip S.w t y) a
    rw [h, fix] at r
    exact le_of_eq r

include P S in
lemma light : HasLight C E :=
  ⟨I, c, K, hK, S.w.H.D, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, S.G, S.scales, S.obj p, S.mass p, ⟨P.beam S⟩⟩

end Pulse
end OAI.ArithmeticGeometry.Langlands.LAND.Local
