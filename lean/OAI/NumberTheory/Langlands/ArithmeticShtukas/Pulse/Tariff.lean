module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Regret
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveMinimize.MinAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PulseEquity
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarPatch
import OAI.NumberTheory.Langlands.EN.AugCost
import OAI.NumberTheory.Langlands.LMS.ArithMix
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.Score.ScoreBounds
public import OAI.NumberTheory.Langlands.BT.AptAPI
public import OAI.Geometry.Langlands.RelativeDisplacement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric

/-!
# Bound the cut put of a patched bundle via an optimizer
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Geometry.Langlands

open EN ArithmeticIntersections Arith

section
variable [LMS.JTheory.{0}] {V : Type} [Fintype V]

section
variable {C : Ac.{0}} [Tensor C] [Rows C] {A : Row C}

private lemma J_gain {G L : LMS C} [G.Cone] (r : G.Solar L)
    {x : G A} (lo : shift 0 (-1) ≤ x) (hi : x ≤ 0) (z w : L A) :
    r.J x z - r.J x w ≤ gap w z := by
  have k := r.laws.increasing_diff hi (inf_le_right (a := w) (b := z))
  have h := r.laws.increasing_diff lo (inf_le_left (a := w) (b := z))
  rw [r.laws.J_shift_left, r.laws.J_shift_left] at h
  rw [r.laws.J_zero_left, r.laws.J_zero_left] at k h
  rw [gap]
  linarith only [k,h]

variable (D : LMS.ArithSetup C V) [D.G.Cone]

private lemma meter_bound (g : D.Good) (ha : D.Neutral A)
    (q y : ∀ i, D.L i A)
    {x : D.G A} (lo : shift 0 (-1) ≤ x) (hi : x ≤ 0) :
    let fee := gap 0 (D.minimizer (choir D.wt) y) + ∑ i, D.wt i * gap (y i) (q i)
    ↑(-fee) ≤ D.height x - ↑(∑ i, D.wt i * (D.sun i).J x (q i)) := by
  let z := D.minimizer (choir D.wt) y
  have h := g.goodHeight ha
  have sup := (h.isHN_aug (choir_valid h.wt_nonneg) y).support x
  change ↑(-pairing x z) ≤ D.height x -
    ↑(∑ i, D.wt i * (D.sunMap A (.loc i)).J x (y i)) at sup
  rw [show (∑ i, D.wt i * (D.sunMap A (.loc i)).J x (y i)) =
    ∑ i, D.wt i * (D.sun i).J x (y i) by
      exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (D.sunMap_J_eq ..)] at sup
  have l : pairing x z ≤ gap 0 z := by
    have k := J_gain (D.sunAt .gen) lo hi z 0
    rw [(D.sunAt _).laws.J_zero_right, sub_zero,
      ← D.sunMap_J_eq, D.J_gen_eq] at k
    exact k
  have p := Finset.sum_le_sum (s := Finset.univ) fun (i : V) _ =>
    mul_le_mul_of_nonneg_left (J_gain (D.sun i) lo hi (q i) (y i)) (h.wt_nonneg i)
  simp only [mul_sub, Finset.sum_sub_distrib] at p
  dsimp only
  rw [EReal.le_sub_iff_add_le (by simp) (by simp), ← EReal.coe_add] at sup ⊢
  refine (EReal.coe_le_coe_iff.mpr ?_).trans sup
  linarith only [l,p]

end

variable {R : Arith}

omit [LMS.JTheory.{0}] in
private lemma put_of_cost [Coherent R] (B : R.Bundle) (M : ℝ)
    (h : ∀ X, ↑(-M) ≤ B.degree.cost ((Score2.ind X).addConst (-1))) :
    B.put ⊥ ⊤ 0 ≤ M := by
  refine Bundle.put_le B.rational_bot B.rational_top bot_le fun X hx _ _ => ?_
  have total : B.degree.total = B.rd ⊤ := EReal.coe_eq_coe_iff.mp
    (B.degree.coe_total.trans B.rational_top.coe_rd.symm)
  have d : B.degree X = ↑(B.rd X) := hx.coe_rd.symm
  specialize h X
  rw [Degree.cost, Score2.toScore_addConst, Score2.toScore_ind,
    Degree.lovasz_addConst _ (B.degree.admissible_of_bounded (Score.bounded_ind X)),
    Degree.lovasz_ind, d, total,
    ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_le_coe_iff] at h
  linarith only [h]

variable [HaveSun] [Full R] {v : V → R.Place}

theorem patch_put (hv : Pairwise fun i j => (v i).Coprime (v j))
    (g : (R.setup v).Good) (A : Row R.B) (hd : A.dim = 1) (ha : A.bdl.Neutral)
    (q : ∀ i, (v i).Lat A.bdl) (y : ∀ i, (v i).system A) :
    (A.bdl.patch v q Finset.univ).rep.put ⊥ ⊤ 0 ≤
      gap 0 ((R.setup v).minimizer (choir (R.setup v).wt) y) +
      ∑ i, (v i).weight * gap (y i) (q i).pt := by
  refine put_of_cost _ _ fun X => ?_
  let u : A.bdl.Cut := X
  let x := A.ofScore ((Score2.ind u).addConst (-1))
  have lo : shift 0 (-1) ≤ x :=
    shift_mono (show (0 : R.generic A) ≤ A.ofScore (.ind u) from (Score.inRange_ind u).1)
      le_rfl
  have hi : x ≤ 0 := by
    have h := ((Score.inRange_ind u).addConst (-1)).2
    rw [show (1 : ℝ) + -1 = 0 by ring] at h
    exact h
  have p := Bundle.cost_patch_solar (fun i => (v i).canSpec) A q
    (S := Finset.univ) (hv.set_pairwise _) x
  rw [hd, inv_one, EReal.coe_one, one_mul] at p
  exact (meter_bound (R.setup v) g ha (fun i => (q i).pt) y lo hi).trans_eq p.symm

end

/-! ## Gaussian charge tariff -/

open _root_.MeasureTheory ProbabilityTheory

def fog : ℝ := ∫ x : ℝ, max x 0 ∂gaussianReal 0 1

-- Same argument as LightQuiet
lemma fog_pos : 0 < fog := by
  let μ := gaussianReal 0 1
  have : μ.IsOpenPosMeasure :=
    ⟨fun U ho hn => fun e => (ho.measure_pos volume hn).ne'
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero e)⟩
  have i : Integrable (fun x => x) μ :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  exact integral_pos_of_integrable_nonneg_nonzero (μ := μ) (x := 1)
    (continuous_id.max continuous_const) (i.sup (integrable_const _)) (fun _ => le_max_right ..)
    (by norm_num)

private lemma fog_scale {d : ℝ} (hd : 0 ≤ d) :
    ∫ t, max t 0 ∂gaussianReal 0 (d^2).toNNReal = d * fog := by
  have e : Measure.map (fun t : ℝ => d * t) (gaussianReal 0 1) =
      gaussianReal 0 (d^2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
  rw [← e, integral_map (by fun_prop) (by fun_prop), fog, ← integral_const_mul]
  simp_rw [mul_max_of_nonneg _ _ hd, mul_zero]

private def cap (a t : ℝ) := max (-a) (min t a)

private lemma scalar {a r : ℝ} (ha : 0 < a) (t : ℝ) :
    max (r*t - cap a t) 0 ≤ a/2 - cap a t/2 - r * (max t 0 - t) + r^2 / a * t^2 := by
  have p : 0 ≤ r^2 / a * t^2 := by positivity
  have q (x : ℝ) : r*x ≤ a/2 + r^2 / a * x^2 := by
    field_simp
    nlinarith only [sq_nonneg (a - r*x), sq_nonneg (r*x)]
  have l : -a ≤ cap a t := le_max_left ..
  have h : cap a t ≤ a := max_le (by linarith only [ha]) (min_le_right ..)
  rcases le_total 0 t with k|k
  · rw [max_eq_left k]
    have c : 0 ≤ cap a t := le_max_of_le_right (le_min k ha.le)
    apply max_le <;> linarith only [h,c,p,q t]
  · rw [max_eq_right k]
    have c : cap a t ≤ 0 :=
      max_le (by linarith only [ha]) (min_le_of_left_le k)
    apply max_le <;> linarith only [l,c,p,q (-t)]

private lemma cap_mean {a : ℝ} (ha : 0 < a) (v : NNReal) :
    ∫ t, cap a t ∂gaussianReal 0 v = 0 := by
  have cm : Continuous (cap a) := continuous_const.max (continuous_id.min continuous_const)
  have neg (t) : cap a (-t) = -cap a t := by
    unfold cap
    grind
  have h : (∫ t, cap a t ∂gaussianReal 0 v) = ∫ t, cap a (-t) ∂gaussianReal 0 v := by
    symm
    rw [← integral_map (by fun_prop) (cm.aestronglyMeasurable),
      gaussianReal_map_neg, neg_zero]
  simp_rw [neg, integral_neg] at h
  linarith

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X] {o z : X}

omit [MetricSpace X] [BTMetric X] in
private lemma cone_gap (x y : X) : gap y x = ∫ t, max t 0 ∂displacement x y := by
  simpa using (integral_max_displacement x y 0).symm

omit [BTMetric X] in
lemma gap_fog (h : displacement o z = gaussianReal 0 (dist z o ^ 2).toNNReal) :
    gap o z = dist z o * fog := by
  have p := integral_displacement o z
  rw [h, integral_id_gaussianReal] at p
  have k : gap o z = gap z o := by rw [gap, gap, inf_comm]; linarith
  rw [k, cone_gap, h, fog_scale dist_nonneg]

lemma gap_chop_fog [BT.Flat X] (h : displacement o z = gaussianReal 0 (dist z o ^ 2).toNNReal)
    {r a : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : 0 < a) :
    gap (interp o z r) (chop o z a) ≤ a/2 - r * dist z o * fog + (r * dist z o)^2 / a := by
  let f := Ramp.const (-a) ⊔ (Ramp.id ⊓ .const a)
  let g := (0 : Ramp).mix .id r
  have hc : BT.apt o z f = chop o z a := by
    rw [chop, BT.apt_sup, BT.apt_const, BT.apt_inf, BT.apt_id, BT.apt_const, sup_comm]
  rw [cone_gap, BT.interp_eq_apt, ← hc, BT.displacement_apt,
    integral_map (by exact (g.continuous.sub f.continuous).aemeasurable) (by fun_prop)]
  simp_rw [Ramp.mix_apply _ _ hr hr', Ramp.zero_apply, mul_zero, zero_add, Ramp.id_apply]
  change ∫ t, max (r*t - cap a t) 0 ∂displacement o z ≤ _
  let μ := displacement o z
  have it : Integrable (fun t => t) μ := (memLp_displacement ..).integrable (by norm_num)
  have im := it.sup (integrable_const (0:ℝ))
  have ic : Integrable (cap a) μ := (integrable_const _).sup (it.inf (integrable_const _))
  have isq : Integrable (fun x => x^2) μ := (memLp_displacement ..).integrable_sq
  refine (integral_mono (((it.const_mul r).sub ic).sup (integrable_const 0))
    ((((integrable_const _).sub (ic.div_const _)).sub ((im.sub it).const_mul _)).add
      (isq.const_mul _)) (scalar ha)).trans ?_
  change ∫ x, a/2 - cap a x/2 - r * (max x 0 - x) + r^2/a * x^2 ∂μ ≤ _
  rw [integral_add (by
      exact ((integrable_const _).sub (ic.div_const _)).sub ((im.sub it).const_mul _))
      (isq.const_mul _),
    integral_sub (by exact (integrable_const _).sub (ic.div_const _))
      (by exact (im.sub it).const_mul _),
    integral_sub (integrable_const _) (ic.div_const _), integral_div, integral_div,
    integral_const_mul, integral_const_mul, integral_sub (by exact im) it]
  unfold μ
  rw [integral_sq_displacement, ← dist_eq_d₂, dist_comm o z, h, fog_scale dist_nonneg,
    integral_id_gaussianReal, cap_mean ha, integral_const]
  simp only [probReal_univ, one_smul]
  apply le_of_eq; ring

section

variable {V : Type} [Fintype V] {K : LabelKit} {R : Arith} [HaveSun] [Full R]
  {v : V → R.Place} {N : Sky K R}
  (G : GLift N) [G.Good] {A : Lab K}
  (hv : Pairwise fun i j => (v i).Coprime (v j))
  (y : ∀ i, State (N.loc (v i)) A)

include hv

private lemma combine_gap :
    gap 0 ((R.setup v).minimizer (choir (R.setup v).wt)
      (fun i => G.loc 1 (v i) (y i))) = dist (combine (N.world v) y) 0 * fog := by
  let x : State N.gen A := combine (N.world v) y
  have h : (choir (N.world v).wt).Valid (N.world v).wt := choir_valid fun i => (v i).weight_pos.le
  have k := G.mapsMin v hv 1 h y
  change G.gen 1 x = (R.setup v).minimizer (choir (R.setup v).wt)
    (fun i => G.loc 1 (v i) (y i)) at k
  have d : dist (G.gen 1 x) 0 = dist x 0 := by
    simpa using (G.gen 1).dist_eq x 0
  rw [← k, gap_fog, d]
  simpa [d, dist_comm x] using G.genLaw 1 0 x

lemma tariff [LMS.JTheory.{0}] [BT.AptAPI.{0}]
    (g : (R.setup v).Good) (z : ∀ i, (v i).system (G.row 1 A)) {r a : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : 0 < a)
    (hz : ∀ i, displacement 0 (z i) = gaussianReal 0 (dist (z i) 0 ^ 2).toNNReal)
    (hy : ∀ i, G.loc 1 (v i) (y i) = interp 0 (z i) r)
    (q : ∀ i, (v i).Lat (G.row 1 A).bdl) (hq : ∀ i, (q i).pt = chop 0 (z i) a)
    {D : ℝ} (hd : ∀ i, dist (y i) 0 = D) :
    ((G.row 1 A).bdl.patch v q Finset.univ).rep.put ⊥ ⊤ 0 ≤
      (∑ i, (v i).weight) * (a/2 + D^2/a) - fog * regret (N.world v) y := by
  refine (patch_put hv g _ (G.dim ..) (G.neutral ..) q
    (fun i => G.loc 1 (v i) (y i))).trans ?_

  have k (i) :
      gap (G.loc 1 (v i) (y i)) (q i).pt ≤ a/2 - dist (y i) 0 * fog + D^2/a := by
    let := BTMetric.rankCC ((v i).system (G.row 1 A))
    let := BT.AptAPI.flat ((v i).system (G.row 1 A))
    have n : r * dist (z i) 0 = dist (y i) 0 := by
      have n := (G.loc 1 (v i)).dist_eq (y i) 0
      rw [hy, Print.map_zero, dist_interp_left _ _ hr hr', dist_comm 0] at n
      simpa using n
    rw [hy, hq, ← hd i, ← n]
    exact gap_chop_fog (hz i) hr hr' ha
  simp_rw [hd] at k
  refine (add_le_add (combine_gap G hv y).le (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (k i) (v i).weight_pos.le)).trans ?_
  rw [← Finset.sum_mul, regret]
  have hw : ∑ i, (N.world v).wt i * dist (y i) 0 = (∑ i, (v i).weight) * D := by
    simp_rw [hd, ← Finset.sum_mul]
  rw [hw]
  exact le_of_eq (by ring)

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
