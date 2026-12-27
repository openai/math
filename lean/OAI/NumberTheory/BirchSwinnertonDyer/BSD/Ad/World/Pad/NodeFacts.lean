module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Clip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.ShearCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.ApiClip

/-!
# Node calculus

Complex Maxwell symmetry, shear and scaling speed.
See `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Basic` for conventions.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix
open scoped ComplexConjugate

variable {S : World} {I J : Span} {x y z w : S.Pad I (Fin 2)} {K L : ℝ}

/-! ## Speed -/

/-- Shear estimates dilate. -/
lemma SPD.dilate_dilate (h : x.SPD y K) (s t : ℝ) :
    (x.dilate s).SPD (y.dilate t) (K * Real.exp (s - t)) := by
  intro a
  rw [shearCost_dilate, ← rMul_smul]
  exact (h _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc])

lemma SPD.dilate (h : x.SPD y K) (t : ℝ) :
    (x.dilate t).SPD (y.dilate t) K := by
  simpa only [sub_self, Real.exp_zero, mul_one] using h.dilate_dilate t t

lemma SPD.clip (h : x.SPD y K) (hj : J ≤ I) :
    (x.clip hj).SPD (y.clip hj) K :=
  fun a => (shearCost_clip ..).trans (h a)

lemma SPD.bar (h : x.SPD y K) : x.bar.SPD y.bar K := by
  intro a
  have hm : rConj * rMul (conj a) = rMul a * rConj := by
    rw [rConj_mul_rMul, starRingEnd_self_apply]
  rw [Pad.bar, Pad.bar, shearCost_frame x y rConj_det rConj_det hm]
  exact (h _).trans_eq (by rw [RCLike.norm_conj])

lemma PairSPD.dilate (h : x.PairSPD y K) (t : ℝ) :
    (x.dilate t).PairSPD (y.dilate t) K :=
  ⟨h.1.dilate t, h.2.dilate t⟩

lemma PairSPD.clip (h : x.PairSPD y K) (hj : J ≤ I) :
    (x.clip hj).PairSPD (y.clip hj) K :=
  ⟨h.1.clip hj, h.2.clip hj⟩

lemma PairSPD.bar (h : x.PairSPD y K) : x.bar.PairSPD y.bar K :=
  ⟨h.1.bar, h.2.bar⟩

lemma Speed.dilate (h : x.Speed K) (t : ℝ) : (x.dilate t).Speed K := by
  intro u
  rw [dilate_dilate, add_comm, ← dilate_dilate, dist_dilate]
  exact h _

/-! ## Speed through comparators -/

lemma SPD.from_low (h : x.SPD y K) (g : z.SPD y L) :
    (x.low z).SPD y (K + L) := by
  intro a
  rw [add_mul]
  exact (shearCost_from_low ..).trans (add_le_add (h a) (g a))

lemma SPD.to_high (h : x.SPD y K) (g : x.SPD z L) :
    x.SPD (y.high z) (K + L) := by
  intro a
  rw [add_mul]
  exact (shearCost_to_high ..).trans (add_le_add (h a) (g a))

lemma SPD.from_high_left (h : x.SPD y K) (z : S.Pad I (Fin 2)) :
    (x.high z).SPD y K :=
  fun a => (shearCost_from_high_left ..).trans (h a)

lemma SPD.from_high_right (h : x.SPD y K) (z : S.Pad I (Fin 2)) :
    (z.high x).SPD y K :=
  fun a => (shearCost_from_high_right ..).trans (h a)

lemma SPD.to_low_left (h : x.SPD y K) (z : S.Pad I (Fin 2)) :
    x.SPD (y.low z) K :=
  fun a => (shearCost_to_low_left ..).trans (h a)

lemma SPD.to_low_right (h : x.SPD y K) (z : S.Pad I (Fin 2)) :
    x.SPD (z.low y) K :=
  fun a => (shearCost_to_low_right ..).trans (h a)

lemma SPD.low (h : x.SPD y K) (g : z.SPD w L) :
    (x.low z).SPD (y.low w) (K + L) :=
  (h.to_low_left _).from_low (g.to_low_right _)

lemma SPD.high (h : x.SPD y K) (g : z.SPD w L) :
    (x.high z).SPD (y.high w) (K + L) :=
  (h.from_high_left _).to_high (g.from_high_right _)

lemma PairSPD.low (h : x.PairSPD y K) (g : z.PairSPD w L) :
    (x.low z).PairSPD (y.low w) (K + L) :=
  ⟨h.1.low g.1, h.2.low g.2⟩

lemma PairSPD.high (h : x.PairSPD y K) (g : z.PairSPD w L) :
    (x.high z).PairSPD (y.high w) (K + L) :=
  ⟨h.1.high g.1, h.2.high g.2⟩

lemma PairSPD.from_low (h : x.PairSPD y K) (g : z.PairSPD y L) :
    (x.low z).PairSPD y (K + L) :=
  ⟨h.1.from_low g.1, (h.2.to_low_left _).mono (le_add_of_nonneg_right g.nonneg)⟩

lemma PairSPD.from_high (h : x.PairSPD y K) (g : z.PairSPD y L) :
    (x.high z).PairSPD y (K + L) :=
  ⟨(h.1.from_high_left _).mono (le_add_of_nonneg_right g.nonneg), h.2.to_high g.2⟩

/-! ## Self bounds -/

/-- A scalar label action factors through its magnitude on a phase-fixed node. -/
lemma Node.shearCost_norm (h : x.Node) (y : S.Pad I (Fin 2)) (a : ℂ) :
    x.shearCost (rMul a) y = x.shearCost (‖a‖ • 1) y := by
  by_cases ha : a = 0
  · rw [ha, rMul_zero, norm_zero, zero_smul]
  let b : ℂ := a / ‖a‖
  have hb : ‖b‖ = 1 := by simp [b, ha]
  have hm : rMul a = (‖a‖ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * rMul b := by
    rw [← rMul_ofReal, ← rMul_mul]
    simp [b, mul_div_cancel₀, ha]
  have nz : b ≠ 0 := norm_ne_zero_iff.mp (hb.symm ▸ one_ne_zero)
  rw [hm, ← shearCost_source x y (rMul_det nz), ← Pad.phase, h.phase b hb]

lemma Node.spd (h : x.Node) (l : x.Local) : x.SPD x 2 := by
  intro a
  rw [h.shearCost_norm]
  apply (h.round.shearCost_scalar l _).trans
  rw [abs_of_nonneg (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)

lemma Node.speed (h : x.Node) (l : x.Local) : x.Speed 2 := by
  intro t
  apply (h.round.speed l _).trans_eq
  rw [show (2:ℝ) * Fintype.card (Fin 2) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ## Nodes -/

open CAT

lemma Node.act_phase (h : x.Node) (a : ℂ) (ha : ‖a‖ = 1) :
    x.act (rMul a) = x := h.phase _ ha

lemma isClosed_node : IsClosed {x : S.Pad I (Fin 2) | x.Node} := by
  have rep : {x : S.Pad I (Fin 2) | x.Node} =
      {x | x.Round} ∩ ⋂ a : ℂ, ⋂ _ : ‖a‖ = 1, {x | x.act (rMul a) = x} := by
    ext x
    simp only [_root_.Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.round, h.phase⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [rep]
  exact isClosed_round.inter (isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_eq (isometry_act _).continuous continuous_id)

lemma Node.mix (hx : x.Node) (hy : y.Node) (t : ℝ) :
    (mix t x y).Node := by
  refine ⟨hx.round.mix hy.round t, fun a ha => ?_⟩
  rw [Pad.phase, (isometry_act _).catMix, hx.act_phase _ ha, hy.act_phase _ ha]

lemma Node.clip (h : x.Node) (hj : J ≤ I) : (x.clip hj).Node := by
  refine ⟨h.round.clip hj, fun a ha => ?_⟩
  rw [Pad.phase, act_clip, h.act_phase _ ha]

lemma Node.dilate (h : x.Node) (t : ℝ) : (x.dilate t).Node := by
  refine ⟨h.round.dilate t, fun a ha => ?_⟩
  rw [Pad.phase, dilate_act, h.act_phase _ ha]

lemma Node.low (hx : x.Node) (hy : y.Node) : (x.low y).Node := by
  refine ⟨hx.round.low hy.round, fun a ha => ?_⟩
  rw [Pad.phase, act_low, hx.act_phase _ ha, hy.act_phase _ ha]

lemma Node.high (hx : x.Node) (hy : y.Node) : (x.high y).Node := by
  refine ⟨hx.round.high hy.round, fun a ha => ?_⟩
  rw [Pad.phase, act_high, hx.act_phase _ ha, hy.act_phase _ ha]

lemma Node.phase_norm (hx : x.Node) (a : ℂ) (ha : a ≠ 0) :
    x.phase a = x.dilate (Real.log ‖a‖) := by
  let b : ℂ := a / ‖a‖
  have hb : ‖b‖ = 1 := by simp [b, ha]
  have bn : b ≠ 0 := norm_ne_zero_iff.mp (hb.symm ▸ one_ne_zero)
  have hm : rMul a = (Real.exp (Real.log ‖a‖) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * rMul b := by
    rw [Real.exp_log (norm_pos_iff.mpr ha), ← rMul_ofReal, ← rMul_mul]
    simp [b, mul_div_cancel₀, ha]
  rw [Pad.phase, Pad.dilate, hm, act_mul (exp_det _) (rMul_det bn), hx.act_phase _ hb]

lemma Node.bar (h : x.Node) : x.bar.Node := by
  refine ⟨h.round.act _, fun a ha => ?_⟩
  have ha' : ‖conj a‖ = 1 := by simpa using ha
  have hm : rMul a * rConj = rConj * rMul (conj a) := by
    rw [rConj_mul_rMul, starRingEnd_self_apply]
  have nz : a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero)
  rw [Pad.phase, Pad.bar, ← act_mul (rMul_det nz) rConj_det, hm,
    act_mul rConj_det (rMul_det (by simpa)), h.act_phase _ ha']

lemma Local.bar (h : x.Local) : x.bar.Local := h.act _

lemma Speed.bar (h : x.Speed K) : x.bar.Speed K := by
  intro t
  rw [Pad.bar, ← dilate_act, dist_act]
  exact h t

section
variable (x y)

@[simp] lemma bar_bar : x.bar.bar = x := by
  unfold bar
  rw [← act_mul rConj_det rConj_det, rConj_sq, act_one]

lemma dist_bar : dist x.bar y.bar = dist x y := dist_act ..

lemma mix_bar (t : ℝ) : mix t x.bar y.bar = (mix t x y).bar :=
  ((isometry_act _).catMix ..).symm

lemma low_bar : x.bar.low y.bar = (x.low y).bar := (act_low ..).symm

lemma high_bar : x.bar.high y.bar = (x.high y).bar := (act_high ..).symm

lemma bar_dilate (t : ℝ) : x.bar.dilate t = (x.dilate t).bar := (dilate_act ..).symm

lemma bar_clip (hj : J ≤ I) : x.bar.clip hj = (x.clip hj).bar := (act_clip ..).symm

end

section
variable {x' : S.Pad I Unit}

lemma Round.node_double (h : x'.Round) : x'.double.Node := by
  refine ⟨(h.ten h).perm _, fun a ha => ?_⟩
  have hm : rMul a = reindex twinUnit twinUnit (rotPair Unit a.re a.im) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rMul, reindex_apply, twinUnit, rotPair]
  have ha' : a.re^2 + a.im^2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, ha]
    norm_num
  rw [phase, double, hm, act_reindex, h _ _ ha']

lemma Round.bar_double (h : x'.Round) : x'.double.bar = x'.double := by
  have hm : rConj = reindex twinUnit twinUnit (blockSum (1 : Matrix Unit Unit ℝ) (-1)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rConj, reindex_apply, twinUnit, blockSum]
  rw [bar, double, hm, act_reindex, act_blockSum (by simp) (by simp),
    act_one, h.act_neg_one]

lemma Local.double (h : x'.Local) : x'.double.Local := (h.ten h).perm _

end

/-! ## Tuple action -/

variable {α : Type} [Fintype α] [DecidableEq α]
variable (p q : S.Pad I (α × Fin 2)) {g h : Matrix α α ℂ}

@[simp] lemma turn_one : p.turn 1 = p := by rw [turn, labels_one, act_one]

lemma turn_mul (hg : IsUnit g) (hh : IsUnit h) :
    p.turn (g * h) = (p.turn h).turn g := by
  unfold turn
  rw [labels_mul, act_mul (labels_det hg) (labels_det hh)]

lemma dist_turn (g : Matrix α α ℂ) : dist (p.turn g) (q.turn g) = dist p q := dist_act ..

lemma turn_inv_turn (hg : IsUnit g) : (p.turn g).turn g⁻¹ = p := by
  rw [← turn_mul _ (SqMat.inv hg) hg, SqMat.inv_mul hg, turn_one]

lemma turn_turn_inv (hg : IsUnit g) : (p.turn g⁻¹).turn g = p := by
  rw [← turn_mul _ hg (SqMat.inv hg), SqMat.mul_inv hg, turn_one]

variable {p}

lemma Local.turn (hp : p.Local) (g : Matrix α α ℂ) : (p.turn g).Local := hp.act _

lemma Round.turn (hp : p.Round) (g : Matrix α α ℂ) : (p.turn g).Round := hp.act _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad
