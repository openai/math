module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment
public import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Side
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment.Gems
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment.Window.Fusion
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment.MomentCalc
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Probe
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Measures

/-!
# Firing one side

The tensor regularization argument, using the moment bounds to get a rank.
MS: price:trims:moment.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac
namespace Trim
open Entropy Entropy.Moment

variable {C : Ac.{0}} [Tensor C]

@[expose] public section

/-- Proposed trim to a right suffix. -/
structure Step (w : ℝ) (r s : Rank C) : Prop where
  pos : 0 < w
  le_one : w ≤ 1
  dim : s.dim = r.dim
  covers : Covers r w s.quoted
  moment {X Y} (f : Mor X Y) : (s.val f : ℝ) ≤ M r w⁻¹ f

end

open Real MeasureTheory Filter Topology

variable (r : Rank C) {p : ℝ} (hp : 1 ≤ p) {X Y Z : C}
include hp

-- The moments fit the abstract convergence and expansion argument
-- in Entropy.Moment.Window.Fusion, applied on the diamond monoid of arrows.
private def fire : Window (Gem C) where
  upper := Quotient.lift (fun b => M r p b.arr) (fun _ _ h => h _ (M_diamond r hp))
  lower := Quotient.lift (fun b => m r p b.arr) (fun _ _ h => by
    unfold m
    congr 1
    apply Set.image_congr
    intro a ha
    exact congrArg (_ * ·) (h _ (diamond_tail r ha.1.le)))
  nn x := pure x (fun f => m_nn r f hp)
  le x := pure x (fun f =>
    (le_mul_of_one_le_left (m_nn r f hp) hp).trans (sandwich r f hp))
  sub x y := pure x fun f => pure y fun g => M_le_mul r f g hp
  sup x y := pure x fun f => pure y fun g => m_mul_le r f g hp
  gap x := pure x fun f => ⟨p, r.val f, zero_lt_one.trans_le hp,
    fun n hn => by rw [← gem_pow]; exact rate _ _ hp n hn⟩

private def q (f : Mor X Y) := (fire r hp).value (gem f)

private lemma small (f : Mor X Y) : q r hp f ≤ M r p f :=
  (fire r hp).value_le _

private lemma limit (f : Mor X Y) :
    Tendsto (fun n => rt n (M r p (powArr f n))) atTop (𝓝 (q r hp f)) := by
  refine ((fire r hp).limits (gem f)).1.congr (fun n => ?_)
  rw [← gem_pow]
  rfl

omit hp in
public lemma compose_pow (f : Mor X Y) (g : Mor Y Z) (n : ℕ) :
    powArr (f ≫ₐ g) n = powArr f n ≫ₐ powArr g n := by
  induction n with
  | zero => exact (Mor.aid_seq _).symm
  | succ n ih =>
    change (f ≫ₐ g) ⊗ₐ powArr (f ≫ₐ g) n = (f ⊗ₐ powArr f n) ≫ₐ (g ⊗ₐ powArr g n)
    rw [tMap_seq_tMap, ih]

private lemma dim_eq (X : C) : q r hp (aid X) = r.dim X := by
  refine tendsto_nhds_unique (limit r hp _) (tendsto_const_nhds.congr' ?_)
  have idpow n : powArr (aid X) n = aid (powObj X n) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg (aid X ⊗ₐ ·) ih).trans (tMap_aid ..)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [idpow, M, law_id, integral_smul_measure, integral_dirac, show ((1 : unitInterval) : ℝ) = 1 from rfl,
    one_rpow, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one,
    dim_pow, rt_pow (by positivity) hn]

private lemma unit_eq : q r hp (aid (tUnit C)) = 1 := by
  rw [dim_eq]
  exact cost_unit r

private def rank : Rank C where
  val f := ⟨q r hp f, (fire r hp).zero_le _⟩
  zero _ _ := NNReal.eq (le_antisymm ((small _ hp _).trans_eq ((M_diamond r hp).zero ..))
    ((fire r hp).zero_le _))
  seq_left f g := NNReal.coe_le_coe.mp <|
    le_of_tendsto_of_tendsto' (limit r hp _) (limit r hp _) (fun n => by
      rw [compose_pow]
      exact rt_le (M_nn ..) ((M_diamond r hp).post ..))
  seq_right f g := NNReal.coe_le_coe.mp <|
    le_of_tendsto_of_tendsto' (limit r hp _) (limit r hp _) (fun n => by
      rw [compose_pow]
      exact rt_le (M_nn ..) ((M_diamond r hp).pre ..))
  block f g := NNReal.eq ((fire r hp).block _ _ _ (fun t => pure t fun k =>
    (shifted (M_diamond r hp) k).block f g) (unit_eq r hp))
  unit := NNReal.eq (unit_eq r hp)
  mul f g := NNReal.eq ((fire r hp).mul (gem f) (gem g))

private lemma step : Step p⁻¹ r (rank r hp) where
  pos := inv_pos.mpr (zero_lt_one.trans_le hp)
  le_one := inv_le_one_of_one_le₀ hp
  dim := funext fun X => NNReal.eq (dim_eq r hp X)
  covers {X Y} f := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow]
    have ip := inv_nonneg.mpr (zero_le_one.trans hp)
    apply ge_of_tendsto (((limit r hp f).rpow_const (.inr ip)).const_mul _)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := M_mean r (powArr f n) hp
    rw [cost_pow, dim_pow, ← Real.rpow_pow_comm (by positivity)] at h
    have := M_nn r (powArr f n) p
    rw [← pow_le_pow_iff_left₀ (by positivity) (by unfold rt; positivity) hn.ne',
      mul_pow, rt, Real.rpow_pow_comm (Real.rpow_nonneg (M_nn ..) _),
      Real.rpow_inv_natCast_pow (M_nn ..) hn.ne']
    exact h
  moment f := by rw [inv_inv]; exact small ..

omit hp in
public lemma exists_step {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) : ∃ s, Step w r s := by
  have h := step r ((one_le_inv₀ hw).mpr hw')
  rw [inv_inv] at h
  exact ⟨_, h⟩

end Trim

end OAI.NumberTheory.Langlands.BlochKato.Price
