module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Ledger.Load
import OAI.NumberTheory.Langlands.ScoreAlgebra
public import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Two-source augmented degree
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS

open scoped NNReal ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable (D : Degree L) (x y : Score2 L) (ρ k : ℝ≥0)

def Augment := k⁻¹ • ((D + x.degree) + (y.scale ρ).degree)

namespace Augment

variable [Degree.GridAPI.{0}]

lemma l2 (h : D.hn.L2) : (Augment D x y ρ k).hn.L2 := by
  have := (Degree.pf _ ((D.pf h).tilt_l2 x)).tilt_l2 (y.scale ρ)
  exact (Degree.pf _ this).smul_l2 k⁻¹

lemma dom (h : D.hn.L2) (hk : 0 < k) :
    (Augment D x y ρ k).potential.dom = D.potential.dom := by
  have f := Degree.pf _ ((D.pf h).tilt_l2 x)
  have g := Degree.pf _ (f.tilt_l2 (y.scale ρ))
  rw [Augment, (g.scale (inv_pos.mpr hk)).1]
  exact (f.tilt_dom _).trans ((D.pf h).tilt_dom _)

lemma val (h : D.hn.L2) (hk : 0 < k) {w} (hw : w ∈ D.potential.dom) :
    k * (Augment D x y ρ k).potential w = D.potential w + pairing x w + ρ * pairing y w := by
  have f := Degree.pf _ ((D.pf h).tilt_l2 x)
  have g := Degree.pf _ (f.tilt_l2 (y.scale ρ))
  have hw' := (dom D x y ρ k h hk).symm ▸ hw
  rw [Augment, (g.scale (inv_pos.mpr hk)).2 hw']
  change (k:ℝ) * ((k⁻¹:ℝ≥0) * (D+x.degree+(y.scale ρ).degree).potential w) = _
  rw [NNReal.coe_inv, mul_inv_cancel_left₀ (show (k:ℝ) ≠ 0 from (show 0 < (k:ℝ) from hk).ne'),
    f.tilt_val _ ((D.pf h).tilt_dom x |>.symm ▸ hw), (D.pf h).tilt_val _ hw,
    x.pairing_eq, y.pairing_eq, Score2.toScore_scale, Score.scale_pair _ _ ρ.coe_nonneg]

variable [Degree.EnergyAPI.{0}]

private lemma scale_regular (c : ℝ≥0) {i} (hi : D.Regular i) : (c • D).Regular i := by
  have aux (a b : L) (h : a ≤ b) (ha : D.Regular a) (hb : D.Regular b) :
      (c • D).sliceEnergy h < ⊤ := by
    rw [(c • D).sliceEnergy_eq _ (D.smul_finite ha.finite _) (D.smul_finite hb.finite _),
      D.slice'_smul _ ha.finite hb.finite _, Degree.energy_lt_top]
    exact (Degree.pf _ (ha.hn_slice hb h)).smul_l2 _
  exact (c • D).regular_iff.mpr ⟨aux _ _ _ (D.ef.regular_bot.mpr hi.hn_l2) hi,
    aux _ _ _ hi (D.ef.regular_top.mpr hi.hn_l2)⟩

private lemma scale_iff (c : ℝ≥0) (hc : 0 < c) (i) :
    (c • D).Regular i ↔ D.Regular i := by
  refine ⟨fun h => ?_, scale_regular _ _⟩
  simpa [smul_smul, hc.ne'] using scale_regular _ c⁻¹ h

lemma regular (h : D.hn.L2) (hk : 0 < k) (i) :
    (Augment D x y ρ k).Regular i ↔ D.Regular i := by
  rw [Augment, scale_iff _ _ (inv_pos.mpr hk), Degree.regular_tilt _ ((D.pf h).tilt_l2 x),
    Degree.regular_tilt _ h]

omit [Degree.GridAPI] [Degree.EnergyAPI] [Ranked L] [CutOK L] in
private lemma gt_scale (F : Score L) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (F.scale r).gt t = F.gt (t/r) := by
  erw [Score.scale, Score.gt_map]
  simp only [max_eq_left hr.le, Score.gt, div_lt_iff₀' hr]

omit [Degree.GridAPI] [Degree.EnergyAPI] in
lemma slice_scale {i j : L} (h : i ≤ j) (F : Score L) {r : ℝ} (hr : 0 ≤ r) :
    (F.scale r).slice h = (F.slice h).scale r := by
  rcases hr.eq_or_lt with e|hr
  · rw [← e, Score.scale_zero, Score.scale_zero]
    apply Score.ext; funext t
    change ((Score.constant 0).slice h).ge t = (Score.constant 0).ge t
    simp only [Score.ge_slice,Score.ge_constant]
    split <;> ext <;> simp [sup_eq_left.mpr h]
  apply Score.ext_gt
  intro t
  rw [Score.gt_slice,gt_scale _ hr,gt_scale _ hr,Score.gt_slice]


lemma slice {i j} (h : i ≤ j) (hi : D.Regular i) (hj : D.Regular j) :
    (Augment D x y ρ k).slice' h =
      Augment (D.slice' h) (x.slice2 h) (y.slice2 h) ρ k := by
  have ai := (D.regular_tilt hi.hn_l2 x i).mpr hi
  have aj := (D.regular_tilt hi.hn_l2 x j).mpr hj
  have bi := (Degree.regular_tilt _ ai.hn_l2 (y.scale ρ) i).mpr ai
  have bj := (Degree.regular_tilt _ ai.hn_l2 (y.scale ρ) j).mpr aj
  rw [Augment, Degree.slice'_smul _ h bi.finite bj.finite,
    Degree.slice_tilt _ h ai.finite aj.finite, Degree.slice_tilt _ h hi.finite hj.finite,
    Score2.toScore_scale, slice_scale h _ ρ.coe_nonneg]
  rfl

