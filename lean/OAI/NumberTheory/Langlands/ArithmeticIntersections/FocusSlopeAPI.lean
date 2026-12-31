module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Aim
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
public import OAI.NumberTheory.Langlands.Degree.Capacity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
# Focusing quotient API

`transfer:focus-slopes`, allowing also convergent widths. Ordinary
degrees and `dAbs` (not divided by multiplier). See
`Arith.DeviationAPI` for integral identification.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {k : KernelSource R G} {w : ℝ} {f : Profile G}

open Classical in
/-- Quotient by a rational kernel (defaults to the whole bundle). -/
def residue (k : KernelSource R G) (w : ℝ) (f : Profile G) : R.Bundle :=
  if h : (k.T w).Rational (k.ker w f) then h.quotBundle else k.T w

omit [BorelSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G] in
lemma residue_eq (h : (k.T w).Rational (k.ker w f)) : k.residue w f = h.quotBundle :=
  dite_eq_left h

lemma RankLaws.rational_iff (hk : k.RankLaws) (hw : 0 ≤ w) :
    (k.T w).Rational (k.ker w f) ↔ k.height w f ≠ ⊤ :=
  Arith.Bundle.d_ne_bot.symm.trans (hk.height_ne_top hw).symm

lemma RankLaws.rank_residue (hk : k.RankLaws) (hw : f.mass ≤ w)
    (h : (k.T w).Rational (k.ker w f)) :
    (k.residue w f).rank = k.mult * f.mass := by
  rw [residue_eq h, ← add_right_inj (a := h.subbundle.rank), ← h.ses.rank]
  change _ = rk (k.ker w f) + _
  rw [hk.source.rank (f.mass_nonneg.trans hw), hk.rk_ker_of_le hw, ← mul_add, sub_add_cancel]

lemma RankLaws.deg_residue (hk : k.RankLaws) (hw : 0 ≤ w)
    (h : (k.T w).Rational (k.ker w f)) :
    (k.residue w f).deg = k.mult * (k.height w f).toReal := by
  rw [residue_eq h, h.quotBundle_deg, (hk.source.neutral hw).deg, zero_sub, neg_eq_iff_eq_neg]
  apply EReal.coe_eq_coe_iff.mp
  rw [EReal.coe_neg, EReal.coe_mul, ← h.d_eq_subbundle, hk.d_ker hw,
    EReal.coe_ennreal_toReal ((hk.rational_iff hw).mp h)]

lemma Aims.rational (hk : k.RankLaws) {ι : Type*} {l : Filter ι} {z : TimeGroup G}
    {v : ι → ℝ} {F : ι → Profile G} (h : k.Aims l v z F) (hw : 0 < w)
    (hv : Tendsto v l (𝓝 w)) :
    ∀ᶠ i in l, (k.T (v i)).Rational (k.ker (v i) (F i)) := by
  filter_upwards [hv.eventually (lt_mem_nhds hw), h.height_ne_top] with i hi hf
  exact (hk.rational_iff hi.le).mpr hf

variable [Arith.Coherent R]

/-- Slope laws. -/
structure FocusSlopeLaws (k : KernelSource R G) : Prop where
  slope {f : Profile G} (hf : LowerSemicontinuous f) {w : ℝ} (hw : 0 ≤ w) :
    (k.T w).degree.capacity (k.ker w f) f.moment = 0
  lower {ι : Type} {l : Filter ι} {z : TimeGroup G} {F : ι → Profile G} {v : ι → ℝ}
    {w : ℝ} (h : k.Aims l v z F) (hw : 0 < w) (hv : Tendsto v l (𝓝 w)) {x : ℝ}
    (hx : x < w * scale z) :
    ∀ᶠ i in l, (k.residue (v i) (F i)).dNeg x = 0

namespace FocusSlopeLaws

variable [T2Space G] [SecondCountableTopology G]

/-- Slope concentration at a focus. -/
lemma concentration (hs : k.FocusSlopeLaws) (hk : k.RankLaws)
    {ι : Type} {l : Filter ι} {z : TimeGroup G} {F : ι → Profile G} {v : ι → ℝ}
    (h : k.Aims l v z F) (hw : 0 < w) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => (k.residue (v i) (F i)).dAbs (w * scale z) / (F i).mass) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun ε hε => ?_⟩
  · filter_upwards [h.mass_pos] with i hi using ha.trans_le
      (div_nonneg (Arith.Bundle.dAbs_nonneg ..) hi.le)
  obtain ⟨c,hc,hc'⟩ := exists_between (div_pos hε (mul_pos (by norm_num : (0:ℝ) < 3) hk.mult_pos))
  have lt : k.mult * ((w * scale z + c) - (w * scale z - c) + c) < ε := by
    rw [show _ + c - (_ - c) + c = 3 * c by ring]
    rw [mul_left_comm, ← mul_assoc]
    exact (lt_div_iff₀' (mul_pos (by norm_num) hk.mult_pos)).mp hc'

  let q := w * scale z
  let x := q - c
  have ht := tendsto_const_nhds (x := k.mult) |>.mul
    ((((hv.mul h.moment_div_mass).add_const c).sub_const x).add_const c)
  filter_upwards [h.cheap hc, h.mass_pos, h.moment_pos, h.mass_lt hv hw, h.rational hk hw hv,
    hs.lower h hw hv (x := x) (sub_lt_self _ hc), ht.eventually (gt_mem_nhds lt)]
    with i hi hm hp hm' hr hneg hi'
  let B := k.residue (v i) (F i)
  let m := (F i).mass
  let a := (F i).moment
  change B.dAbs q / m < ε
  have hrk : B.rank = k.mult * m := hk.rank_residue hm'.le hr
  have hdeg : B.deg ≤ k.mult * (v i * a + c * m) := by
    rw [hk.deg_residue (hm.trans hm').le hr]
    apply mul_le_mul_of_nonneg_left _ hk.mult_pos.le
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans ?_
    rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (hm.trans hm').le hp.le)
      (mul_nonneg hc.le hm.le))]
  have e : B.dAbs x = B.deg - x * B.rank := by
    rw [Arith.Bundle.dAbs, hneg, add_zero]
    exact sub_eq_zero.mp hneg
  have habs := (abs_le.mp (B.dAbs_lipschitz q x)).2
  rw [e, show q - x = c from sub_sub_cancel .., abs_of_pos hc, hrk] at habs

  refine lt_of_le_of_lt ?_ hi'
  change B.dAbs q / m ≤ k.mult * (v i * (a / m) + c - x + c)
  have hm' : m ≠ 0 := hm.ne'
  rw [div_le_iff₀ hm, mul_assoc, add_mul, sub_mul, add_mul, mul_assoc (v i),
    div_mul_cancel₀ _ hm']
  linarith only [hdeg, habs]

end FocusSlopeLaws

end KernelSource

class FocusSlopeAPI : Prop where
  focusSlope {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
      {k : KernelSource R G} (hk : k.Good s m) :
    k.FocusSlopeLaws

namespace KernelSource.Good

export FocusSlopeAPI (focusSlope)

variable [FocusSlopeAPI] {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}

lemma concentration {k : KernelSource R G} (hk : k.Good s m)
    {ι : Type} {l : Filter ι} {z : TimeGroup G} {F : ι → Profile G} {v : ι → ℝ} {w : ℝ}
    (h : k.Aims l v z F) (hw : 0 < w) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => (k.residue (v i) (F i)).dAbs (w * scale z) / (F i).mass) l (𝓝 0) :=
  hk.focusSlope.concentration hk.toRankLaws h hw hv

end KernelSource.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections
