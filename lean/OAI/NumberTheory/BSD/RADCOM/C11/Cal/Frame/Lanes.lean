module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Frame.Tests
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Cover
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.LaneAPI

/-!
# Lane formulas, including calibration for centered sections
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open OAI.NumberTheory.HeckeWeil.AR Energy Sheet FrameBridge

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete]

namespace StageA

variable (A : StageA C)

abbrev block := A.P.X.blocks.block

lemma len_block (l) : len (A.block l) = A.lane.w l := A.P.X.len_block l

lemma block_inc (l) : (A.block l : C.Cut) = (A.P.X.inc l).im :=
  (A.P.X.coe_block l).trans (A.P.X.mask_singleton l)

lemma lane_c (z l) : A.lane.c z l = A.lane.raw z l - A.lane.mean z := rfl

namespace Valid
variable [C.Rectangle] {A} {β : Beta} {K γ ε : ℝ} (h : A.Valid β K γ ε)
include h

lemma sum_c (z) : ∑ l, A.lane.w l * A.lane.c z l = 0 := by
  simp [A.lane_c, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.lane.sum,
    LaneData.mean]

lemma total : OAI.NumberTheory.HeckeWeil.AR.total A.W.Lat = 1 := h.raw.rk

lemma lane_block (l) : A.paper.letter.lane.cut {l} = A.block l :=
  (h.lane_cut _).trans (A.P.X.coe_block l).symm

lemma len_lane (l) : len (A.paper.letter.lane.cut {l}) = A.lane.w l := by
  rw [h.lane_block]
  exact A.len_block l

lemma block_reg (l) : (A.raw.primary β).Reg (A.block l) := by
  change A.raw.letter.row.Reg (A.block l)
  rw [A.block_inc]
  exact h.lane_reg l

lemma block_deg (z l) :
    (A.hTest β z).dot ((A.raw.primary β).deg (A.block l)) = A.lane.w l * A.lane.c z l := by
  rw [A.primary_test_deg]
  change (A.raw.letter.row.deg (A.block l)).quad _ = _
  rw [A.block_inc]
  exact h.lane_deg l z

end Valid
end StageA

namespace CAL.Mixed.Valid

variable [C.Rectangle] {β : Beta} {K γ ε : ℝ} {A : StageA C}
  {m : Mixed A} (hm : m.Valid) (h : A.Valid β K γ ε)

variable [C.Ab] [SectionBasic]

include h

lemma block_reg (m : Mixed A) (l) : (m.joint β).Reg (A.block l) := by
  refine ⟨h.block_reg l, ?_⟩
  change (A.paper.letter.d m.p.atlas).Reg (A.block l)
  rw [← h.lane_block]
  exact (A.paper.letter.dFacts _).reg_lane _

lemma block_d (m : Mixed A) (l) :
    m.d.deg (A.block l) = A.lane.w l • m.p.atlas.cost l := by
  change (A.paper.letter.d m.p.atlas).deg (A.block l) = _
  rw [← h.lane_block, (A.paper.letter.dFacts _).deg_singleton, h.len_lane]

include hm

lemma d_top (z) : (m.p.test z).dot (m.d.deg ⊤) = A.lane.mean z := by
  change (m.p.test z).dot ((A.paper.letter.d m.p.atlas).deg A.W.full) = _
  rw [(A.paper.letter.dFacts _).deg_full]
  simp only [map_sum, map_smul, h.len_lane, hm.hits.value]
  rfl

lemma cost (z l) :
    (m.p.test z).dot (A.paper.letter.centeredCost m.p.atlas l) = A.lane.c z l := by
  rw [Grid.centeredCost, map_sub, hm.hits.value, hm.d_top h]
  rfl

lemma block_deg (b z l) :
    ((m.frame β).test b z).dot ((m.joint β).deg (A.block l)) =
      A.lane.w l * A.lane.c z l := by
  cases b
  · rw [left_deg, h.block_deg]
  rw [right_deg, block_d h, map_smul, hm.hits.value, hm.d_top h, A.len_block,
    A.lane_c, mul_sub]
  rfl

lemma mix (z u) :
    A.raw.jointMix β A.paper.letter m.p.atlas (A.hTest β z) (m.p.test u) =
      A.lane.dot (A.lane.c z) (A.lane.c u) := by
  rw [Raw.jointMix_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hm.cost h, h.lane_block, ← mul_assoc, ← h.block_deg]
  rfl

private lemma quad (z l) :
    (A.paper.letter.centeredCost m.p.atlas l).quad (m.p.vector z) = A.lane.c z l := by
  rw [← Beta.sq_dot]
  exact hm.cost h z l

private lemma bilin (z u l) :
    (A.paper.letter.centeredCost m.p.atlas l).bilin (m.p.vector z) (m.p.vector u) =
      A.lane.polar z u l := by
  have e := hm.quad h (z + u) l
  rw [map_add, Form.quad, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    Form.bilin_self, Form.bilin_self, hm.quad h, hm.quad h,
    Form.bilin_comm _ (m.p.vector u)] at e
  rcases z with ⟨x, y⟩
  rcases u with ⟨a, b⟩
  rw [Prod.mk_add_mk, ← LaneData.cBi_apply _ (x+a), map_add, map_add,
    LinearMap.add_apply, LinearMap.add_apply] at e
  simp only [Pi.add_apply, LaneData.cBi_apply] at e
  unfold LaneData.polar
  dsimp
  linear_combination e/2

lemma euler (z u) :
    (m.frame β).e ((m.frame β).test true z) ((m.frame β).test true u) =
      A.lane.model 1 z u := by
  rw [e_rr, Grid.centeredEuler, LaneData.model, LaneData.dot, LaneData.dot, one_mul,
    ← Finset.sum_sub_distrib]
  simp only [sum_apply, smul_apply, Scheme.test, Beta.Q_sq_self]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h.len_lane, hm.quad h, hm.quad h, hm.bilin h]
  rw [smul_eq_mul, show Beta.val 1 = 1 from rfl, one_mul, mul_sub, sq]

lemma e_error (hε : 0 ≤ ε) (i j z u) :
    |(m.frame β).eError i j z u| ≤ ε * A.lane.errorScale z u := by
  have h0 := mul_nonneg hε (h.lane.errorScale_nonneg z u)
  unfold Data.eError
  change |_ - A.lane.model _ z u| ≤ _
  cases i <;> cases j
  · rw [e_ll]
    exact h.euler z u
  · rw [e_lr, hm.mix h]
    change |_ - A.lane.model 0 z u| ≤ _
    rwa [LaneData.model, zero_mul, sub_zero, sub_self, abs_zero]
  · rw [e_rl, hm.mix h]
    have he : A.lane.dot (A.lane.c u) (A.lane.c z) = A.lane.model 0 z u := by
      rw [LaneData.model, zero_mul, sub_zero]
      exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (mul_comm ..)
    rw [he]
    change |A.lane.model 0 z u - A.lane.model 0 z u| ≤ _
    rwa [sub_self, abs_zero]
  · rw [hm.euler h]
    change |A.lane.model 1 z u - A.lane.model 1 z u| ≤ _
    rwa [sub_self, abs_zero]

end CAL.Mixed.Valid
end OAI.NumberTheory.BSD.RADCOM.C11
