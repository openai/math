module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Cell
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope

/-! Pressure regularity and endpoint bounds for a cell. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}

namespace Cell.Base
variable {c : Cell L D} (h : c.Base)
include h

lemma pressure {I : Type} [Fintype I] {p : Pens I L} (hp : p.Nonneg)
    (hr : ∀ i, c.d.Reg (p.tgt i)) {α : Type*} [TopologicalSpace α]
    {x : α → QCol D} {t : α → ℝ} (hx : Continuous x) (ht : Continuous t) :
    Continuous (fun z => (c.h (x z)).P p (t z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply Tendsto.congr_dist
    (show Tendsto (fun i => (c.h (x i)).P p (t z)) (𝓝 z)
      (𝓝 ((c.h (x z)).P p (t z))) from
      ((h.continuous hp hr _).comp hx).tendsto z)
  have b : Tendsto (fun y => ((total L).toNNReal : ℝ) * dist (t z) (t y)) (𝓝 z) (𝓝 0) := by
    simpa only [dist_self, mul_zero] using
      ((tendsto_const_nhds (x := t z)).dist (ht.tendsto z)).const_mul ((total L).toNNReal : ℝ)
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) b
  exact ((h.full _).lipschitz_P _).dist_le_mul _ _

section
variable {I : Type} [Fintype I] [LE I] {m : Move I} {B : I → L}

lemma move (hm : m.Ok) (hb : ∀ i, c.d.Reg (B i)) {V} (hv : c.d.Reg V) :
    Continuous fun p : QCol D × ℝ => (c.h p.1).P (m.pen B V) p.2 :=
  h.pressure ((Pens.push_nonneg (Pens.mk m.rest B) m.mass V).mpr ⟨hm.nonneg, hm.pos.le⟩)
    (by rintro (i|i); exact hb _; exact hv) continuous_fst continuous_snd

lemma continuous_deltaAt (hm : m.Ok) (hb : ∀ i, c.d.Reg (B i))
    {V} (hv : c.d.Reg V) :
    Continuous (deltaAt c.h B m V) :=
  (h.move hm hb hv).sub (h.move hm hb (hb _))

lemma continuous_delta (hm : m.Ok) (hb : ∀ i, c.d.Reg (B i)) :
    Continuous (delta c.h B m) :=
  h.continuous_deltaAt hm hb (hb _)

lemma continuous_gain (hm : m.Ok) (hb : ∀ i, c.d.Reg (B i))
    {J : Type*} [Fintype J] {o : Offer D L J}
    (ho : ∀ j, c.d.Reg (o.pen.tgt j)) :
    Continuous (gain c.h B m o) := by
  have hd := h.continuous_delta hm hb
  unfold gain
  refine (continuous_const.mul hd).sub (continuous_finsetSum _ fun j _ => ?_)
  apply continuous_const.mul
  apply hd.sub
  exact h.continuous_deltaAt hm hb (h.ebase.sup (hb _) (h.ebase.inf (hb _) (ho j)))

end

variable {β : Beta} (ht : c.Fit β)
include ht

lemma htop (x) : (c.h x).deg ⊤ = 0 := by
  rw [h.agree x h.ebase.top, ht.top]; simp

lemma le_left {x U} (hU : (c.h x).Reg U) :
    (c.h x).deg U ≤ β.val⁻¹ * ‖x‖^2 * len U :=
  (h.full x).upper_iff.mp (ht.upper x) hU

lemma le_right {x U} (hU : (c.h x).Reg U) :
    (c.h x).deg U ≤ β.val⁻¹ * ‖x‖^2 * (total L - len U) := by
  have hh := (h.full x).lower_iff.mp (ht.lower x) hU
  rw [h.htop ht, neg_mul, zero_sub, neg_le_neg_iff] at hh
  exact hh

lemma start {x : QCol D} {t w : ℝ}
    (hi : t ≤ w - β.val⁻¹ * ‖x‖^2) :
    (c.h x).P (.single w ⊥) t = 0 := by
  refine le_antisymm ((h.full x).P_le_iff.mpr ?_) ((h.full x).P_nonneg _ _)
  intro U hU
  rw [Deg.pObj, Pens.loss_single, gap_of_ge bot_le, len_bot, sub_zero]
  linarith [h.le_left ht hU,
    mul_le_mul_of_nonneg_right hi (len_nonneg U)]

lemma finish {x : QCol D} {t : ℝ} (lo : β.val⁻¹ * ‖x‖^2 ≤ t) (w) :
    (c.h x).P (.single w ⊤) t = t * total L := by
  refine le_antisymm ((h.full x).P_le_iff.mpr ?_) ?_
  · intro U hU
    have hnn : 0 ≤ total L - len U := sub_nonneg.mpr (len_mono le_top)
    rw [Deg.pObj, Pens.loss_single, gap_of_le le_top]
    linarith [h.le_right ht hU, mul_le_mul_of_nonneg_right lo hnn]
  · refine le_trans ?_ ((h.full x).pObj_le_P _ _ (h.full x).top)
    rw [Deg.pObj, Pens.loss_single, gap_self, h.htop ht, zero_add, mul_zero, sub_zero]
    exact le_rfl

end Cell.Base
end OAI.NumberTheory.BSD.RADCOM.Variation
