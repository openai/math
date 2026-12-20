module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Cell
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.CellPressure
import OAI.NumberTheory.BSD.RADCOM.Pressure.Clamped

/-!
# Hard barriers

Excess pressure over the objective at A, inside [A,B]. Asymmetric
penalty barriers tending to infinity enforce clamping; converge
jointly with horizontal probes and strikes. The hard excess inherits
joint continuity and scaling.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}


namespace Cell
variable (c : Cell L D)

def anchor (A : L) (x : QCol D) (t : ℝ) :=
  (c.d.deg A).quad x + t * len A

def hard (A B : L) (x : QCol D) (t : ℝ) :=
  ((c.h x).restrict (· ∈ Set.Icc A B)).P .empty t - c.anchor A x t

def soft (A B : L) (x : QCol D) (t R : ℝ) :=
  (c.h x).clamped .empty t A B R - c.anchor A x t

lemma continuous_anchor (A : L) :
    Continuous (Function.uncurry (c.anchor A)) := by
  unfold Function.uncurry anchor; fun_prop

namespace Base
variable {c} (h : c.Base)
include h
variable {A B : L} (ha : c.d.Reg A) (hb : c.d.Reg B) (le : A ≤ B)

include ha

lemma anchor_eq (x t) : (c.h x).pObj .empty t A = c.anchor A x t := by
  simp [Deg.pObj, anchor, h.agree x ha]

include le in
lemma hard_le_iff (x t u) :
    c.hard A B x t ≤ u ↔
    ∀ V, (c.h x).Reg V → V ∈ Set.Icc A B →
      (c.h x).pObj .empty t V ≤ u + c.anchor A x t := by
  rw [hard, sub_le_iff_le_add]
  exact (h.full x).feasible.P_restrict_le_iff ⟨A, h.reg x ha, le_rfl, le⟩

lemma hard_self (x t) : c.hard A A x t = 0 := by
  refine le_antisymm ((h.hard_le_iff ha le_rfl ..).mpr ?_) ?_
  · intro V _ hV
    rw [le_antisymm hV.2 hV.1, h.anchor_eq ha, zero_add]
  · have hh := (h.hard_le_iff ha le_rfl x t _).mp le_rfl A (h.reg x ha) ⟨le_rfl,le_rfl⟩
    rw [h.anchor_eq ha] at hh
    linarith

include le in
lemma mono_hard (x) : Monotone (c.hard A B x) := by
  intro t u htu
  apply (h.hard_le_iff ha le ..).mpr
  intro V hV hmem
  have hh := (h.hard_le_iff ha le x u _).mp le_rfl V hV hmem
  rw [Deg.pObj, anchor] at hh ⊢
  linarith [mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr (len_mono hmem.1))]

include le in
lemma hard_le_soft (x t R) :
    c.hard A B x t ≤ c.soft A B x t R :=
  sub_le_sub ((h.full x).feasible.restrict_le_clamped ⟨A, h.reg x ha, le_rfl, le⟩ ..)
    le_rfl

include hb

private abbrev pen (A B : L) (R : ℝ) := (Pens.empty.push R A).push R B

omit h [RankLat L] in
private lemma targets (R) : ∀ i, c.d.Reg ((pen A B R).tgt i) := by
  rintro ((i|_)|_)
  · cases i
  · exact ha
  · exact hb

omit h ha hb [RankLat L] in
private lemma pos {R} (hr : 0 ≤ R) : (pen A B R).Nonneg := by simp [pen, hr]

lemma continuous_soft {R} (hr : 0 ≤ R) :
    Continuous (fun p : QCol D × ℝ => c.soft A B p.1 p.2 R) :=
  ((h.pressure (pos hr) (targets ha hb R) continuous_fst
    (continuous_snd.add continuous_const)).sub continuous_const).sub
      (c.continuous_anchor A)

include le

lemma soft_lower (x t R) :
    c.soft A B x t R - c.soft A A x t R - c.soft B B x t R ≤
    c.hard A B x t := by
  have hh := (h.full x).sortable.clamped_bound Pens.empty_nonneg
    (h.reg x ha) (h.reg x hb) le t R
  rw [h.anchor_eq ha, h.anchor_eq hb] at hh
  unfold hard soft
  linarith

lemma soft_limit (x t) :
    Tendsto (c.soft A B x t) atTop (𝓝 (c.hard A B x t)) :=
  ((h.full x).tendsto_clamped (h.reg x ha) (h.reg x hb) le Pens.empty_nonneg t).sub_const _

lemma continuous_hard : Continuous (Function.uncurry (c.hard A B)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x,t⟩
  apply tendsto_order.2
  constructor
  · intro a ha'
    have lim := ((h.soft_limit ha hb le x t).sub
      (h.soft_limit ha ha le_rfl x t)).sub (h.soft_limit hb hb le_rfl x t)
    rw [h.hard_self ha, h.hard_self hb, sub_zero, sub_zero] at lim
    obtain ⟨R,hr,hl⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (lim.eventually (lt_mem_nhds ha'))).exists
    have ct := (((h.continuous_soft ha hb hr).sub (h.continuous_soft ha ha hr)).sub
      (h.continuous_soft hb hb hr)).tendsto (x,t)
    filter_upwards [ct.eventually (lt_mem_nhds hl)] with p hp
    exact lt_of_lt_of_le hp (h.soft_lower ha hb le ..)
  · intro b hb'
    obtain ⟨R,hr,hl⟩ := ((eventually_ge_atTop (0:ℝ)).and
      ((h.soft_limit ha hb le x t).eventually (gt_mem_nhds hb'))).exists
    filter_upwards [((h.continuous_soft ha hb hr).tendsto (x,t)).eventually
      (gt_mem_nhds hl)] with p hp
    exact (h.hard_le_soft ha le ..).trans_lt hp

lemma soft_joint {α : Type*} {l : Filter α}
    {X : α → QCol D} {T R : α → ℝ} {x t}
    (hx : Tendsto X l (𝓝 x)) (ht : Tendsto T l (𝓝 t)) (hr : Tendsto R l atTop) :
    Tendsto (fun i => c.soft A B (X i) (T i) (R i)) l (𝓝 (c.hard A B x t)) := by
  have low := ((h.continuous_hard ha hb le).tendsto (x,t)).comp (hx.prodMk_nhds ht)
  apply tendsto_order.2
  constructor
  · intro a ha'
    filter_upwards [low.eventually (lt_mem_nhds ha')] with i hi
    exact lt_of_lt_of_le hi (h.hard_le_soft ha le ..)
  · intro b hb'
    obtain ⟨r,hr',hl⟩ := ((eventually_ge_atTop (0:ℝ)).and
      ((h.soft_limit ha hb le x t).eventually (gt_mem_nhds hb'))).exists
    have ct := ((h.continuous_soft ha hb hr').tendsto (x,t)).comp (hx.prodMk_nhds ht)
    filter_upwards [ct.eventually (gt_mem_nhds hl), hr.eventually (eventually_ge_atTop r)]
      with i hi hir
    refine lt_of_le_of_lt ?_ hi
    exact sub_le_sub ((h.full _).feasible.antitone_clamped _ _ _ _ hir) le_rfl

lemma scale_hard (x t) {s : ℝ} (hs : 0 < s) :
    c.hard A B (s • x) (s^2*t) = s^2 * c.hard A B x t := by
  have left := (h.soft_limit ha hb le (s • x) (s^2*t)).comp
    (tendsto_id.const_mul_atTop (sq_pos_of_pos hs))
  apply tendsto_nhds_unique left
  apply ((h.soft_limit ha hb le x t).const_mul (s^2)).congr'
  filter_upwards [eventually_ge_atTop 0] with R hR
  have e := h.scale (pos hR) (targets ha hb R) x (t+R) hs
  simp only [pen, Pens.scale_push, Pens.scale_empty, mul_add] at e
  dsimp only [Function.comp, id, soft, Deg.clamped, anchor]
  rw [e, HMat.quad_smul]
  ring

end Base

def barrier (A B : L) (x : QCol D) (t r s : ℝ) :=
  (c.h x).P ((Pens.single r A).push s B) (t+r) -
    c.anchor A x (t+r)

namespace Base
variable {c} (h : c.Base)
include h

lemma barrier_le_iff (A B x t r s b) :
    c.barrier A B x t r s ≤ b ↔
      ∀ V, (c.h x).Reg V →
        (c.h x).deg V + t * len V - c.anchor A x t -
          (r * gap A V + s * gap V B) ≤ b := by
  rw [barrier, sub_le_iff_le_add, (h.full x).P_le_iff]
  apply forall₂_congr
  intro V _
  rw [← sub_le_iff_le_add, Deg.pObj, Pens.loss_push, Pens.loss_single]
  exact iff_of_eq (congrArg (· ≤ b) (by
    unfold anchor
    linear_combination - r * gap_sub_rev V A))

lemma barrier_self (A B x t r) : c.barrier A B x t r r = c.soft A B x t r := by
  apply eq_of_forall_ge_iff
  intro b
  rw [h.barrier_le_iff, soft, sub_le_iff_le_add,
    (h.full x).feasible.clamped_le_iff]
  apply forall₂_congr
  intro V _
  rw [Deg.clampedObj_eq, Deg.pObj, Pens.loss_empty, ← sub_le_iff_le_add]
  exact iff_of_eq (congrArg (· ≤ b) (by ring))

lemma anti_barrier (A B x t) {r s r' s'} (hr : r ≤ r') (hs : s ≤ s') :
    c.barrier A B x t r' s' ≤ c.barrier A B x t r s := by
  apply (h.barrier_le_iff ..).mpr
  intro V hV
  refine le_trans ?_ ((h.barrier_le_iff ..).mp le_rfl V hV)
  exact sub_le_sub le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right hr (gap_nonneg ..))
    (mul_le_mul_of_nonneg_right hs (gap_nonneg ..)))

lemma barrier_joint {A B} (ha : c.d.Reg A) (hb : c.d.Reg B) (le : A ≤ B)
    {α : Type*} {l : Filter α}
    {X : α → QCol D} {T R S : α → ℝ} {x t}
    (hx : Tendsto X l (𝓝 x)) (ht : Tendsto T l (𝓝 t))
    (hr : Tendsto R l atTop) (hs : Tendsto S l atTop) :
    Tendsto (fun i => c.barrier A B (X i) (T i) (R i) (S i)) l
      (𝓝 (c.hard A B x t)) := by
  have hn : Tendsto (fun i => min (R i) (S i)) l atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_atTop.1 hr b, tendsto_atTop.1 hs b] with i using le_min
  have hx' : Tendsto (fun i => max (R i) (S i)) l atTop :=
    tendsto_atTop_mono (fun _ => le_max_left ..) hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (h.soft_joint ha hb le hx ht hx') (h.soft_joint ha hb le hx ht hn)
  · intro i
    dsimp only
    rw [← h.barrier_self]
    exact h.anti_barrier _ _ _ _ (le_max_left ..) (le_max_right ..)
  · intro i
    dsimp only
    rw [← h.barrier_self]
    exact h.anti_barrier _ _ _ _ (min_le_left ..) (min_le_right ..)

end Base
end Cell
end OAI.NumberTheory.BSD.RADCOM.Variation
