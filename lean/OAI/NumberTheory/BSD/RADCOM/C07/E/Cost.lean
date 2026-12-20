module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Tape
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt
import OAI.NumberTheory.BSD.RADCOM.C07.E.Cover
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

/-!
# Regularity and costs of profiles

Regularity is detected by one slot in one enclosing box.
With interpolation, even for profiles not fitting in a single box,
regularity can be detected by one tape at width greater than the mass.
This gives regularity transfer via cost.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet OAI.NumberTheory.HeckeWeil.AR Set Sheet.Ob Sheet.Arr

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}

attribute [local wt_fwd] Valid.typing Basis.toValid
attribute [local wt] Valid.slotKer_le Valid.ker_le

namespace Basis

variable (h : F.Basis) {P Q : Profile G}
include h

private theorem regular_zero : F.Regular 0 := by
  refine ⟨fun B w => ?_⟩
  rw [h.slotKer_zero]; wt

private theorem regular_sup (hp : F.Regular P) (hq : F.Regular Q) : F.Regular (P ⊔ Q) := by
  refine ⟨fun B w => ?_⟩
  rw [h.slotLaw.slotKer_sup]
  exact (hp.reg B w).inf (hq.reg B w)

private theorem regular_inf (hp : F.Regular P) (hq : F.Regular Q) : F.Regular (P ⊓ Q) := by
  refine ⟨fun B w => ?_⟩
  rw [h.slotLaw.slotKer_inf]
  exact (hp.reg B w).sup (hq.reg B w)

variable {B : Box} {w : ℝ}

private theorem reg_slot (hr : W.Reg (F.fam.S B w) (F.slotKer B w P)) (u) :
    W.Reg (F.fam.S B u) (F.slotKer B u P) := by
  obtain ⟨q, hq⟩ := S.exists_mem
  rcases le_total w u with hw|hw
  · rw [← h.map_slotKer_rad B hq hw]
    exact hr.map (by wt) (by wt)
  · rw [← h.comap_slotKer_rad B hq hw]
    exact hr.comap (by wt) (by wt)

private theorem regular_of_slot (hp : P ≤ B.profile)
    (hr : W.Reg (F.fam.S B w) (F.slotKer B w P)) : F.Regular P := by
  refine ⟨fun A u => ?_⟩
  rw [← Valid.slotKer_clip]
  have e : P ⊓ A.profile = P ⊓ (B.profile ⊓ A.profile) := by rw [← inf_assoc, inf_of_le_left hp]
  rw [e]
  rcases B.exists_or_disjoint_profile (G := G) A with hd|⟨C,hb,ha,he⟩
  · rw [hd.eq_bot, inf_bot_eq, bot_eq_zero, h.slotKer_zero]
    wt
  rw [he, ← h.slotKer_res ha, ← h.map_slotKer_res hb]
  exact ((h.reg_slot hr u).map (h.rf.bundle_S C u) (by wt)).comap (by wt) (by wt)

private theorem regular_box (B : Box) : F.Regular B.profile := by
  apply h.regular_of_slot (w := 0) le_rfl
  rw [h.slotKer_box]; wt

private theorem reg_ker (hp : F.Regular P) (w) : W.Reg (F.fam.T w) (F.ker w P) := by
  refine P.of_clip zero_lt_one (C := fun Q => W.Reg (F.fam.T w) (F.ker w Q)) ?_ ?_ ?_
  · rw [h.ker_zero]; wt
  · intro _ _ hs ht
    rw [h.ker_sup]; exact hs.inf ht
  · intro B _
    rw [h.ker_clip]
    exact (hp.reg B w).comap (by wt) (by wt)

omit h [W.Here] in
private theorem interp (hi : F.Interpolates) (hw : P.mass ≤ w) :
    len (F.ker w P) = F.fam.ρ * (w - P.mass) := by
  rw [hi, max_eq_left (sub_nonneg.mpr hw)]

private theorem ker_inf (hi : F.Interpolates) (hw : P.mass + Q.mass ≤ w) :
    F.ker w (P ⊓ Q) = F.ker w P ⊔ F.ker w Q := by
  refine (eq_of_len_eq (sup_le (h.ker_anti w inf_le_left) (h.ker_anti w inf_le_right)) ?_).symm
  have m := P.mass_sup_add_mass_inf Q
  have hu : (P ⊔ Q).mass ≤ w := by linarith only [m, hw, (P ⊓ Q).mass_nonneg]
  have := len_val (F.ker w P) (F.ker w Q)
  rw [← h.ker_sup, interp hi hu, interp hi ((Profile.mass_mono le_sup_left).trans hu),
    interp hi ((Profile.mass_mono le_sup_right).trans hu)] at this
  rw [interp hi ((Profile.mass_mono inf_le_sup).trans hu)]
  linear_combination this + F.fam.ρ * m

private theorem regular_of_ker (hi : F.Interpolates) (hw : P.mass < w)
    (hr : W.Reg (F.fam.T w) (F.ker w P)) : F.Regular P := by
  refine P.of_clip (sub_pos.mpr hw) h.regular_zero h.regular_sup fun B hb => ?_
  have hw' : P.mass + (B.profile (G := G)).mass ≤ w := by
    rw [B.mass_profile]
    linarith
  have hm : B.mass ≤ w := by linarith [P.mass_nonneg]
  apply h.regular_of_slot (w := w) inf_le_right
  rwₒ [Valid.slotKer_clip, ← (h.eval_epi hm).map_comap (U := F.slotKer B w P),
    ← h.ker_clip, h.ker_inf hi hw']
  exact (hr.sup (h.reg_ker (h.regular_box B) w)).map (by wt) (by wt)

theorem regLaw : F.RegLaw where
  regular_zero := h.regular_zero
  regular_box := h.regular_box
  regular_sup := h.regular_sup
  regular_inf := h.regular_inf
  regular_of_slot hp := h.regular_of_slot hp
  reg_ker := h.reg_ker
  regular_of_ker hi := h.regular_of_ker hi

variable {A D : W.C.Ob}

private theorem cutCost_lsc (ha : W.Bundle A) : LowerSemicontinuous (F.cutCost A) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  induction c with
  | top => simp
  | bot =>
    have e : F.cutCost A ⁻¹' Iic ⊥ = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun X hx => F.cutCost_ne_bot A X (bot_unique hx))
    exact e ▸ isClosed_empty
  | coe c =>
    convert (Coh.Metric.closed ha).preimage
      (continuous_id.prodMk (continuous_const (y := W.d A - c * F.fam.ρ))) using 1
    ext X
    simp only [mem_preimage, mem_Iic, mem_ofPred, id_eq, cutCost]
    split
    · rename_i hx
      rw [and_iff_right hx, EReal.coe_le_coe_iff, div_le_iff₀ h.ρ_pos, sub_le_comm]
    · simp [*]

private theorem of_submod {X Y X' Y' : W.G.Cut}
    (hxy : W.Reg A X → W.Reg D Y →
      W.Reg A X' ∧ W.Reg D Y' ∧ W.deg A X + W.deg D Y ≤ W.deg A X' + W.deg D Y') :
    F.cutCost A X' + F.cutCost D Y' ≤ F.cutCost A X + F.cutCost D Y := by
  by_cases hx : F.cutCost A X = ⊤
  · rw [hx, EReal.top_add_of_ne_bot (F.cutCost_ne_bot _ _)]; exact le_top
  by_cases hy : F.cutCost D Y = ⊤
  · rw [hy, EReal.add_top_of_ne_bot (F.cutCost_ne_bot _ _)]; exact le_top
  replace hx := F.cutCost_ne_top.mp hx
  replace hy := F.cutCost_ne_top.mp hy
  obtain ⟨hx', hy', le⟩ := hxy hx hy
  rw [F.cutCost_of_reg hx, F.cutCost_of_reg hy, F.cutCost_of_reg hx', F.cutCost_of_reg hy',
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div, ← add_div,
    div_le_div_iff_of_pos_right h.ρ_pos]
  linarith only [le]

private theorem submod (A) (X Y) :
    F.cutCost A (X ⊓ Y) + F.cutCost A (X ⊔ Y) ≤ F.cutCost A X + F.cutCost A Y :=
  h.of_submod fun hx hy => ⟨hx.inf hy, hx.sup hy, W.supermod hx hy⟩

private theorem charge_submod (B w P Q) :
    F.charge B w (P ⊔ Q) + F.charge B w (P ⊓ Q) ≤ F.charge B w P + F.charge B w Q := by
  unfold charge
  rw [h.slotLaw.slotKer_sup, h.slotLaw.slotKer_inf]
  exact h.submod ..

private theorem eval_submod (P) (hq : Q ≤ B.profile) (w) :
    F.h w (P ⊔ Q) +
      F.cutCost (F.fam.S B w)
        (F.slotKer B w Q ⊔ (W.η.arr (F.fam.eval B w)).map (F.ker w P))
    ≤ F.h w P + F.charge B w Q := by
  unfold PhaseRF.h charge
  rw [h.ker_sup, h.ker_of_le hq]
  exact h.of_submod fun hx hy =>
    ⟨hx.inf (hy.comap (by wt) (by wt)), hy.sup (hx.map (by wt) (by wt)),
      W.map_supermod (by wt) hx hy⟩

omit h [W.Here] in
private theorem cost_full (ha : W.Bundle A) : F.cutCost A (W.η.ob A).full = 0 := by
  rw [F.cutCost_of_reg ha.reg_full, W.deg_full, sub_self, zero_div, EReal.coe_zero]

private theorem charge_zero (B w) : F.charge B w 0 = 0 := by
  rw [charge, h.slotKer_zero, cost_full (by wt)]

private theorem charge_box (B w) :
    F.charge B w B.profile = ↑(W.d (F.fam.S B w) / F.fam.ρ : ℝ) := by
  rw [charge, h.slotKer_box, F.cutCost_of_reg (by wt), (h.rf.bundle_S ..).deg_bot, sub_zero]

private theorem h_zero (w) : F.h w 0 = 0 := by
  rw [PhaseRF.h, h.ker_zero, cost_full (by wt)]

private theorem tape_d (w) : W.d (F.fam.T w) = 0 :=
  (h.rf.tape.neutral w).eq

private theorem h_eq (hr : W.Reg (F.fam.T w) (F.ker w P)) :
    F.h w P = ↑(-W.deg (F.fam.T w) (F.ker w P) / F.fam.ρ : ℝ) := by
  rw [PhaseRF.h, F.cutCost_of_reg hr, h.tape_d, zero_sub]

private theorem tape_nonneg (w X) : 0 ≤ F.cutCost (F.fam.T w) X := by
  unfold cutCost
  split
  · rename_i hx
    rw [h.tape_d, zero_sub, EReal.coe_nonneg]
    exact div_nonneg (neg_nonneg.mpr ((h.rf.tape.neutral w).le hx)) h.ρ_pos.le
  · exact le_top

private theorem h_sup (w P Q) : F.h w (P ⊔ Q) ≤ F.h w P + F.h w Q := by
  unfold PhaseRF.h
  rw [h.ker_sup]
  exact le_trans (le_add_of_nonneg_right (h.tape_nonneg ..)) (h.submod ..)

theorem span (hi : F.Interpolates) (hh : F.Haar) (hq : Q ≤ B.profile)
    (hd : P ⊓ Q = 0) (hw : P.mass + Q.mass ≤ w) :
    F.slotKer B w Q ⊔ (W.η.arr (F.fam.eval B w)).map (F.ker w P) =
      (W.η.ob (F.fam.S B w)).full := by
  have m := P.mass_sup_add_mass_inf Q
  rw [hd, Profile.mass_zero, add_zero] at m
  rw [sup_comm]
  refine eq_of_len_eq (by wt) (sub_left_inj (a := len (F.slotKer B w Q)) |>.mp ?_)
  rwₒ [← gap_eq_sup, gap_map, gap_eq, ← h.ker_of_le hq, ← h.ker_sup,
    interp hi (m.le.trans hw), interp hi ((le_add_of_nonneg_right Q.mass_nonneg).trans hw),
    len_full, h.rk_slot, h.len_slotKer, inf_eq_left.mpr hq, hh, Intensity.m_haar, m]
  ring

private theorem h_sup_le_charge (hi : F.Interpolates) (hh : F.Haar)
    (hq : Q ≤ B.profile) (hd : P ⊓ Q = 0) (hw : P.mass + Q.mass ≤ w) :
    F.h w (P ⊔ Q) ≤ F.h w P + F.charge B w Q := by
  have := h.eval_submod P hq w
  rwa [h.span hi hh hq hd hw, cost_full (by wt), add_zero] at this

theorem map_eval (hp : P ≤ B.profile) (hw : B.mass ≤ w) :
    (W.η.arr (F.fam.eval B w)).map (F.ker w P) = F.slotKer B w P := by
  rwₒ [h.ker_of_le hp, (h.eval_epi hw).map_comap]

private theorem h_le_charge (hp : P ≤ B.profile) (hw : B.mass ≤ w) :
    F.h w P ≤ F.charge B w P := by
  have := h.eval_submod 0 hp w
  rwa [sup_eq_right.mpr zero_le, h.map_eval zero_le hw, h.slotKer_zero,
    sup_eq_right.mpr (by wt), cost_full (by wt), h.h_zero, add_zero, zero_add] at this

private theorem charge_le (hp : P ≤ B.profile) (hw : B.mass ≤ w) :
    F.charge B w P ≤ F.h w P + ↑(F.fam.defect B w / F.fam.ρ : ℝ) := by
  have := h.eval_submod P (B := B) le_rfl w
  rw [sup_eq_right.mpr hp, h.slotKer_box, h.map_eval hp hw, bot_sup_eq, h.charge_box,
    h.h_eq (h.reg_ker (h.regular_box B) w), h.ker_box] at this
  rw [Table.defect, ← sub_neg_eq_add, sub_div, EReal.coe_sub, ← add_sub_assoc,
    EReal.le_sub_iff_add_le (by simp) (by simp), add_comm]
  exact this

theorem costLaw : F.CostLaw where
  charge_zero := h.charge_zero
  charge_box := h.charge_box
  charge_submod := h.charge_submod
  h_zero := h.h_zero
  h_nonneg _ _ := h.tape_nonneg ..
  h_eq := h.h_eq
  h_sup := h.h_sup
  h_le_charge hp := h.h_le_charge hp
  charge_le hp := h.charge_le hp
  h_sup_le_charge hi hh _ _ _ hq hd := h.h_sup_le_charge hi hh hq hd
  cutCost_lsc := h.cutCost_lsc

end Basis
end OAI.NumberTheory.BSD.RADCOM.PhaseRF
