module

public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Task
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Subdivision
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Flow

/-!
# Profile slot law, from kernel theory and flow calculations
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF
open Sheet Arr Table

variable {W : Coh} {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
  {P Q : Profile G} {A B : Box}

namespace Regular
variable (r : F.Regular P)
include r

lemma bundle_PS (B w) : W.Bundle (F.PS B P w) := (r.reg ..).bundle_post

lemma charge_PS (B w) :
    F.charge B w P = ↑(W.d (F.PS B P w) / F.fam.ρ : ℝ) := by
  rw [F.charge_of_reg (r.reg ..), PS_eq, (r.reg ..).d_post]

lemma exit_ker (B w) : (F.prExit B P w).ker = F.prKer B P w :=
  (r.reg ..).ker_proj

lemma eta_exit_ker (B w) : (W.η.arr (F.prExit B P w)).ker = F.slotKer B w P := by
  rw [← W.η.cut_kerT, r.exit_ker]
  exact (r.reg ..).eta_sat

end Regular

variable [W.Here] [KernelTheory]

namespace Valid
variable (h : F.Valid)
include h

lemma rank_PS (r : F.Regular P) (B w) :
    W.r (F.PS B P w) = F.fam.ρ * F.intensity.m (P ⊓ B.profile) := by
  rw [PS_eq, (r.reg ..).r_post, h.rf.rank_S, h.k.len_slotKer]; ring

lemma exit_box (B : Box) (w : ℝ) :
    F.prExit B B.profile w = (F.fam.S B w).id := by
  rw [prExit_eq, h.k.slotKer_box, (h.rf.bundle_S ..).proj_bot]

lemma eval_box (B : Box) (w : ℝ) :
    F.prEval B B.profile w = F.fam.eval B w := by
  rw [prEval, h.exit_box, id_comp (h.rf.valid.eval ..).tgt]

lemma eval_ker (r : F.Regular P) (B w) :
    (W.η.arr (F.prEval B P w)).ker = F.ker w (P ⊓ B.profile) := by
  have h₁ := h.rf.valid.eval B w
  have h₂ := F.prExit_on B P w
  rwₒ [prEval, W.η.arr_comp, ker_comp, r.eta_exit_ker, h.k.ker_clip]

lemma stable (r : F.Regular P) (B) :
    (F.fam.slot B).Stable S (fun w => F.slotKer B w P) where
  reg := r.reg B
  map_eq hp _ _ hu := h.k.map_slotKer_rad B hp hu P

lemma cut (r : F.Regular P) (B) :
    (F.fam.slot B).IsCut (F.prKer B P) where
  le _ := (r.reg ..).sat_le
  stable := by
    rintro ⟨p,u,v⟩
    change ((F.fam.slot B).rad p u v).map _ ≤ _
    by_cases hz : p ∈ S ∧ u ≤ v
    · exact (r.reg ..).map_sat_le (r.reg ..) ((h.rf.valid.slot B).rad p u v)
        (h.k.map_slotKer_rad B hz.1 hz.2 P).le
    rw [(h.rf.slot_laws B).rad_zero hz]
    simp

lemma exit (r : F.Regular P) (B) :
    (F.fam.slot B).IsHom (F.prSlot B P) (F.prExit B P) :=
  (h.cut r B).isHom_proj (h.rf.valid.slot B)

lemma eval (r : F.Regular P) (B) :
    F.fam.tape.IsHom (F.prSlot B P) (F.prEval B P) :=
  (h.exit r B).comp (h.rf.eval_hom B)

lemma slot_box (B : Box) : F.prSlot B B.profile = F.fam.slot B := by
  have e : (fun w => ((F.fam.slot B).obj w).id) = F.prExit B B.profile :=
    (funext (h.exit_box B)).symm
  have v := h.rf.valid.slot B
  symm
  apply Table.ext_of_id v (v.quot _)
  rw [e]
  exact h.exit (h.k.regular_box B) B

section
variable (r : F.Regular P) (s : F.Regular Q) (l : Q ≤ P) (a : A ≤ B)
include r s l a

lemma mapKer (w : ℝ) :
    (F.fam.res B A w).map (F.prKer B P w) ≤ F.prKer A Q w := by
  refine (r.reg ..).map_sat_le (s.reg ..) (h.rf.valid.res ..) ?_
  rw [h.k.map_slotKer_res a]
  exact h.k.slotKer_anti A w l

lemma res :
    (F.prSlot B P).IsHom (F.prSlot A Q) (F.prRes B P A Q) :=
  (h.rf.res_hom B A).quotMap (h.rf.valid.slot B) (h.rf.valid.slot A)
    (h.cut r B) (h.cut s A) (h.mapKer r s l a)

lemma res_exit (w : ℝ) :
    F.prRes B P A Q w ⊚ F.prExit B P w = F.prExit A Q w ⊚ F.fam.res B A w :=
  (h.rf.valid.res B A w).quotMap_proj (h.mapKer r s l a w)

lemma res_eval (w : ℝ) :
    F.prRes B P A Q w ⊚ F.prEval B P w = F.prEval A Q w := by
  rw [prEval, ← comp_assoc, h.res_exit r s l a, comp_assoc, h.rf.res_eval a]; rfl

end

lemma etaIso (a : A ≤ B) (hp : P ≤ A.profile) (r : F.Regular P) (w : ℝ) :
    (W.η.arr (F.prRes B P A P w)).Iso := by
  refine W.eta_iso_of_mono (prRes_on h.rf.valid ..) ?_ ?_
  · apply mono_quotMap
    rw [prKer, ← (r.reg ..).sat_comap (h.rf.valid.res ..), h.k.slotKer_res a,
      inf_eq_left.mpr hp]; rfl
  · rw [h.rank_PS r, h.rank_PS r, inf_eq_left.mpr hp,
      inf_eq_left.mpr (hp.trans (Box.profile_mono a))]

lemma flows (r : F.Regular P) (B) : (F.prSlot B P).FlowsIn S B :=
  (h.rf.flowsIn B).post (h.stable r B)

lemma coarse : F.Coarse where
  toKernelLaw := h.k
  pos := h.ρ_pos
  charge r := r.charge_PS
  affine r B w t := by
    have j := (h.flows r B).hasRate w (w+t)
    rw [add_sub_cancel_left, mul_comm] at j
    exact sub_eq_iff_eq_add'.mp j
  bounds r B hp := by
    have e := h.rank_PS r B 0
    rw [inf_eq_left.mpr hp] at e
    rw [← e]; exact (h.flows r B).speed_mem 0
  le a _ hp r w :=
    (r.bundle_PS ..).d_le (prRes_on h.rf.valid ..) (h.etaIso a hp r w)

lemma iso (full : F.fam.IsRF S) (a : A ≤ B) (hp : P ≤ A.profile)
    (r : F.Regular P) (w : ℝ) : (F.prRes B P A P w).Iso :=
  (r.bundle_PS ..).iso (prRes_on h.rf.valid ..) (h.etaIso a hp r w)
    (h.coarse.d_unique full hp (hp.trans (Box.profile_mono a)) r w).le

lemma epi (full : F.fam.IsRF S) (a : A ≤ B) (w : ℝ) : (F.fam.res B A w).Epi := by
  have r := h.k.regular_box A
  have e := h.res_exit r r le_rfl a w
  rw [h.exit_box, id_comp (h.rf.valid.res ..).tgt] at e
  rw [← e]
  exact (h.iso full a le_rfl r w).epi.comp (F.epi_prExit ..)
    ((F.prExit_on ..).tgt.trans (prRes_on h.rf.valid ..).src.symm)

lemma law : F.PrSlotLaw where
  charge r := r.charge_PS
  charge_add := h.coarse.charge_add
  recover full := h.coarse.recover full
  rank := h.rank_PS
  d r := h.coarse.d r
  bundle r := r.bundle_PS
  slot_box := h.slot_box
  PS_box B w := by rw [PS, h.slot_box]
  exit_box := h.exit_box
  eval_box := h.eval_box
  exit_ker r := r.exit_ker
  eta_exit_ker r := r.eta_exit_ker
  eval_ker := h.eval_ker
  flow := h.flows
  exit := h.exit
  eval := h.eval
  res r s l _ _ a := h.res r s l a
  res_exit r s l _ _ a := h.res_exit r s l a
  res_eval r s l _ _ a := h.res_eval r s l a
  res_epi full _ _ r s l _ _ a w :=
    (h.epi full a w).quotMap (h.mapKer r s l a w)

end Valid

public theorem prSlotTheory : PrSlotTheory :=
  ⟨fun h => h.law⟩

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
