module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Slot
import OAI.NumberTheory.BSD.RADCOM.C07.E.Cover
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTotal
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt

/-!
# Laws of tape kernels

Evaluation identifies the tape kernel with a pullback in a single box
on clipped profiles. This gives a Lipschitz estimate on adding a clip,
hence globally.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet OAI.NumberTheory.HeckeWeil.AR Set Sheet.Ob Sheet.Arr

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}

attribute [local wt_fwd] Valid.typing Basis.toValid
attribute [local wt] Valid.slotKer_le

namespace Valid

variable (h : F.Valid) (w : ℝ) (P : Profile G)

theorem into_ker {X} (hx : ∀ B, X ≤ (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P)) :
    X ≤ F.ker w P :=
  le_ciInf hx

theorem ker_le_clip (B) :
    F.ker w P ≤ (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) :=
  ciInf_le (OrderBot.bddBelow _) B

include h

theorem ker_le : F.ker w P ≤ (W.η.ob (F.fam.T w)).full :=
  (ker_le_clip w P default).trans (by wt)

attribute [local wt] ker_le

theorem map_ker_le (B) :
    (W.η.arr (F.fam.eval B w)).map (F.ker w P) ≤ F.slotKer B w P :=
  (map_le_iff_le_comap (by wt)).mpr (ker_le_clip w P B)

theorem ker_anti : Antitone (F.ker w) := fun _ _ hp =>
  into_ker _ _ fun B => (ker_le_clip ..).trans (comap_mono _ ((h.slotSplit B w).anti hp))

theorem ker_zero :
    F.ker w 0 = (W.η.ob (F.fam.T w)).full := by
  refine (h.ker_le ..).antisymm (into_ker _ _ fun B => ?_)
  rwₒ [h.slotKer_zero, comap_full]
  wt

theorem ker_sup (Q) :
    F.ker w (P ⊔ Q) = F.ker w P ⊓ F.ker w Q := by
  refine (le_inf (h.ker_anti w le_sup_left) (h.ker_anti w le_sup_right)).antisymm ?_
  refine into_ker _ _ fun B => ?_
  rw [(h.slotSplit B w).sup, comap_inf]
  exact inf_le_inf (ker_le_clip ..) (ker_le_clip ..)

end Valid

attribute [local wt] Valid.ker_le

namespace Basis

variable (h : F.Basis)
include h

private theorem comap_clip {B A : Box} (ha : A ≤ B) (w P) :
    (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w (P ⊓ A.profile)) =
      (W.η.arr (F.fam.eval A w)).comap (F.slotKer A w P) := by
  rwₒ [← h.slotKer_res ha, ← comap_comp, ← W.η.arr_compT, h.rf.res_eval ha]

theorem ker_clip (B : Box) (w P) :
    F.ker w (P ⊓ B.profile) = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) := by
  apply le_antisymm
  · simpa only [Valid.slotKer_clip] using Valid.ker_le_clip (F := F) w (P ⊓ B.profile) B
  refine Valid.into_ker _ _ fun A => ?_
  rw [← Valid.slotKer_clip A w, inf_assoc]
  rcases B.exists_or_disjoint_profile (G := G) A with hd|⟨C,hb,ha,e⟩
  · rwₒ [hd.eq_bot, inf_bot_eq, bot_eq_zero, h.slotKer_zero, comap_full]
    wt
  · rw [e, h.comap_clip ha, ← h.comap_clip hb]
    exact comap_mono _ ((h.slotSplit B w).anti inf_le_left)

theorem ker_of_le {B : Box} {P : Profile G} (hb : P ≤ B.profile) (w) :
    F.ker w P = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) := by
  rw [← h.ker_clip, inf_eq_left.mpr hb]

theorem ker_box (B : Box) (w) : F.ker w B.profile = F.fam.evalKer B w := by
  rw [h.ker_of_le le_rfl, h.slotKer_box]
  rfl

theorem len_ker_of_le_box {B : Box} {P : Profile G} (hb : P ≤ B.profile)
    {w} (hw : B.mass ≤ w) :
    len (F.ker w P) = F.fam.ρ * (w - F.intensity.m P) := by
  rw [h.ker_of_le hb, len_comap_epi (X := W.η.ob (F.fam.T w)) (by wt)
    (h.eval_epi hw) (h.slotKer_le ..), h.len_slotKer, inf_eq_left.mpr hb,
    h.rk_slot, W.rk_eta, h.rf.rank_T, max_eq_left (B.mass_nonneg.trans hw)]
  ring

private theorem step (w) (P : Profile G) {Q} {B : Box} (hb : Q ≤ B.profile) :
    dist (F.ker w P) (F.ker w (P ⊔ Q)) ≤
      F.fam.ρ * (F.intensity.m (P ⊔ Q) - F.intensity.m P) := by
  calc
    _ = dist (F.ker w P ⊓ F.ker w (P ⊓ Q)) (F.ker w P ⊓ F.ker w Q) := by
      rw [inf_eq_left.mpr (h.ker_anti w inf_le_left), h.ker_sup]
    _ ≤ dist (F.ker w (P ⊓ Q)) (F.ker w Q) := d1_inf_left_le ..
    _ ≤ dist (F.slotKer B w (P ⊓ Q)) (F.slotKer B w Q) := by
      rw [h.ker_of_le hb, h.ker_of_le (inf_le_right.trans hb)]
      exact dist_comap_le ..
    _ = _ := by
      rw [h.dist_slotKer, inf_eq_left.mpr hb, inf_eq_left.mpr (inf_le_right.trans hb),
        Intensity.δ_of_le _ inf_le_right]
      congr 1
      linear_combination -F.intensity.m_sup_add_m_inf P Q

private theorem dist_of_le (w) {P Q : Profile G} (hp : P ≤ Q) :
    dist (F.ker w P) (F.ker w Q) ≤ F.fam.ρ * (F.intensity.m Q - F.intensity.m P) := by
  refine Profile.induction_sup_clip hp zero_lt_one
    (C := fun Q => dist (F.ker w P) (F.ker w Q) ≤ F.fam.ρ * (F.intensity.m Q - F.intensity.m P))
    (by simp) ?_
  intro A _ _ ih B _
  refine (dist_triangle _ (F.ker w A) _).trans
    ((add_le_add ih (h.step _ _ inf_le_right)).trans ?_)
  rw [← mul_add, sub_add_sub_cancel']

theorem dist_ker_le (w P Q) :
    dist (F.ker w P) (F.ker w Q) ≤ F.fam.ρ * F.intensity.δ P Q := by
  apply (dist_triangle_right _ _ (F.ker w (P ⊔ Q))).trans
  apply (add_le_add (h.dist_of_le w le_sup_left) (h.dist_of_le w le_sup_right)).trans_eq
  rw [← mul_add, Intensity.δ_eq]
  congr 1
  linear_combination F.intensity.m_sup_add_m_inf P Q

theorem ker_congr (w) {P Q} (hδ : F.intensity.δ P Q = 0) :
    F.ker w P = F.ker w Q :=
  dist_eq_zero.mp (le_antisymm ((h.dist_ker_le ..).trans (by rw [hδ, mul_zero])) dist_nonneg)

theorem ker_hom {F' : PhaseRF W S G} (h' : F'.Valid) {f} (hf : F.IsHom F' f) (w P) :
    (W.η.arr (f (.tape w))).map (F.ker w P) ≤ F'.ker w P := by
  refine Valid.into_ker _ _ fun B => ?_
  have := hf.fam.on
  rwₒ [← map_le_iff_le_comap, ← map_comp, ← W.η.arr_compT, ← hf.fam.eval,
    W.η.arr_compT, map_comp]
  exact (map_mono _ (h.map_ker_le w P B)).trans (h.slotKer_hom h' hf ..)

theorem comap_ker_rad {q} (hq : q ∈ S) {u v} (hu : u ≤ v) (P) :
    (W.η.arr (F.fam.tape.rad q u v)).comap (F.ker v P) = F.ker u P := by
  have eq (B : Box) :
      (W.η.arr (F.fam.tape.rad q u v)).comap
        ((W.η.arr (F.fam.eval B v)).comap (F.slotKer B v P)) =
        (W.η.arr (F.fam.eval B u)).comap (F.slotKer B u P) := by
    rwₒ [← comap_comp, ← W.η.arr_compT, (h.rf.eval_hom B).rad,
      W.η.arr_compT, comap_comp, h.comap_slotKer_rad B hq hu]
  apply le_antisymm
  · exact Valid.into_ker _ _ fun B =>
      (comap_mono _ (Valid.ker_le_clip v P B)).trans (eq B).le
  rwₒ [← map_le_iff_le_comap]
  refine Valid.into_ker _ _ fun B => ?_
  rwₒ [map_le_iff_le_comap, eq B]
  exact Valid.ker_le_clip ..

attribute [local wt] Table.slots_part

theorem separating {ι : Type} [Fintype ι] (B : ι → Box)
    (disj : Pairwise (fun j k => (B j).Disj (B k).band)) {w} (hw : 0 < w)
    (mass : ∑ j, (B j).mass = w)
    (X) (hx : ∀ j, X ≤ F.ker w (B j).profile) : X ≤ ⊥ := by
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra! he
    rw [Fintype.sum_empty] at mass
    exact hw.ne mass
  rw [← (h.joint_mono disj mass.ge).ker]
  intro x hmem
  have := F.fam.joint_on B w
  refine mem_ker.mpr ⟨((hx i).trans (by wt)) hmem, ?_⟩
  rwₒ [Table.joint, W.η.arr_liftT, Stack.lift_apply]
  refine (congrArg _ (funext ?_)).trans (Stack.pack_zero _)
  intro i
  exact (mem_ker.mp ((h.ker_box (B i) w).le (hx i hmem))).2

theorem tapeLaw : F.TapeLaw where
  host_ker w P := ⟨h.rf.bundle_T w, h.ker_le w P⟩
  ker_zero := h.ker_zero
  ker_anti := h.ker_anti
  ker_sup := h.ker_sup
  ker_clip := h.ker_clip
  ker_box := h.ker_box
  dist_ker_le := h.dist_ker_le
  ker_congr := h.ker_congr
  comap_ker_rad := h.comap_ker_rad
  ker_hom := h.ker_hom
  len_ker_of_le_box := h.len_ker_of_le_box
  separating := h.separating

end Basis
end OAI.NumberTheory.BSD.RADCOM.PhaseRF
