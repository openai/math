module
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.KernelDefs
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

/-!
# Elementary kernel calculus
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Kernel.Basic
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {G : QGroup} {T : Kernel W G} (h : T.Basic) (P Q : Profile G)

include h

lemma ker_le : T.ker P ≤ (W.η.ob T.obj).full := (h.visible P).le

lemma ker_anti : Antitone T.ker := by
  intro P Q hle
  rw [← sup_eq_right.mpr hle, h.ker_sup]
  exact inf_le_left

lemma ker_eq_bot : T.ker P = ⊥ ↔ T.width ≤ P.mass := by
  rw [le_bot_iff.symm, ← gap_eq_zero, gap_of_ge bot_le, Cut.len_bot, sub_zero, h.len_ker, mul_eq_zero_iff_left h.ρ_pos.ne']
  exact max_eq_right_iff.trans sub_nonpos

lemma ker_full_of_mass {P : Profile G} (hp : P.mass = 0) :
    T.ker P = (W.η.ob T.obj).full := by
  refine eq_of_len_eq (h.ker_le P) ?_
  rw [h.len_ker, hp, sub_zero, max_eq_left h.width_nonneg, ← h.rank]
  rfl

lemma ker_zero : T.ker 0 = (W.η.ob T.obj).full := h.ker_full_of_mass Profile.mass_zero

lemma gap_full_ker :
    gap (W.η.ob T.obj).full (T.ker P) = T.ρ * min P.mass T.width := by
  rw [gap_of_ge (h.ker_le P)]
  change W.r _ - _ = _
  rw [h.rank, h.len_ker, ← mul_sub, sub_sup, sub_sub_cancel, sub_zero]

lemma gap_full_ker_le : gap (W.η.ob T.obj).full (T.ker P) ≤ T.ρ * P.mass := by
  rw [h.gap_full_ker]
  exact mul_le_mul_of_nonneg_left (min_le_left ..) h.ρ_pos.le

omit h in
private lemma sub_max_sub (a b : ℝ) (hb : 0 ≤ b) :
    max a 0 - max (a - b) 0 = min b (max a 0) := by
  obtain ha | ha := le_total a 0
  · rw [max_eq_right ha, max_eq_right (sub_nonpos.mpr (ha.trans hb)), min_eq_right hb, sub_zero]
  · rw [max_eq_left ha, sub_sup, sub_sub_cancel, sub_zero]

lemma gap_ker :
    gap (T.ker P) (T.ker Q) =
      T.ρ * min (Q - P).mass (max (T.width - P.mass) 0) := by
  have eq : P ⊔ Q = P + (Q - P) := by
    ext z
    rw [Profile.add_apply, Profile.sub_apply, add_sup, add_sub_cancel, add_zero]
    exact sup_comm ..
  rw [gap_eq, ← h.ker_sup, h.len_ker, h.len_ker, eq, Profile.mass_add,
    ← sub_sub, ← mul_sub, sub_max_sub _ _ (Q - P).mass_nonneg]

lemma gap_ker_le : gap (T.ker P) (T.ker Q) ≤ T.ρ * (Q - P).mass := by
  rw [h.gap_ker]
  exact mul_le_mul_of_nonneg_left (min_le_left ..) h.ρ_pos.le

lemma gap_ker_add_le : gap (T.ker P) (T.ker (P + Q)) ≤ T.ρ * Q.mass := by
  simpa using h.gap_ker_le P (P + Q)

lemma dist_ker_le : dist (T.ker P) (T.ker Q) ≤ T.ρ * dist P Q := by
  rw [Cut.dist_eq, d1_eq, dist_comm, Profile.dist_eq_mass_sub_add_mass_sub, mul_add]
  exact add_le_add (h.gap_ker_le P Q) (h.gap_ker_le Q P)

lemma ker_lipschitz : LipschitzWith ⟨T.ρ, h.ρ_pos.le⟩ T.ker :=
  .of_dist_le_mul h.dist_ker_le

lemma continuous_ker : Continuous T.ker := h.ker_lipschitz.continuous

lemma ker_le_of_ae {P Q : Profile G} (hle : P.toFun ≤ᵐ[kappa G] Q) : T.ker Q ≤ T.ker P := by
  apply le_of_gap
  exact (h.gap_ker_le Q P).trans (by rw [P.mass_sub_eq_zero_iff Q |>.mpr hle, mul_zero])


lemma len_ker_of_le (hle : P.mass ≤ T.width) :
    len (T.ker P) = T.ρ * (T.width - P.mass) := by
  rw [h.len_ker, max_eq_left (sub_nonneg.mpr hle)]

lemma gap_full_ker_of_le (hle : P.mass ≤ T.width) :
    gap (W.η.ob T.obj).full (T.ker P) = T.ρ * P.mass := by
  rw [h.gap_full_ker, min_eq_left hle]

lemma ker_inf (hmass : (P ⊔ Q).mass ≤ T.width) :
    T.ker (P ⊓ Q) = T.ker P ⊔ T.ker Q := by
  symm
  apply eq_of_len_eq (sup_le (h.ker_anti inf_le_left) (h.ker_anti inf_le_right))
  rw [← add_right_inj (len (T.ker P ⊓ T.ker Q)), len_val, ← h.ker_sup]
  have hp : P.mass ≤ T.width := (Profile.mass_mono le_sup_left).trans hmass
  have hq : Q.mass ≤ T.width := (Profile.mass_mono le_sup_right).trans hmass
  rw [h.len_ker_of_le _ hp, h.len_ker_of_le _ hq, h.len_ker_of_le _ hmass,
      h.len_ker_of_le _ ((Profile.mass_mono inf_le_left).trans hp),
      ← mul_add, ← mul_add, sub_add_sub_comm, sub_add_sub_comm T.width (P ⊔ Q).mass,
      ← Profile.mass_add, ← Profile.mass_add]
  have e : (P ⊔ Q) + (P ⊓ Q) = P + Q := by
    ext z
    exact max_add_min (P z) (Q z)
  rw [e]

lemma le_ker_finset_sup {ι : Type*} (s : Finset ι) (P : ι → Profile G)
    {U : W.G.Cut} (hu : U ≤ (W.η.ob T.obj).full) :
    U ≤ T.ker (s.sup P) ↔ ∀ i ∈ s, U ≤ T.ker (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    change _ ≤ T.ker 0 ↔ _
    simp [h.ker_zero, hu]
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, h.ker_sup, le_inf_iff, ih, Finset.forall_mem_insert]

lemma ker_finset_sup' {ι : Type*} (s : Finset ι) (hne : s.Nonempty) (P : ι → Profile G) :
    T.ker (s.sup P) = s.inf' hne (fun i => T.ker (P i)) := by
  obtain ⟨i, hi⟩ := hne
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun _ hm => h.ker_anti (Finset.le_sup hm)
  · exact (h.le_ker_finset_sup _ _ ((Finset.inf'_le _ hi).trans (h.ker_le _))).mpr
      fun _ hm => Finset.inf'_le _ hm

end OAI.NumberTheory.BSD.RADCOM.Kernel.Basic
