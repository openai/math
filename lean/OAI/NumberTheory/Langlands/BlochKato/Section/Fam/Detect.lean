module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Beta
public import OAI.NumberTheory.Langlands.BlochKato.Section.GenericLimit
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.BasicAPI

/-!
# Detection of boundary gaps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

namespace Fam

variable {D : DivSys} (F : Fam D)

theorem bdGap_cut_zero (p x y) :
    F.bdGap (F.cut p x) (F.cut p y) = 0 ↔ F.bdGap x y = 0 := by
  simp only [bdGap_zero, genGap_cut, beta_cut]

variable [F.Sound] {x : F} {d : D}

/-- Integral detection. -/
theorem detect_beta (hx : x ≤ F.scalar 0) (hd : 0 ≤ d)
    (hs : ∀ i, F.beta i x (F.scalar d) = 0) : x ≤ F.scalar d := by
  by_contra h
  obtain ⟨i,a,c,hc,k⟩ := F.valid.detect hx hd h
  have hz : F.band i a x (F.scalar d) = 0 := by
    refine nonpos_iff_eq_zero.mp (le_trans ?_ (hs i).le)
    rw [F.beta_out i hx hd]
    exact le_iSup_of_le a le_rfl
  have lim := (F.band_limit i a ⟨0,hx⟩ (F.scalar d)).lim
  rw [hz] at lim
  have pos : 0 < ofReal c := ENNReal.ofReal_pos.mpr hc
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((lim.eventually_lt_const pos).and
    (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨t,ht,h⟩ := k b
  obtain ⟨lt,pt⟩ := hb t ht
  apply not_le_of_gt lt
  rw [mul_comm c, ENNReal.ofReal_mul pt.le] at h
  exact (show ofReal c = ofReal (1 / t) * (ofReal t * ofReal c) by
    rw [← mul_assoc, Packs.inv_mul t pt, one_mul]).trans_le (mul_le_mul_right h _)

theorem detect_beta_all (hs : ∀ i, F.beta i x (F.scalar d) = 0) : x ≤ F.scalar d := by
  rw [← F.exhaust_inf x]
  refine iSup_le fun p => ?_
  obtain ⟨q,hq⟩ := D.exists_le ((p : D) ⊓ d)
  obtain ⟨hqp,hqd⟩ := le_inf_iff.mp hq
  rw [← (F.cut (-q)).le_iff_le, cut_scalar]
  apply F.detect_beta
  · refine ((F.cut _).monotone (inf_le_right.trans (F.scalar_anti hqp))).trans ?_
    rw [cut_scalar, Submodule.coe_neg, neg_add_cancel]
  · rw [add_comm, Submodule.coe_neg, ← sub_eq_add_neg]; exact sub_nonneg.mpr hqd
  intro i
  rw [← cut_scalar, beta_cut]
  exact nonpos_iff_eq_zero.mp (((F.beta i).mono_left inf_le_left).trans_eq (hs i))

theorem bd_eq (x) : F.bd x = F.bdGap.sat x := by
  apply F.bd_of
  · intro d
    exact le_antisymm
      (F.detect_beta_all (F.bdGap_zero.mp (Gap.Lower.sat_zero F.lower_bdGap _)).2)
      (F.bdGap.le_sat _)
  · have h := F.gen_le_gen.mpr (F.bdGap_zero.mp (Gap.Lower.sat_zero F.lower_bdGap ⊥)).1
    rw [gen_bot] at h
    exact F.gen_bot_iff.mp (bot_unique h)

theorem le_bd_iff {x y} :
    x ≤ F.bd y ↔ F.gen x ≤ F.gen y ∧ ∀ i, F.beta i x y = 0 := by
  rw [bd_eq, Gap.Lower.le_sat_iff F.lower_bdGap, bdGap_zero, gen_le_gen]

theorem cut_bd (p x) : F.cut p (F.bd x) = F.bd (F.cut p x) := by
  refine eq_of_forall_le_iff fun y => ?_
  rw [le_cut_iff, bd_eq, bd_eq, Gap.Lower.le_sat_iff F.lower_bdGap,
    Gap.Lower.le_sat_iff F.lower_bdGap,
    ← bdGap_cut_zero F p, cut_cut_neg]

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
