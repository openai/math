module

public import OAI.NumberTheory.BSD.C04.D.Uncross
public import OAI.NumberTheory.BSD.C04.D.Cost
public import OAI.NumberTheory.BSD.C04.Ambient.Match
public import OAI.NumberTheory.BSD.C04.Down.Flag

/-!
# Transfer on a single color

Apply maximal flat argument for ranks and uncrossing for cost.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory Set

namespace OAI.NumberTheory.BSD.C04

variable {α : Type} [Fintype α] {h : ℝ} {a : α → ℝ}

section Specs

variable {L : Type*} [RankLat L]

namespace DownRep

variable (D : DownRep h a L)

lemma testAction : TestAction h D.flag where
  zero := D.flag_const_zero
  nonneg hf := D.flag_nonneg hf.anti
  smul hf _ hr := (D.dil_flag hf.anti hr.le).symm
  add hf hg := (D.cadd_flag hf.anti hg.anti hf.nonneg hg.nonneg).symm
  sup hf hg := (D.sup_flag hf.anti hg.anti).symm
  shaved {f} hf {ε} hε := by
    rw [D.shift_flag hf.anti (neg_nonpos.mpr hε)]
    unfold shave; simp only [sub_eq_add_neg]
    exact D.flag_posPart (hf.anti.add antitone_const)

/-- As required for a color in the finite first diagram. -/
def Specs (S : SpecSet L) : Prop :=
  ∀ β : α → ℝ, 0 ≤ β → S.flag (D.profile h β)

namespace Specs

variable {D} {S : SpecSet L} (hs : D.Specs S)
include hs

lemma profile_flag {β : α → ℝ} {t : ℝ} (hβ : 0 ≤ β) (ht : t ≤ h) :
    S.flag (D.profile t β) := by
  have hε := sub_nonneg.mpr ht
  have hh := D.testAction.shaved (IsTest.profile hβ le_rfl) hε
  rw [shave_profile _ _ hε, sub_sub_cancel] at hh
  rw [profile, hh]
  exact S.flag_sup (S.flag_shift (hs β hβ) _) S.flag_zero

lemma support {β : α → ℝ} {t : ℝ} (hβ : 0 ≤ β) (ht : t ≤ h) :
    S.cut (D.cut (profileSupport t β)) := by
  rw [← D.scut_profile_zero]
  exact S.cut_scut (hs.profile_flag hβ ht) _

lemma flag {f} (hf : IsTest h f) : S.flag (D.flag f) := by
  induction hf with
  | zero => rw [D.testAction.zero]; exact S.flag_zero
  | atom hβ ht hr =>
      rw [D.testAction.smul (.profile hβ ht) hr]
      exact S.flag_dil (hs.profile_flag hβ ht) _
  | sup hf hg i j =>
      rw [D.testAction.sup hf hg]
      exact S.flag_sup i j

end Specs
end DownRep

variable {L' : Type*} [RankLat L'] {S : SpecSet L}
    (m : FlagMatch L L' S)
    {y : (Age α → ℝ) → F L} (H : TestAction h y)
    (hs : ∀ {f}, IsTest h f → S.flag (y f))

include H hs

lemma TestAction.transfer : TestAction h (m.flag ∘ y) where
  zero := by simp only [Function.comp_apply, H.zero, m.flag_zero]
  nonneg hf := (m.rel_flag (hs hf)).nonneg_iff.mpr (H.nonneg hf)
  smul hf _ hr := by simp only [Function.comp_apply, H.smul hf hr, m.flag_dil (hs hf)]
  add hf hg := by
    simp only [Function.comp_apply, H.add hf hg]
    apply m.flag_cadd (hs hf) (hs hg)
    rw [← H.add hf hg]
    exact hs (hf.add hg)
  sup hf hg := by simp only [Function.comp_apply, H.sup hf hg, m.flag_sup (hs hf) (hs hg)]
  shaved hf _ hε := by
    simp only [Function.comp_apply, H.shaved hf hε,
      m.flag_sup (S.flag_shift (hs hf) _) S.flag_zero, m.flag_shift (hs hf), m.flag_zero]

lemma TestAction.lattice_match :
    ∃ R : L → L' → Prop, LatticeMatch R ∧
      ∀ {f}, IsTest h f → ∀ t, R (scut (y f) t) (m.cut (scut (y f) t)) := by
  obtain ⟨P, hp, hp'⟩ := H.patch
  obtain ⟨Q, hq, hq'⟩ := (H.transfer m hs).patch
  obtain ⟨R, hr, hi⟩ := LatticeMatch.extend hp hq m.Cut m.Cut_bot
    (fun a b ↦ a.sup b) (fun a ↦ a.len_eq)
  refine ⟨R, hr, fun hf t ↦ ?_⟩
  rw [m.cut_scut (hs hf)]
  exact hi (hp' hf t) (hq' hf t) ((m.rel_flag (hs hf)).cut t)

omit H hs in
/-- All profile supports on one color in a lattice match. -/
theorem DownRep.Specs.lattice_match {D : DownRep h a L} (hD : D.Specs S) :
    ∃ R : L → L' → Prop, LatticeMatch R ∧
      ∀ {t β}, t ≤ h → 0 ≤ β →
        R (D.cut (profileSupport t β)) (m.cut (D.cut (profileSupport t β))) := by
  obtain ⟨R, hr, hi⟩ := D.testAction.lattice_match m hD.flag
  refine ⟨R, hr, ?_⟩
  intro t β ht hb
  rw [← D.scut_profile_zero]
  exact hi (.profile hb ht) 0

end Specs

section Costs

open Uncross

variable {V : Type*} {A : Ambient V}

lemma DownRep.CostBound.full {L : Type*} [RankLat L]
    {D : DownRep h a L} {ht : L → WithTop ℝ} {bd : ℝ → (α → ℝ) → ℝ}
    (hc : D.CostBound ht bd) (hh : 0 < h) (ha : ∀ i, 0 < a i) (s) :
    ht (D.cut s) ≤ ↑(len (D.cut s) * bd h a) :=
  hc _ _ ⟨hh, le_rfl⟩ (fun i ↦ ⟨ha i, le_rfl⟩) _ fun _ _ hx ↦
    ⟨(mem_ageBox.mp hx).1.2, fun i ↦ ((mem_ageBox.mp hx).2 i).2⟩

variable {D : DownRep h a A.L} {bd : ℝ → (α → ℝ) → ℝ}

lemma DownRep.CostBound.bounded (hc : D.CostBound A.ht bd)
    (hh : 0 < h) (ha : ∀ i, 0 < a i)
    {f : Age α → ℝ} (hf : Antitone f) (hf' : 0 ≤ f) :
    A.BoundedFlag (D.flag f) where
  capped := (D.flag_cap hf (hf' 0) (fun _ hx ↦ hf (ageBox_nonneg hx))).capped
  bound := by
    refine ⟨total A.L * max (bd h a) 0, fun t ↦ ?_⟩
    rcases le_or_gt 0 t with ht|ht
    · rw [D.scut_flag hf ht]
      refine le_trans (hc.full hh ha _) (WithTop.coe_le_coe.mpr ?_)
      exact (mul_le_mul_of_nonneg_left (le_max_left ..) (len_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (len_le_total _) (le_max_right ..))
    · have eq := scut_mono (D.flag_nonneg hf) t
      rw [scut_zero, ite_eq_left ht] at eq
      rw [top_unique eq]
      change A.ht ⊤ ≤ _
      rw [A.ht_top]
      exact WithTop.coe_nonneg.mpr (mul_nonneg (len_nonneg _) (le_max_right ..))

lemma DownRep.fee_eq {f : Age α → ℝ} (hf : Antitone f) :
    A.fee (D.flag f) = levelCost (A.ht ∘ D.cut) f := by
  rw [A.fee_eq_Ioi (D.flag_nonneg hf)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change A.charge (scut (D.flag f) t) = _
  rw [D.scut_flag hf (le_of_lt ht)]
  rfl

variable {K w : ℝ} {T : Threshold (Age α)}

lemma DownRep.CostBound.model (hc : D.CostBound A.ht bd)
    (hh : 0 < h) (ha : ∀ i, 0 < a i) (ha' : D.CostAdd A.ht K w T) :
    Model A h K w T D.flag where
  toTestAction := D.testAction
  bounded hf := hc.bounded hh ha hf.anti hf.nonneg
  additive hf hg _ hδ ht := by
    rw [D.fee_eq hf.anti, D.fee_eq hg.anti, D.fee_eq (hf.add hg).anti]
    exact ha' _ _ _ hf.continuous hf.anti hf.nonneg hg.continuous hg.anti hg.nonneg hδ ht

variable {B : Ambient V} {S : SpecSet A.L} (m : Match A B S)

lemma Match.bounded {f} (hf : S.flag f) (hb : A.BoundedFlag f) :
    B.BoundedFlag (m.flag f) where
  capped := (m.rel_flag hf).capped
  bound := by
    obtain ⟨r, hr⟩ := hb.bound
    exact ⟨r, fun t ↦ (m.ht_eq ((m.rel_flag hf).cut t)).trans_le (hr t)⟩

lemma Match.fee_flag {f} (hf : S.flag f) :
    B.fee (m.flag f) = A.fee f := by
  simp only [Ambient.fee, Ambient.charge, fun t ↦ m.ht_eq ((m.rel_flag hf).cut t)]

lemma Uncross.Model.transfer {y : (Age α → ℝ) → F A.L} (H : Model A h K w T y)
    (hs : ∀ {f}, IsTest h f → S.flag (y f)) :
    Model B h K w T (m.flag ∘ y) where
  toTestAction := H.toTestAction.transfer m.toFlagMatch hs
  bounded hf := m.bounded (hs hf) (H.bounded hf)
  additive hf hg _ hδ ht := by
    simp only [Function.comp_apply]
    rw [m.fee_flag (hs hf), m.fee_flag (hs hg), m.fee_flag (hs (hf.add hg))]
    exact H.additive hf hg hδ ht

end Costs

end OAI.NumberTheory.BSD.C04
