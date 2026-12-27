module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut

/-!
# Euler optimizers as subobjects

Every winning subobject must be saturated. Thus winning cuts lift to
winning subobjects, with largest winner lifting to largest and smallest
winner lifting to smallest. We characterize objects whose slopes are
all above or below a bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open SharedCat _root_.CategoryTheory CategoryTheory
variable {A : Arith} {X : A.C} {S : Subobject X} {b s t : ℝ} {P : Cut X}

/-- Euler characteristic of a subobject. -/
abbrev subchi (S : Subobject X) := chi (S : A.C)

lemma subchi_le_cutChi (S : Subobject X) (b : ℝ) :
    subchi S b ≤ cutChi (liftCut S) b := by
  unfold subchi chi cutChi
  rw [size_liftCut]
  exact add_le_add (subdeg_le_cutDeg S) le_rfl

lemma subchi_eq_cutChi_iff (S : Subobject X) (b : ℝ) :
    subchi S b = cutChi (liftCut S) b ↔ Saturated S := by
  unfold subchi chi cutChi
  rw [size_liftCut, add_left_inj]
  exact subdeg_eq_cutDeg S

lemma Rational.subchi_sat (h : Rational P) (b : ℝ) :
    subchi (sat P) b = cutChi P b := by
  rw [(subchi_eq_cutChi_iff ..).mpr h.saturated, h.liftCut_sat]

lemma subchi_le_Hcut (h : liftCut S ≤ P) (b : ℝ) :
    subchi S b ≤ Hcut P b :=
  (subchi_le_cutChi ..).trans (Rational.le_Hcut ⟨S,rfl⟩ h b)

lemma subchi_le_H0 (S : Subobject X) (b : ℝ) :
    subchi S b ≤ H0 X b :=
  subchi_le_Hcut le_top b

lemma H0_le {r : ℝ} (h : ∀ S : Subobject X, subchi S b ≤ r) : H0 X b ≤ r :=
  H0_le_cuts fun _ hT ↦ (hT.subchi_sat b).ge.trans (h _)

@[simp] lemma subchi_bot (X : A.C) (b : ℝ) :
    subchi (⊥ : Subobject X) b = 0 := by
  rw [subchi, chi, ← size_liftCut, liftCut_bot, size_bot, mul_zero, add_zero]
  exact subdeg_bot X

@[simp] lemma subchi_top (X : A.C) (b : ℝ) :
    subchi (⊤ : Subobject X) b = chi X b := by
  rw [subchi, chi, ← size_liftCut, liftCut_top, size_cut_top, chi, add_left_inj]
  exact subdeg_top X

/-- A winning subobject at **slope** `s`. -/
def Winning (S : Subobject X) (s : ℝ) : Prop :=
  subchi S (-s) = H0 X (-s)

lemma winning_of_ge (h : H0 X (-s) ≤ subchi S (-s)) : Winning S s :=
  (subchi_le_H0 ..).antisymm h

lemma Winning.value (h : Winning S s) : subchi S (-s) = H0 X (-s) := h

lemma Winning.wins (h : Winning S s) : Wins ⊥ ⊤ (-s) (liftCut S) :=
  Rational.wins_of_ge ⟨S,rfl⟩ bot_le le_top (h.value.ge.trans (subchi_le_cutChi ..))

lemma Winning.saturated (h : Winning S s) : Saturated S :=
  (subchi_eq_cutChi_iff S (-s)).mp (h.value.trans h.wins.value.symm)

lemma Wins.winning (h : Wins ⊥ ⊤ (-s) P) : Winning (sat P) s :=
  (h.rational.subchi_sat _).trans h.value

lemma winning_geSub (X : A.C) (s : ℝ) : Winning (geSub X s) s :=
  (wins_geCut X s).winning

lemma subchi_geSub (X : A.C) (s : ℝ) :
    subchi (geSub X s) (-s) = H0 X (-s) :=
  winning_geSub X s

lemma saturated_geSub (X : A.C) (s : ℝ) : Saturated (geSub X s) :=
  (winning_geSub X s).saturated

@[simp] lemma liftCut_geSub (X : A.C) (s : ℝ) : liftCut (geSub X s) = geCut X s :=
  (rational_geCut X s).liftCut_sat

lemma antitone_geSub (X : A.C) : Antitone (geSub X) :=
  fun _ _ h ↦ (rational_geCut X _).sat_mono (rational_geCut X _) (antitone_geCut X h)

lemma winning_gtSub (X : A.C) (s : ℝ) : Winning (gtSub X s) s :=
  (wins_gtCut X s).winning

lemma subchi_gtSub (X : A.C) (s : ℝ) :
    subchi (gtSub X s) (-s) = H0 X (-s) :=
  winning_gtSub X s

lemma saturated_gtSub (X : A.C) (s : ℝ) : Saturated (gtSub X s) :=
  (winning_gtSub X s).saturated

@[simp] lemma liftCut_gtSub (X : A.C) (s : ℝ) : liftCut (gtSub X s) = gtCut X s :=
  (rational_gtCut X s).liftCut_sat

lemma antitone_gtSub (X : A.C) : Antitone (gtSub X) :=
  fun _ _ h ↦ (rational_gtCut X _).sat_mono (rational_gtCut X _) (antitone_gtCut X h)

lemma Winning.le_geSub (h : Winning S s) : S ≤ geSub X s := by
  rw [← h.saturated.sat_liftCut]
  exact h.wins.rational.sat_mono (rational_geCut X _) h.wins.le_GE

lemma Winning.gtSub_le (h : Winning S s) : gtSub X s ≤ S := by
  rw [← h.saturated.sat_liftCut]
  exact (rational_gtCut X _).sat_mono h.wins.rational h.wins.GT_le

lemma gtSub_le_geSub (X : A.C) (s : ℝ) : gtSub X s ≤ geSub X s :=
  (winning_gtSub X s).le_geSub

lemma geSub_le_gtSub (X : A.C) (h : s < t) : geSub X t ≤ gtSub X s :=
  (rational_geCut X t).sat_mono (rational_gtCut X s) (geCut_le_gtCut X h)

lemma exists_subchi_eq (X : A.C) (b : ℝ) :
    ∃ S : Subobject X, subchi S b = H0 X b :=
  ⟨geSub X (-b), by simpa only [neg_neg] using subchi_geSub X (-b)⟩

/-! ## Slope bounds -/

lemma SlopesGE.H1_zero (h : SlopesGE X s) : H1 X (-s) = 0 := h
lemma SlopesLE.H0_zero (h : SlopesLE X s) : H0 X (-s) = 0 := h

lemma slopesGE_iff_winning : SlopesGE X s ↔ Winning (⊤ : Subobject X) s := by
  rw [SlopesGE, Winning, subchi_top, H1, sub_eq_zero, eq_comm]

lemma slopesLE_iff_winning : SlopesLE X s ↔ Winning (⊥ : Subobject X) s := by
  rw [SlopesLE, Winning, subchi_bot, eq_comm]

lemma slopesGE_iff : SlopesGE X s ↔ geSub X s = ⊤ := by
  rw [slopesGE_iff_winning]
  exact ⟨fun h ↦ top_le_iff.mp h.le_geSub, fun h ↦ h ▸ winning_geSub X s⟩

lemma slopesLE_iff : SlopesLE X s ↔ gtSub X s = ⊥ := by
  rw [slopesLE_iff_winning]
  exact ⟨fun h ↦ le_bot_iff.mp h.gtSub_le, fun h ↦ h ▸ winning_gtSub X s⟩

lemma SlopesGT.ge (h : SlopesGT X s) : SlopesGE X s :=
  slopesGE_iff.mpr (top_le_iff.mp ((show gtSub X s = ⊤ from h).ge.trans (gtSub_le_geSub ..)))

lemma SlopesLT.le (h : SlopesLT X s) : SlopesLE X s :=
  slopesLE_iff.mpr (le_bot_iff.mp ((gtSub_le_geSub ..).trans_eq h))

lemma SlopesGE.H0_eq_chi (h : SlopesGE X s) : H0 X (-s) = chi X (-s) :=
  sub_eq_zero.mp h

lemma SlopesGE.subchi_le (h : SlopesGE X s) (S : Subobject X) :
    subchi S (-s) ≤ chi X (-s) :=
  (subchi_le_H0 ..).trans_eq h.H0_eq_chi

lemma SlopesLE.subchi_nonpos (h : SlopesLE X s) (S : Subobject X) :
    subchi S (-s) ≤ 0 :=
  (subchi_le_H0 ..).trans_eq h

lemma slopesGE_of_subchi_le (h : ∀ S : Subobject X, subchi S (-s) ≤ chi X (-s)) :
    SlopesGE X s :=
  sub_eq_zero.mpr ((H0_le h).antisymm (chi_le_H0 ..))

lemma slopesLE_of_subchi_nonpos (h : ∀ S : Subobject X, subchi S (-s) ≤ 0) :
    SlopesLE X s :=
  (H0_le h).antisymm (H0_nonneg ..)

lemma SlopesGT.subchi_lt (h : SlopesGT X s) (hS : S ≠ ⊤) :
    subchi S (-s) < chi X (-s) := by
  rw [← h.ge.H0_eq_chi]
  refine lt_of_not_ge fun h' ↦ hS (top_le_iff.mp ?_)
  exact (show gtSub X s = ⊤ from h).ge.trans (winning_of_ge h').gtSub_le

lemma SlopesLT.subchi_neg (h : SlopesLT X s) (hS : S ≠ ⊥) :
    subchi S (-s) < 0 := by
  rw [← h.le.H0_zero]
  refine lt_of_not_ge fun h' ↦ hS (le_bot_iff.mp ?_)
  exact (winning_of_ge h').le_geSub.trans_eq h

lemma slopesGT_of_subchi_lt (h : ∀ S : Subobject X, S ≠ ⊤ → subchi S (-s) < chi X (-s)) :
    SlopesGT X s :=
  by_contra fun hn ↦ (h _ hn).not_ge ((chi_le_H0 ..).trans (subchi_gtSub X s).ge)

lemma slopesLT_of_subchi_neg (h : ∀ S : Subobject X, S ≠ ⊥ → subchi S (-s) < 0) :
    SlopesLT X s :=
  by_contra fun hn ↦ (h _ hn).not_ge ((H0_nonneg ..).trans (subchi_geSub X s).ge)

lemma SlopesGE.gt_of_lt (h : SlopesGE X t) (hst : s < t) : SlopesGT X s :=
  top_le_iff.mp ((slopesGE_iff.mp h).ge.trans (geSub_le_gtSub X hst))

lemma SlopesLE.lt_of_lt (h : SlopesLE X s) (hst : s < t) : SlopesLT X t :=
  le_bot_iff.mp ((geSub_le_gtSub X hst).trans (slopesLE_iff.mp h).le)

lemma SlopesGE.mono (h : SlopesGE X t) (hst : s ≤ t) : SlopesGE X s :=
  slopesGE_iff.mpr (top_le_iff.mp ((slopesGE_iff.mp h).ge.trans (antitone_geSub X hst)))

lemma SlopesLE.mono (h : SlopesLE X s) (hst : s ≤ t) : SlopesLE X t :=
  slopesLE_iff.mpr (le_bot_iff.mp ((antitone_gtSub X hst).trans (slopesLE_iff.mp h).le))

lemma SlopesGE.chi_nonneg (h : SlopesGE X s) : 0 ≤ chi X (-s) :=
  (H0_nonneg ..).trans_eq h.H0_eq_chi

lemma SlopesLE.chi_nonpos (h : SlopesLE X s) : chi X (-s) ≤ 0 :=
  (chi_le_H0 ..).trans_eq h

lemma SlopesGE.le_deg (h : SlopesGE X s) : s * mass X ≤ deg X := by
  simpa only [chi, neg_mul, ← sub_eq_add_neg, sub_nonneg] using h.chi_nonneg

lemma SlopesLE.deg_le (h : SlopesLE X s) : deg X ≤ s * mass X := by
  simpa only [chi, neg_mul, ← sub_eq_add_neg, sub_nonpos] using h.chi_nonpos

lemma Semistable.deg_eq (h : Semistable X s) : deg X = s * mass X :=
  h.le.deg_le.antisymm h.ge.le_deg

lemma Semistable.chi_zero (h : Semistable X s) : chi X (-s) = 0 :=
  h.le.chi_nonpos.antisymm h.ge.chi_nonneg

lemma SlopesLE.bundle (h : SlopesLE X s) : Bundle X := by
  refine ⟨fun S hS ↦ ?_⟩
  by_contra hn
  have pos : 0 < deg (S : A.C) := A.deg_pos_torsion _ hS hn
  have zero : mass (S : A.C) = 0 := (Length.std _).zero' hS
  have le := h.subchi_nonpos S
  rw [subchi, chi, zero, mul_zero, add_zero] at le
  exact pos.not_ge le

lemma semistable_of_le (h : SlopesLE X s) (hdeg : s * mass X ≤ deg X) :
    Semistable X s := by
  refine ⟨h, slopesGE_of_subchi_le fun S ↦ (h.subchi_nonpos S).trans ?_⟩
  rw [chi, neg_mul, ← sub_eq_add_neg]
  exact sub_nonneg.mpr hdeg

lemma semistable_of_ge (h : SlopesGE X s) (hdeg : deg X ≤ s * mass X) :
    Semistable X s := by
  refine ⟨slopesLE_of_subchi_nonpos fun S ↦ (h.subchi_le S).trans ?_, h⟩
  rw [chi, neg_mul, ← sub_eq_add_neg]
  exact sub_nonpos.mpr hdeg

lemma semistable_zero (X : A.C) [Neutral X] : Semistable X 0 := by
  refine semistable_of_le (slopesLE_of_subchi_nonpos fun S ↦ ?_) ?_
  · rw [subchi, neg_zero, chi, zero_mul, add_zero]
    exact Neutral.deg_sub S
  · rw [zero_mul, Neutral.deg_zero]

lemma Semistable.neutral (h : Semistable X 0) : Neutral X := by
  let := h.le.bundle
  refine ⟨?_, fun S ↦ ?_⟩
  · rw [h.deg_eq, zero_mul]
  · simpa only [subchi, neg_zero, chi, zero_mul, add_zero] using h.le.subchi_nonpos S

lemma Semistable.H0_eq (h : Semistable X s) (b : ℝ) :
    H0 X b = max (s+b) 0 * mass X := by
  rcases le_total s (-b) with hsb | hbs
  · have := (h.le.mono hsb).H0_zero
    rw [neg_neg] at this
    rw [this, max_eq_right (by linarith), zero_mul]
  · have := (h.ge.mono hbs).H0_eq_chi
    rw [neg_neg] at this
    rw [this, chi, h.deg_eq, max_eq_left (by linarith), add_mul]

lemma H0_neutral (X : A.C) [Neutral X] (b : ℝ) : H0 X b = max b 0 * mass X := by
  simpa only [zero_add] using (semistable_zero X).H0_eq b

lemma H1_neutral (X : A.C) [Neutral X] {b : ℝ} (hb : 0 ≤ b) : H1 X b = 0 := by
  have h := ((semistable_zero X).ge.mono (neg_nonpos.mpr hb)).H1_zero
  rwa [neg_neg] at h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
