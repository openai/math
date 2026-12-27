module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CutOpt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut

/-!
# Universal maxima and HN cuts

`geCut`, `gtCut` are the extremal Euler optimizers at every slope; their
`Wins` witnesses (`wins_geCut`, `wins_gtCut`) can be used for all
interval optimizer facts. This file records the most common consequences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open Filter SharedCat
open scoped Topology

variable {A : Arith} {X : A.C} {P Q : Cut X} {b c s t : ℝ}

@[simp] lemma cutChi_top (X : A.C) (b : ℝ) :
    cutChi (⊤ : Cut X) b = chi X b := by
  rw [cutChi, cutDeg_top, size_cut_top, chi]

lemma cutChi_bot_eq (X : A.C) (b : ℝ) :
    cutChi (⊥ : Cut X) b = cutDeg (⊥ : Cut X) := by
  rw [cutChi, LengthLattice.isSize.bot, mul_zero, add_zero]

@[simp] lemma cutChi_bot (X : A.C) [Bundle X] (b : ℝ) :
    cutChi (⊥ : Cut X) b = 0 :=
  (cutChi_bot_eq X b).trans (cutDeg_bot X)

lemma Rational.le_Hcut (h : Rational P) (he : P ≤ Q) (b : ℝ) :
    cutChi P b ≤ Hcut Q b :=
  h.le_betweenH bot_le he b

lemma Rational.le_H0 (h : Rational P) (b : ℝ) : cutChi P b ≤ H0 X b :=
  h.le_Hcut le_top b

lemma Hcut_le {r : ℝ} (h : ∀ P : Cut X, Rational P → P ≤ Q → cutChi P b ≤ r) :
    Hcut Q b ≤ r :=
  (hasRational_bot Q).betweenH_le fun P hp _ ↦ h P hp

lemma exists_Hcut (Q : Cut X) (b : ℝ) :
    ∃ P : Cut X, Rational P ∧ P ≤ Q ∧ cutChi P b = Hcut Q b :=
  ((hasRational_bot Q).exists_wins b).imp fun _ h ↦ ⟨h.rational,h.upper,h.value⟩

lemma H0_le_cuts {r : ℝ} (h : ∀ P : Cut X, Rational P → cutChi P b ≤ r) :
    H0 X b ≤ r :=
  Hcut_le fun P hp _ ↦ h P hp

lemma Hcut_mono (h : P ≤ Q) (b : ℝ) : Hcut P b ≤ Hcut Q b :=
  Hcut_le fun _ hp hp' ↦ hp.le_Hcut (hp'.trans h) b

lemma Hcut_super (P Q : Cut X) (b : ℝ) :
    Hcut P b + Hcut Q b ≤ Hcut (P ⊓ Q) b + Hcut (P ⊔ Q) b := by
  obtain ⟨P',hp,lp,ep⟩ := exists_Hcut P b
  obtain ⟨Q',hq,lq,eq⟩ := exists_Hcut Q b
  rw [← ep, ← eq]
  exact (cutChi_super hp hq b).trans (add_le_add
    ((hp.inf hq).le_Hcut (inf_le_inf lp lq) b)
    ((hp.sup hq).le_Hcut (sup_le_sup lp lq) b))

@[simp] lemma Hcut_top (X : A.C) (b : ℝ) : Hcut (⊤ : Cut X) b = H0 X b := rfl

lemma Hcut_bot_eq (X : A.C) (b : ℝ) : Hcut (⊥ : Cut X) b = cutDeg (⊥ : Cut X) := by
  obtain ⟨P,hp,lp,ep⟩ := exists_Hcut (⊥ : Cut X) b
  rw [← ep, le_bot_iff.mp lp, cutChi_bot_eq]

@[simp] lemma Hcut_bot (X : A.C) [Bundle X] (b : ℝ) : Hcut (⊥ : Cut X) b = 0 :=
  (Hcut_bot_eq X b).trans (cutDeg_bot X)

lemma Hcut_nonneg (P : Cut X) (b : ℝ) : 0 ≤ Hcut P b :=
  (cutDeg_bot_nonneg X).trans ((Hcut_bot_eq X b).ge.trans (Hcut_mono bot_le b))

lemma monotone_Hcut (P : Cut X) : Monotone (Hcut P) := (hasRational_bot P).monotone

lemma lim_Hcut_atBot (P : Cut X) :
    Tendsto (Hcut P) atBot (𝓝 (cutDeg (⊥ : Cut X))) := by
  simpa only [LengthLattice.isSize.bot, mul_zero, sub_zero] using!
    (hasRational_bot P).lim_lower (rational_bot X)

lemma Rational.lim_Hcut (h : Rational P) :
    Tendsto (fun b ↦ Hcut P b - b * size P) atTop (𝓝 (cutDeg P)) :=
  (hasRational_bot P).lim_upper h

lemma rational_of_Hcut (r : ℝ) (h : ∃ᶠ b in atTop, r + b * size P ≤ Hcut P b) :
    Rational P ∧ r ≤ cutDeg P :=
  (hasRational_bot P).rational_upper r h

variable (X)

lemma chi_le_H0 (b : ℝ) : chi X b ≤ H0 X b := by
  rw [← cutChi_top]
  exact (rational_top X).le_H0 b

lemma H0_nonneg (b : ℝ) : 0 ≤ H0 X b := Hcut_nonneg ⊤ b
lemma H1_nonneg (b : ℝ) : 0 ≤ H1 X b := sub_nonneg.mpr (chi_le_H0 X b)
lemma H0_sub_H1 (b : ℝ) : H0 X b - H1 X b = chi X b := sub_sub_cancel _ _

lemma monotone_H0 : Monotone (H0 X) := monotone_Hcut _

lemma H0_sub_H0_le (hbc : b ≤ c) :
    H0 X c - H0 X b ≤ (c-b)*mass X := by
  rw [← size_cut_top]
  exact (hasRational_bot (⊤ : Cut X)).incr_upper hbc

lemma antitone_H1 : Antitone (H1 X) := by
  intro b c hbc
  unfold H1 chi
  linarith only [H0_sub_H0_le X hbc]

lemma H1_sub_H1_le (hbc : b ≤ c) :
    H1 X b - H1 X c ≤ (c-b)*mass X := by
  unfold H1 chi
  linarith only [monotone_H0 X hbc]

lemma lim_H0_tors : Tendsto (H0 X) atBot (𝓝 (cutDeg (⊥ : Cut X))) :=
  lim_Hcut_atBot ⊤

lemma lim_H0 [Bundle X] : Tendsto (H0 X) atBot (𝓝 0) := by
  simpa only [cutDeg_bot] using lim_H0_tors X

lemma lim_H1 : Tendsto (H1 X) atTop (𝓝 0) := by
  have ht := (rational_top (X := X)).lim_Hcut
  rw [cutDeg_top, size_cut_top] at ht
  rw [← sub_self (deg X)]
  convert ht.sub_const (deg X) using 1
  ext b
  rw [H1, chi, Hcut_top, add_comm, sub_add_eq_sub_sub]

lemma wins_geCut (s : ℝ) : Wins ⊥ ⊤ (-s) (geCut X s) :=
  (hasRational_bot _).winsGE s

lemma wins_gtCut (s : ℝ) : Wins ⊥ ⊤ (-s) (gtCut X s) :=
  (hasRational_bot _).winsGT s

lemma rational_geCut (s : ℝ) : Rational (geCut X s) := (wins_geCut X s).rational
lemma rational_gtCut (s : ℝ) : Rational (gtCut X s) := (wins_gtCut X s).rational

lemma cutChi_geCut (s : ℝ) : cutChi (geCut X s) (-s) = H0 X (-s) :=
  (wins_geCut X s).value

lemma cutChi_gtCut (s : ℝ) : cutChi (gtCut X s) (-s) = H0 X (-s) :=
  (wins_gtCut X s).value

lemma gtCut_le_geCut (s : ℝ) : gtCut X s ≤ geCut X s :=
  (wins_gtCut X s).le_GE

lemma geCut_le_gtCut (h : s < t) : geCut X t ≤ gtCut X s :=
  (hasRational_bot _).GE_le_GT h

lemma antitone_geCut : Antitone (geCut X) := (hasRational_bot _).antitone_GE
lemma antitone_gtCut : Antitone (gtCut X) := (hasRational_bot _).antitone_GT

lemma tendsto_geCut_left (s : ℝ) : Tendsto (geCut X) (𝓝[<] s) (𝓝 (geCut X s)) :=
  (hasRational_bot _).tendsto_GE (wins_geCut X) s

lemma tendsto_geCut_right (s : ℝ) : Tendsto (geCut X) (𝓝[>] s) (𝓝 (gtCut X s)) :=
  (hasRational_bot _).tendsto_GT (wins_geCut X) s

lemma tendsto_geCut_atTop : Tendsto (geCut X) atTop (𝓝 ⊥) :=
  (hasRational_bot _).tendsto_atTop (rational_bot X) (wins_geCut X)

lemma tendsto_geCut_atBot : Tendsto (geCut X) atBot (𝓝 ⊤) :=
  (hasRational_bot _).tendsto_atBot (rational_top X) (wins_geCut X)

lemma tendsto_gtCut_left (s : ℝ) : Tendsto (gtCut X) (𝓝[<] s) (𝓝 (geCut X s)) :=
  (hasRational_bot _).tendsto_GE (wins_gtCut X) s

lemma tendsto_gtCut_right (s : ℝ) : Tendsto (gtCut X) (𝓝[>] s) (𝓝 (gtCut X s)) :=
  (hasRational_bot _).tendsto_GT (wins_gtCut X) s

lemma tendsto_gtCut_atTop : Tendsto (gtCut X) atTop (𝓝 ⊥) :=
  (hasRational_bot _).tendsto_atTop (rational_bot X) (wins_gtCut X)

lemma tendsto_gtCut_atBot : Tendsto (gtCut X) atBot (𝓝 ⊤) :=
  (hasRational_bot _).tendsto_atBot (rational_top X) (wins_gtCut X)

lemma H0_support_ge (s b : ℝ) :
    (b - -s) * size (geCut X s) ≤ H0 X b - H0 X (-s) :=
  (wins_geCut X s).subgradient b

lemma H0_support_gt (s b : ℝ) :
    (b - -s) * size (gtCut X s) ≤ H0 X b - H0 X (-s) :=
  (wins_gtCut X s).subgradient b

/-! One-sided derivatives at width `b`, taking a positive increment
`u` going to zero on both sides. -/

variable {X} {L U : Cut X}

private lemma eventually_pos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin

lemma HasRational.deriv_right (h : HasRational L U) (b : ℝ) :
    Tendsto (fun u ↦ (betweenH L U (b+u) - betweenH L U b) / u)
      (𝓝[>] 0) (𝓝 (size (betweenGE L U (-b)))) := by
  have ht : Tendsto (fun u ↦ -(b+u)) (𝓝[>] 0) (𝓝[<] (-b)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).const_add b).neg
    · exact eventually_pos.mono fun u hu ↦ neg_lt_neg (show b < b+u by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((continuous_size.tendsto _).comp ((h.tendsto_GE h.winsGE (-b)).comp ht)) ?_ ?_
  · exact eventually_pos.mono fun u hu ↦ (le_div_iff₀ hu).mpr (by
      linarith only [(h.winsGE_neg b).subgradient (b+u)])
  · simp only [Function.comp_def]
    exact eventually_pos.mono fun u hu ↦ (div_le_iff₀ hu).mpr (by
      linarith only [(h.winsGE_neg (b+u)).subgradient b])

lemma HasRational.deriv_left (h : HasRational L U) (b : ℝ) :
    Tendsto (fun u ↦ (betweenH L U b - betweenH L U (b-u)) / u)
      (𝓝[>] 0) (𝓝 (size (betweenGT L U (-b)))) := by
  have ht : Tendsto (fun u ↦ -(b-u)) (𝓝[>] 0) (𝓝[>] (-b)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).const_sub b).neg
    · exact eventually_pos.mono fun u hu ↦ neg_lt_neg (show b-u < b by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((continuous_size.tendsto _).comp ((h.tendsto_GT h.winsGT (-b)).comp ht))
    tendsto_const_nhds ?_ ?_
  · simp only [Function.comp_def]
    exact eventually_pos.mono fun u hu ↦ (le_div_iff₀ hu).mpr (by
      linarith only [(h.winsGT_neg (b-u)).subgradient b])
  · exact eventually_pos.mono fun u hu ↦ (div_le_iff₀ hu).mpr (by
      linarith only [(h.winsGT_neg b).subgradient (b-u)])

variable (X)

lemma deriv_right_H0 (b : ℝ) :
    Tendsto (fun u ↦ (H0 X (b+u) - H0 X b) / u)
      (𝓝[>] 0) (𝓝 (size (geCut X (-b)))) :=
  (hasRational_bot (⊤ : Cut X)).deriv_right b

lemma deriv_left_H0 (b : ℝ) :
    Tendsto (fun u ↦ (H0 X b - H0 X (b-u)) / u)
      (𝓝[>] 0) (𝓝 (size (gtCut X (-b)))) :=
  (hasRational_bot (⊤ : Cut X)).deriv_left b

lemma deriv_right_H1 (b : ℝ) :
    Tendsto (fun u ↦ (H1 X (b+u) - H1 X b) / u)
      (𝓝[>] 0) (𝓝 (size (geCut X (-b)) - mass X)) := by
  refine ((deriv_right_H0 X b).sub_const _).congr' ?_
  filter_upwards [eventually_pos] with u hu
  rw [H1, H1, chi, chi, div_sub' hu.ne']
  ring

lemma deriv_left_H1 (b : ℝ) :
    Tendsto (fun u ↦ (H1 X b - H1 X (b-u)) / u)
      (𝓝[>] 0) (𝓝 (size (gtCut X (-b)) - mass X)) := by
  refine ((deriv_left_H0 X b).sub_const _).congr' ?_
  filter_upwards [eventually_pos] with u hu
  rw [H1, H1, chi, chi, div_sub' hu.ne']
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
