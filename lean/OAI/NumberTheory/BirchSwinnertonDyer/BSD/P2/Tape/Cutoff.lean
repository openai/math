module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Degree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Tape
open H SharedCat

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good]
  {p : Seam} {w : ℝ}

lemma mu_cut_lt (hp : 0 ≤ p) (hw : p.mu < w) (i : ℝ) : (p.cut i).mu < w :=
  (Profile.mu_mono (Seam.cut_le hp i)).trans_lt hw

lemma lim_cut_deg (hp : 0 ≤ p) (hw : p.mu < w) :
    Tendsto (fun i => cutDeg (T.kernel w (p.cut i).toProfile)) atTop
      (𝓝 (-((w - p.mu) * p.nu + p.energy))) := by
  refine (((p.tendsto_mu_cut.const_sub w).mul p.tendsto_nu_cut).add
    p.tendsto_energy_cut).neg.congr (fun i => ?_)
  exact neg_eq_iff_eq_neg.mpr (T.cutDeg_kernel (Seam.cut_nonneg hp i)
    (p.cut_compact i) (p.cut i).bv (mu_cut_lt hp hw i)).symm

lemma cut_deg_bound (hp : 0 ≤ p) (hw : p.mu < w) :
    Rational (T.kernel w p.toProfile) ∧
      -((w - p.mu) * p.nu + p.energy) ≤ cutDeg (T.kernel w p.toProfile) := by
  refine le_cutDeg_of_tendsto ?_ (T.lim_cut_deg hp hw) (Eventually.of_forall fun i =>
    ⟨T.rational_kernel (Seam.cut_nonneg hp i) (p.cut_compact i) (p.cut i).bv, le_rfl⟩)
  refine T.tendsto_kernel w hp (Eventually.of_forall (Seam.cut_nonneg hp)) ?_
  have l := p.tendsto_mu_cut.const_sub p.mu
  rw [sub_self] at l
  refine l.congr (fun i => ?_)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Seam.cut_le hp i)), Profile.mu_sub]

lemma rational_kernel_seam (hp : 0 ≤ p) (w : ℝ) :
    Rational (T.kernel w p.toProfile) := by
  rcases le_or_gt w p.mu with hw | hw
  · rw [(T.kernel_eq_bot_iff _ hp).mpr hw]
    exact rational_bot _
  exact (T.cut_deg_bound hp hw).1

lemma Hcut_kernel_seam (hp : 0 ≤ p) (w : ℝ) :
    Hcut (T.kernel w p.toProfile) p.nu = 0 := by
  refine le_antisymm (Hcut_le fun U hU le => ?_) (Hcut_nonneg ..)
  unfold cutChi
  refine le_of_tendsto ((p.tendsto_nu_cut.mul_const (size U)).const_add _)
    (Eventually.of_forall fun i => ?_)
  have h : (p.cut i).Lsc :=
    ⟨⟨Seam.cut_nonneg hp i, p.cut_compact i⟩,(p.cut i).continuous.lowerSemicontinuous⟩
  rw [← T.Hcut_kernel_zero w h]
  exact hU.le_Hcut (le.trans (T.kernel_antitone w h.nonneg (Seam.cut_le hp i))) _

lemma null_H1 (hp : 0 ≤ p) (en : p.energy = 0) (hw : p.mu < w)
    {b : ℝ} (hb : p.nu ≤ b) :
    H1 (sat (T.kernel w p.toProfile) : A.C) b = 0 := by
  obtain ⟨r,h⟩ := T.cut_deg_bound hp hw
  refine le_antisymm ((antitone_H1 _ hb).trans ?_) (H1_nonneg ..)
  rw [H1, r.H0_sat, ← subchi.eq_1, r.subchi_sat, Hcut_kernel_seam T hp,
    cutChi, T.size_kernel _ hp, posPart_of_nonneg (sub_nonneg.mpr hw.le)]
  rw [en] at h
  linarith

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
