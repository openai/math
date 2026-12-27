module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Cutoff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Pitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingPanel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CutOpt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation


namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2

namespace Seam

variable {p : Seam} {w : ℝ}

lemma uniform_panel (q : Seam) {d : ℝ} (hd : 0 < d) :
    ∃ T M, ∀ i j, ((q.cut i).panel T j false).mu ≤ d ∧ ((q.cut i).panel T j false).nu ≤ M := by
  obtain ⟨F,hF⟩ := q.level
  obtain ⟨k,C,hC,h⟩ := panel_mass F
  let B := P1.cutCost k * q.decayNorm (1/4) k
  have z := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).mul_const B
  rw [mul_zero, zero_mul] at z
  obtain ⟨x,l,hx⟩ := ((z.eventually (ge_mem_nhds hd)).and (eventually_ge_atTop 0)).exists
  let T := 4*x
  refine ⟨T,C * Real.exp (|T|/4 + T/2) * B,fun i j => ?_⟩
  obtain ⟨a,b⟩ := h _ (cut_atLevel hF i) T j false
  have bd : (q.cut i).decayNorm (1/4) k ≤ B :=
    cut_norm (q.smooth.hasDecay (by norm_num)) _ _
  rw [show |T|/4 - T/2 = -x by unfold T; rw [abs_of_nonneg]; ring; positivity] at a
  exact ⟨a.trans (le_trans (by gcongr) l), b.trans (by gcongr)⟩

structure Ready (q : Seam) (b : ℝ) : Prop where
  nonneg : 0 ≤ q
  nu : q.nu ≤ b
  en : q.energy = 0

lemma pairs (hp : 0 ≤ p) (hw : p.mu < w) :
    ∃ b, ∀ i, ∃ q r : Seam, Ready q b ∧ Ready r b ∧
      q.toProfile ⊓ r.toProfile = (p.cut i).toProfile ∧
      (q.toProfile ⊔ r.toProfile).mu < w := by
  obtain ⟨T,M,h⟩ := uniform_panel (-p) (show 0 < (w - p.mu)/3 by linarith)
  refine ⟨p.nu + M, fun i => ?_⟩
  let q := fun j => ((-p).cut i).panel T j false
  have n (j) : 0 ≤ q j := panel_nonneg _ _ _ _
  have f (j) : Ready (p.cut i + q j) (p.nu + M) := by
    refine ⟨add_nonneg (cut_nonneg hp i) (n _), ?_, energy_eq_zero.mpr ?_⟩
    · rw [toProfile_add, Profile.nu_add]
      exact add_le_add (Profile.nu_mono (cut_le hp i)) (h i j).2
    · rw [add_comm, ← sub_neg_eq_add, ← neg_cut]
      exact panel_nulls ..
  refine ⟨_,_,f 0, f 1, ?_, ?_⟩
  · have e : apart (q 0) (q 1) := panel_apart (by decide)
    ext z
    rcases e z with l|l
    · simpa [l] using n 1 z
    · simpa [l] using n 0 z
  · refine (Profile.mu_mono (q := (p.cut i).toProfile + (q 0).toProfile + (q 1).toProfile)
      ?_).trans_lt ?_
    · rw [toProfile_add,toProfile_add]
      exact sup_le (le_add_of_nonneg_right (n 1))
        (add_le_add (le_add_of_nonneg_right (n 0)) le_rfl)
    · rw [Profile.mu_add, Profile.mu_add]
      unfold q
      linarith only [hw, Profile.mu_mono (cut_le hp i), (h i 0).1, (h i 1).1]

end Seam

namespace Tape
open H SharedCat

variable {A : Arith} {X : A.C} {b w : ℝ}

structure Floor (P : Cut X) (b : ℝ) : Prop where
  rat : Rational P
  max : Hcut P b ≤ cutChi P b

lemma Floor.le {P Q : Cut X} (hp : Floor P b) (hq : Rational Q) :
    cutChi Q b ≤ cutChi (Q ⊔ P) b := by
  linarith only [cutChi_super hq hp.rat b, (hq.inf hp.rat).le_Hcut inf_le_right b, hp.max]

lemma Floor.sup {P Q : Cut X} (hp : Floor P b) (hq : Floor Q b) :
    Floor (P ⊔ Q) b := by
  refine ⟨hp.rat.sup hq.rat, Hcut_le fun U h le => ?_⟩
  have e := (hp.le h).trans (hq.le (h.sup hp.rat))
  rwa [sup_assoc, sup_eq_right.mpr le] at e

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good] {p : Seam}

lemma ready_floor (h : p.Ready b) (hw : p.mu < w) : Floor (T.kernel w p.toProfile) b := by
  have r := T.rational_kernel_seam h.nonneg w
  have e := T.null_H1 h.nonneg h.en hw h.nu
  rw [H1, r.H0_sat, ← subchi.eq_1, r.subchi_sat, sub_eq_zero] at e
  exact ⟨r,e.le⟩

lemma cut_floor (hp : 0 ≤ p) (hw : p.mu < w) :
    ∃ b, ∀ i, Floor (T.kernel w (p.cut i).toProfile) b := by
  obtain ⟨b,f⟩ := Seam.pairs hp hw
  refine ⟨b,fun i => ?_⟩
  obtain ⟨q,r,hq,hr,e,m⟩ := f i
  rw [← e, T.kernel_inf hq.nonneg hr.nonneg m.le]
  exact (T.ready_floor hq ((Profile.mu_mono le_sup_left).trans_lt m)).sup
    (T.ready_floor hr ((Profile.mu_mono le_sup_right).trans_lt m))

/-- Scope extension for the two-prime calculation. -/
public theorem pitched_smooth (hp : 0 ≤ p) : T.Pitched p.toProfile where
  nonneg := hp
  rational := T.rational_kernel_seam hp
  affine {w} hw := by
    obtain ⟨r,h⟩ := T.cut_deg_bound hp hw
    obtain ⟨b,f⟩ := T.cut_floor hp hw
    have h₂ := ge_of_tendsto ((T.lim_cut_deg hp hw).add
      ((p.tendsto_mu_cut.const_sub w).const_mul b))
      (b := cutChi (T.kernel w p.toProfile) b) (Eventually.of_forall fun i => by
        refine ((r.le_Hcut (T.kernel_antitone _ (Seam.cut_nonneg hp i)
          (Seam.cut_le hp i)) b).trans (f i).max).trans ?_
        rw [cutChi, T.size_kernel _ (Seam.cut_nonneg hp i),
          posPart_of_nonneg (sub_nonneg.mpr (mu_cut_lt hp hw i).le)])
    rw [cutChi, T.size_kernel _ hp, posPart_of_nonneg (sub_nonneg.mpr hw.le)] at h₂
    linarith

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
