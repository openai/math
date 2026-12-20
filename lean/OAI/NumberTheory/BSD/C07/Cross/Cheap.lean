module

public import OAI.NumberTheory.BSD.C07.Cross.Spec
public import OAI.NumberTheory.BSD.C07.Profile.API
public import OAI.NumberTheory.BSD.C08.Induce.Stable

import OAI.NumberTheory.BSD.C07.Profile.Slope
import OAI.NumberTheory.BSD.C07.Profile.Approx
import OAI.NumberTheory.BSD.C09.Wave.ProfileExtra
import OAI.NumberTheory.BSD.C03.Sat
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.BSD.Cross

variable {G : PhaseGroup}

/-- Short band × phase pair, outer part contained in a prescribed neighborhood
and inner part still a neighborhood. -/
theorem exists_patch_nhds (z : Z G) {s : Set (Z G)} (hs : s ∈ 𝓝 z)
    {L : ℝ} (hL : 0 < L) :
    ∃ (I : Band) (F U : Set G),
      IsCompact F ∧ IsOpen U ∧ F ⊆ U ∧ I.ell < L ∧
      {x | x.t ∈ I.Ioo ∧ x.g ∈ F} ∈ 𝓝 z ∧
      {x | x.t ∈ I.Ioo ∧ x.g ∈ U} ⊆ s := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨a, ha, h⟩ := exists_between (show 0 < min (min (L / 2) r) 0.27 by positivity)
  obtain ⟨⟨haL, har⟩, ha'⟩ := lt_min_iff.mp h |>.imp_left lt_min_iff.mp
  let I : Band := ⟨z.t - a, z.t + a, by cash, by cash⟩
  have hℓ : I.ell < L := by
    change z.t + a - (z.t - a) < L
    cash
  refine ⟨I, Metric.closedBall z.g (r / 2), Metric.ball z.g r,
    isCompact_closedBall _ _, Metric.isOpen_ball,
    Metric.closedBall_subset_ball (by cash), hℓ, ?_, ?_⟩
  · filter_upwards [Z.continuous_t.continuousAt (x := z)
        (show I.Ioo ∈ 𝓝 z.t from Ioo_mem_nhds (by change z.t - a < _; cash)
          (by change _ < z.t + a; cash)),
      Z.continuous_g.continuousAt (x := z) (Metric.closedBall_mem_nhds z.g (half_pos hr))]
      with x hx hx' using ⟨hx, hx'⟩
  · rintro x ⟨⟨hl, hu⟩, hg⟩
    apply hr'
    rw [Metric.mem_ball, Z.dist_eq]
    change z.t - a < _ at hl
    change _ < z.t + a at hu
    exact max_lt (by rw [Real.dist_eq, abs_lt]; constructor <;> cash) hg

/-- Reduction of uniform inner approximation on the nontrivial region of a
continuous profile to small boxes with a separated phase pair. To apply, take
`P K` to mean there is a suitable approximant globally ≤ `f` and also
≥ `f - ε` on `K`. -/
theorem patch_induction {f : Z G → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {ε w : ℝ} (hε : 0 < ε) (hw : 0 < w)
    (P : Set (Z G) → Prop)
    (empty : P ∅)
    (mono : ∀ ⦃s t⦄, s ⊆ t → P t → P s)
    (union : ∀ ⦃s t⦄, P s → P t → P (s ∪ t))
    (patch : ∀ (B : Box) (F U : Set G), IsCompact F → IsOpen U → F ⊆ U →
      B.m ≤ w →
      (∀ z, z.t ∈ B.band.Ioo → z.g ∈ U → B.h ≤ f z ∧ f z ≤ B.h + ε) →
      P {z | z.t ∈ B.band.Ioo ∧ z.g ∈ F}) :
    P {z | ε ≤ f z} := by
  have K : IsCompact (f ⁻¹' Ici ε) := hc.isCompact_preimage hf isClosed_Ici hε.not_ge
  refine K.induction_on (p := P) empty mono union ?_
  intro z hz
  change ε ≤ f z at hz
  let h := f z - ε / 2
  have hh : 0 < h := by dsimp [h]; cash
  have hU : {x | f x ∈ Ioo h (h + ε)} ∈ 𝓝 z :=
    hf.continuousAt (Ioo_mem_nhds (by dsimp [h]; cash) (by dsimp [h]; cash))
  obtain ⟨I, F, U, hF, hO, hFO, hI, hin, hout⟩ :=
    exists_patch_nhds z hU (div_pos hw hh)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hin, patch ⟨I, h, hh⟩ F U hF hO hFO ?_ ?_⟩
  · exact ((lt_div_iff₀' hh).mp hI).le
  · intro x hx hx'
    have hx'' := hout (show x ∈ _ from ⟨hx, hx'⟩)
    exact ⟨hx''.1.le, hx''.2.le⟩


variable {A : AC} {pr : Set Nat.Primes} {x : RDiag A pr}

/-- Tape cost separator input and union rule for estimates below. -/
structure Budget (M : Masks x G) : Prop where
  neutral (w : ℝ) : (x.tape w).Neutral
  tape_zero (w : ℝ) : M.tapeKer w 0 = ⊤
  tape_sup (w : ℝ) (P Q : Profile G) :
    M.tapeKer w (P ⊔ Q) = M.tapeKer w P ⊓ M.tapeKer w Q
  sep (F U : Set G) (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U) (I : Band) :
    ∃ C : ℝ, ∀ B : Box, B.band.ell = I.ell →
      ∃ P : Profile G, (B.profile G).cut (Z.g ⁻¹' F) ≤ P ∧
        P ≤ (B.profile G).cut (Z.g ⁻¹' U) ∧ P.Lsc ∧
        ∀ w, B.m ≤ w →
          ↑(-(x.rho * (C * B.band.lower * B.h^2 + w * M.law.comass P))) ≤
            (x.tape w).deg (M.tapeKer w P)

variable {M : Masks x G}

theorem cut_pos {B : Box} {F : Set G} (hm : MeasurableSet F)
    {z : Z G} (h : 0 < (B.profile G).cut (Z.g ⁻¹' F) z) :
    z.t ∈ B.band.Ioo ∧ z.g ∈ F := by
  rw [Profile.cut_apply _ _ (Z.continuous_g.measurable hm)] at h
  have hF : z ∈ Z.g ⁻¹' F := by
    by_contra hF
    rw [indicator_of_notMem hF] at h
    exact lt_irrefl _ h
  rw [indicator_of_mem hF] at h
  refine ⟨?_, hF⟩
  by_contra hz
  exact h.ne' (B.profile_of_notMem hz)

theorem cut_eq {B : Box} {F : Set G} (hm : MeasurableSet F)
    {z : Z G} (hz : z.t ∈ B.band.Ioo) (hF : z.g ∈ F) :
    (B.profile G).cut (Z.g ⁻¹' F) z = B.h := by
  rw [Profile.cut_apply _ _ (Z.continuous_g.measurable hm),
    indicator_of_mem (show z ∈ Z.g ⁻¹' F from hF)]
  exact B.profile_of_mem hz

theorem tr_cut (B : Box) (t : ℝ) {F : Set G} (hm : MeasurableSet F) :
    ((B.profile G).cut (Z.g ⁻¹' F)).tr (Z.e t) =
      ((B.shift t).profile G).cut (Z.g ⁻¹' F) := by
  have he := B.tr_profile (Z.e t : Z G)
  rw [Z.t_e] at he
  rw [← he]
  ext z
  have h := Z.continuous_g.measurable hm
  rw [Profile.tr_apply, Profile.cut_apply _ _ h, Profile.cut_apply _ _ h]
  by_cases hz : z.g ∈ F <;> simp [Set.indicator, hz]

namespace Budget

variable (h : Budget M)
include h

theorem deg_zero (w : ℝ) : (x.tape w).deg (M.tapeKer w 0) = 0 := by
  rw [h.tape_zero, AC.Bundle.deg_top, (h.neutral w).1, zero_mul, WithBot.coe_zero]

theorem deg_sup (w : ℝ) (P Q : Profile G) :
    (x.tape w).deg (M.tapeKer w P) + (x.tape w).deg (M.tapeKer w Q) ≤
      (x.tape w).deg (M.tapeKer w (P ⊔ Q)) := by
  have h0 := (h.neutral w).2 (M.tapeKer w P ⊔ M.tapeKer w Q)
  rw [zero_mul, WithBot.coe_zero] at h0
  rw [h.tape_sup]
  exact ((x.tape w).deg_super ..).trans (add_le_of_nonpos_left h0)

theorem piece (F U : Set G) (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U)
    (B : Box) {w : ℝ} (hw : B.m ≤ w) :
    ∃ C : ℝ, ∀ t : ℝ, ∃ Q : Profile G,
      (B.profile G).cut (Z.g ⁻¹' F) ≤ Q ∧ Q ≤ (B.profile G).cut (Z.g ⁻¹' U) ∧
      ↑(C * Real.exp t) ≤ (x.tape w).deg (M.tapeKer w (Q.tr (Z.e t))) := by
  obtain ⟨C, hc⟩ := h.sep F U hF hU hFU B.band
  refine ⟨-(x.rho * (C * B.band.lower * B.h^2 + w * B.M)), fun t => ?_⟩
  obtain ⟨Q, hlo, hhi, -, hd⟩ := hc (B.shift t) (by simp)
  refine ⟨Q.tr (Z.e t)⁻¹, ?_, ?_, ?_⟩
  · rwa [← Profile.tr_le_tr (x := Z.e t), tr_cut _ _ hF.measurableSet,
      Profile.tr_tr, inv_mul_cancel, Profile.tr_one]
  · rwa [← Profile.tr_le_tr (x := Z.e t), tr_cut _ _ hU.measurableSet,
      Profile.tr_tr, inv_mul_cancel, Profile.tr_one]
  rw [Profile.tr_tr, inv_mul_cancel, Profile.tr_one]
  have hm := M.law.comass_mono (hhi.trans (Profile.cut_le _ _))
  rw [LayerLaw.comass_box, Box.shift_M] at hm
  refine le_trans ?_ (hd w (by rwa [Box.shift_m]))
  rw [WithBot.coe_le_coe, Box.shift_band, Box.shift_h, Band.shift_lower]
  rw [neg_mul, mul_assoc x.rho, neg_le_neg_iff]
  apply mul_le_mul_of_nonneg_left _ x.rho_nonneg
  rw [add_mul]
  exact add_le_add (by apply le_of_eq; ac_rfl) (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (B.m_pos.trans_le hw).le)

theorem shave {P : Profile G} (hc : Continuous P) {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℝ, ∃ Q : Profile G, Q ≤ P ∧ (∀ z, P z ≤ Q z + ε) ∧
      ↑(C * Real.exp t) ≤ (x.tape w).deg (M.tapeKer w (Q.tr (Z.e t))) := by
  let H (s : Set (Z G)) :=
    ∃ C : ℝ, ∀ t : ℝ, ∃ Q : Profile G, Q ≤ P ∧ (∀ z ∈ s, P z ≤ Q z + ε) ∧
      ↑(C * Real.exp t) ≤ (x.tape w).deg (M.tapeKer w (Q.tr (Z.e t)))
  suffices hH : H {z | ε ≤ P z} by
    obtain ⟨C, hC⟩ := hH
    refine ⟨C, fun t => ?_⟩
    obtain ⟨Q, hQ, hQ', hd⟩ := hC t
    refine ⟨Q, hQ, fun z => ?_, hd⟩
    exact (le_total ε (P z)).elim (hQ' z)
      (fun he => he.trans (le_add_of_nonneg_left (Q.nonneg z)))
  refine patch_induction hc P.compact hε hw H ?_ ?_ ?_ ?_
  · exact ⟨0, fun t => ⟨0, fun z => P.nonneg z, by simp, by
      rw [Profile.tr_zero, h.deg_zero, zero_mul, WithBot.coe_zero]⟩⟩
  · rintro s t hst ⟨C, hC⟩
    refine ⟨C, fun a => ?_⟩
    obtain ⟨Q, hQ, hQ', hd⟩ := hC a
    exact ⟨Q, hQ, fun z hz => hQ' z (hst hz), hd⟩
  · rintro s s' ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun t => ?_⟩
    obtain ⟨Q, hQ, hQ', hd⟩ := hC t
    obtain ⟨R, hR, hR', hd'⟩ := hD t
    refine ⟨Q ⊔ R, sup_le hQ hR, ?_, ?_⟩
    · rintro z (hz | hz)
      · exact (hQ' z hz).trans (add_le_add_left (le_max_left ..) _)
      · exact (hR' z hz).trans (add_le_add_left (le_max_right ..) _)
    · rw [Profile.tr_sup, add_mul, WithBot.coe_add]
      exact (add_le_add hd hd').trans (h.deg_sup ..)
  · intro B F U hF hU hFU hm hb
    obtain ⟨C, hC⟩ := h.piece F U hF hU hFU B hm
    refine ⟨C, fun t => ?_⟩
    obtain ⟨Q, hlo, hhi, hd⟩ := hC t
    refine ⟨Q, hhi.trans ?_, ?_, hd⟩
    · intro z
      by_cases hz : 0 < (B.profile G).cut (Z.g ⁻¹' U) z
      · obtain ⟨hz,hz'⟩ := cut_pos hU.measurableSet hz
        rw [cut_eq hU.measurableSet hz hz']
        exact (hb z hz hz').1
      exact (not_lt.mp hz).trans (P.nonneg z)
    · rintro z ⟨hz, hz'⟩
      apply (hb z hz (hFU hz')).2.trans
      rw [← cut_eq hF.measurableSet hz hz']
      exact add_le_add_left (hlo z) _

/-- Approximation of translates in the cut metric, at controlled cost.
Here we work under a Lipschitz hypothesis as after interpolation. -/
theorem approx (w : ℝ)
    (htop : w ≤ 0 → ∀ P, M.tapeKer w P = ⊤)
    (hlip : ∀ P Q, dist (M.tapeKer w P) (M.tapeKer w Q) ≤ x.rho * dist P Q)
    (P : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℝ, ∃ Y,
      dist (M.tapeKer w (P.tr (Z.e t))) Y < ε ∧
      ↑(C * Real.exp t) ≤ (x.tape w).deg Y := by
  rcases le_or_gt w 0 with hw | hw
  · exact ⟨0, fun t => ⟨M.tapeKer w 0, by rwa [htop hw, h.tape_zero, dist_self], by
      rw [h.deg_zero, zero_mul, WithBot.coe_zero]⟩⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε x.rho
  obtain ⟨P', hc, hP'⟩ := Metric.mem_closure_iff.mp (Profile.dense_continuous P) (δ/2) (half_pos hδ)
  obtain ⟨η, hη, hηδ⟩ := P'.exists_dist_lt (half_pos hδ)
  obtain ⟨C, hC⟩ := h.shave hc hw hη
  refine ⟨C, fun t => ?_⟩
  obtain ⟨Q, hQ, hQ', hd⟩ := hC t
  refine ⟨_, (hlip _ _).trans_lt ?_, hd⟩
  rw [Profile.dist_tr]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ x.rho_nonneg) hδε
  exact (dist_triangle_right P Q P').trans
    ((add_le_add hP'.le (hηδ Q hQ hQ').le).trans_eq (add_halves δ))

theorem cheap (w : ℝ)
    (htop : w ≤ 0 → ∀ P, M.tapeKer w P = ⊤)
    (hlip : ∀ P Q, dist (M.tapeKer w P) (M.tapeKer w Q) ≤ x.rho * dist P Q)
    (P : Profile G) :
    (x.tape w).Visible (M.tapeKer w P) ∧
    (x.tape w).Cheap (fun n => M.tapeKer w (P.tr (Z.e (-n)))) := by
  constructor
  · refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
    obtain ⟨C, hC⟩ := h.approx w htop hlip P hε
    obtain ⟨Y, hy, hd⟩ := hC 0
    rw [Z.e_zero, Profile.tr_one] at hy
    exact ⟨Y, ((x.tape w).coe_le_deg.mp hd).1, hy⟩
  · intro ε hε
    obtain ⟨C, hC⟩ := h.approx w htop hlip P hε
    have ht : Tendsto (fun n => C * Real.exp (-n)) Rot.up (𝓝 0) := by
      simpa only [mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.mono_left Rot.up_le).const_mul C
    filter_upwards [ht.eventually (lt_mem_nhds (neg_lt_zero.mpr hε))] with n hn
    obtain ⟨Y, hy, hd⟩ := hC (-n)
    obtain ⟨hg, hp⟩ := (x.tape w).coe_le_deg.mp hd
    exact ⟨Y, hg, hy, lt_of_lt_of_le hn hp⟩

theorem focus (hlaw : M.law = LayerLaw.haar G) (z : Z G) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Profile G, P.Lsc ∧ P.Thin z ε ∧ 0 < P.mass ∧ P.mass < ε ∧
      ∀ w, ε ≤ w →
        ↑(-(x.rho * (w * P.comass + ε * P.mass))) ≤
          (x.tape w).deg (M.tapeKer w P) := by
  obtain ⟨I, F, U, hF, hU, hFU, hI, hin, hout⟩ :=
    exists_patch_nhds z (Metric.ball_mem_nhds z hε) zero_lt_one
  obtain ⟨C, hC⟩ := h.sep F U hF hU hFU I
  let S := I.zone G ∩ (Z.g ⁻¹' F)
  have hm : MeasurableSet S :=
    (I.measurableSet_zone G).inter (Z.continuous_g.measurable hF.measurableSet)
  have hb : Bornology.IsBounded S := (I.isBounded_zone G).subset inter_subset_left
  have hc : 0 < (κ G).real S := ENNReal.toReal_pos
    ((κ G).measure_pos_of_mem_nhds (show S ∈ 𝓝 z from hin)).ne' hb.measure_lt_top.ne
  -- Cost error quadratic in thickness; core mass linear.
  obtain ⟨r, hr, hre, hrc⟩ :
      ∃ r : ℝ, 0 < r ∧ r < ε ∧ C * I.lower * r < ε * (κ G).real S := by
    have E : ∀ᶠ r : ℝ in 𝓝 0, r < ε ∧ C * I.lower * r < ε * (κ G).real S :=
      (gt_mem_nhds hε : ∀ᶠ r in 𝓝 0, r < ε).and
        ((continuous_const.mul continuous_id').continuousAt
          (gt_mem_nhds (show C * I.lower * 0 < _ by rw [mul_zero]; exact mul_pos hε hc)))
    exact ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      (E.filter_mono nhdsWithin_le_nhds)).exists
  let B : Box := ⟨I, r, hr⟩
  have hmε : B.m < ε := (mul_lt_of_lt_one_right hr hI).trans hre
  obtain ⟨P, hlo, hhi, hlsc, hd⟩ := hC B rfl
  have hP := hhi.trans (Profile.cut_le _ _)
  have hmass : (κ G).real S * r ≤ P.mass := by
    rw [← max_eq_left hr.le, ← Profile.mass_box r hm hb]
    apply Profile.mass_mono
    intro u
    rw [Profile.box_apply _ _ hm hb, max_eq_left hr.le]
    apply indicator_apply_le' _ (fun _ => P.nonneg u)
    intro hu
    exact (cut_eq (B := B) hF.measurableSet hu.1 hu.2).ge.trans (hlo _)
  refine ⟨P, hlsc, ⟨?_, ?_⟩, (mul_pos hc hr).trans_le hmass, ?_, ?_⟩
  · exact (P.height_le).mpr fun u => ((hP u).trans (B.profile_apply_le u)).trans hre.le
  · intro u hu
    exact (Metric.mem_ball.mp (hout (cut_pos hU.measurableSet (hu.trans_le (hhi u))))).le
  · exact (Profile.mass_mono hP).trans_lt ((B.mass_profile G).trans_lt hmε)
  · intro w hw
    apply le_trans _ (hd w (hmε.le.trans hw))
    rw [hlaw, LayerLaw.comass_haar, WithBot.coe_le_coe, neg_le_neg_iff]
    apply mul_le_mul_of_nonneg_left _ x.rho_nonneg
    rw [add_comm, add_le_add_iff_left]
    apply le_trans _ (mul_le_mul_of_nonneg_left hmass hε.le)
    rw [sq, ← mul_assoc, ← mul_assoc ε]
    exact mul_le_mul_of_nonneg_right hrc.le hr.le

end Budget

/-! ## Instantiation for masks -/

open Masks

variable [GenericAPI] [StableAPI]

section
variable [A.Tensor] [A.Ambient] {V : PlaceEnv A pr} {R : Rot V G}

theorem budget (h : M.Candidate R) : Budget M where
  neutral := h.pre.tape_neutral
  tape_zero := h.tape.tapeKer_zero
  tape_sup := h.tape.tapeKer_sup
  sep F U hF hU hFU I := by
    obtain ⟨C, hC⟩ := h.sep F U hF hU hFU I
    refine ⟨C, fun B hB => ?_⟩
    obtain ⟨P, hlo, hhi, hlsc, hg, hb⟩ := hC B hB
    refine ⟨P, hlo, hhi, hlsc, ?_⟩
    intro w hw
    have hP := hhi.trans (Profile.cut_le _ _)
    rw [(x.tape w).coe_le_deg, neg_le]
    refine ⟨h.cost.good_tapeKer w hP hg, ?_⟩
    refine (h.cost.neg_price_le_slotCost hw hP hg).trans ?_
    rw [mul_add, mul_left_comm x.rho w, sub_eq_iff_eq_add'.mp (h.slotCost_sub w B.m hP hg)]
    exact add_le_add hb (mul_le_mul_of_nonneg_right
      (sub_le_self _ B.m_pos.le) (mul_nonneg x.rho_nonneg (M.law.comass_nonneg _)))

variable [InterpolationAPI]

public theorem base_cheap (h : M.Good R) (hr : 0 < x.rho) :
    M.kernel.Base ∧ ∀ w (P : Profile G), (x.tape w).Cheap (fun n => M.tapeKer w (P.tr (Rot.τ n))) := by
  have hb := budget h.toCandidate
  have htop (w : ℝ) (hw : w ≤ 0) (P : Profile G) : M.tapeKer w P = ⊤ := by
    apply eq_of_len_eq le_top
    rw [← hb.tape_zero, h.len_tapeKer, h.len_tapeKer, Profile.mass_zero, sub_zero,
      max_eq_right (sub_nonpos.mpr (hw.trans P.mass_nonneg)), max_eq_right hw]
  have both (w : ℝ) := hb.cheap w (htop w) (h.dist_tapeKer_le w)
  refine ⟨⟨hr, hb.neutral, h.pre.tape_rank, h.len_tapeKer, hb.tape_sup,
    fun w P => (both w P).1, ?_⟩, fun w P => (both w P).2⟩
  intro z ε hε
  obtain ⟨P, hl, ht, hp, hs, hc⟩ := hb.focus (h.haar hr) z ε hε
  exact ⟨P, hl, ht, hp, hs, hc _⟩

end

public theorem rawApprox : RawApprox where
  cheap_shave h _ hc _ _ hw hε := by
    obtain ⟨C, hC⟩ := (budget h).shave hc hw hε
    obtain ⟨Q, hlo, hhi, hd⟩ := hC 0
    rw [Z.e_zero, Profile.tr_one, AC.Bundle.coe_le_deg] at hd
    exact ⟨Q, hlo, hhi, hd.1⟩

end OAI.NumberTheory.BSD.Cross
