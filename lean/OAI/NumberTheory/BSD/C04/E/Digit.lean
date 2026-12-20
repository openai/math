module
public import OAI.NumberTheory.BSD.C04.E.Through
import OAI.NumberTheory.BSD.C02.Tape.HubRad
import OAI.NumberTheory.BSD.C04.Slot.Parts
import OAI.NumberTheory.BSD.C04.Down.Flag
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.HeckeWeil.AR.Generation
import OAI.NumberTheory.BSD.C04.Indep
import OAI.NumberTheory.BSD.C02.Entropy.PageOps

noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter Topology

namespace OAI.NumberTheory.BSD.C02.Hub
open C04

structure Ramp {L : Type*} [RankLat L] (f : ℝ → L) : Prop where
  anti : Antitone f
  one : total L = 1
  law (t) : len (f t) = min 1 (max 0 (1-t))

namespace Ramp
variable {L : Type*} [RankLat L] {f : ℝ → L} (hf : Ramp f)
include hf

private lemma cont : Continuous f := by
  have hd s t : dist (f s) (f t) = |len (f s) - len (f t)| := by
    wlog h : t ≤ s generalizing s t
    · rw [dist_comm, this _ _ (le_of_not_ge h), abs_sub_comm]
    rw [dist_eq_d1, d1_of_le (hf.anti h), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (len_mono (hf.anti h)))]
  have hc : Continuous (fun s ↦ len (f s)) := by simp_rw [hf.law]; fun_prop
  refine continuous_iff_continuousAt.mpr fun s ↦ tendsto_iff_dist_tendsto_zero.mpr ?_
  simp_rw [hd]
  simpa using ((hc.tendsto s).sub_const (len (f s))).abs

private lemma top (s) (hs : s ≤ 0) : f s = ⊤ :=
  eq_of_len_eq le_top (by rw [hf.law,len_top,hf.one]; cash)

private lemma bot (s) (hs : 1 < s) : f s = ⊥ :=
  (eq_of_len_eq bot_le (by rw [len_bot,hf.law]; cash)).symm

private lemma cut_asm : cut (assemble (F L) f) = f :=
  cut_assemble (isFil_bounded (X := F L) _ hf.anti (fun _ ↦ hf.cont.continuousWithinAt) 0 1 hf.top hf.bot)

private lemma cap : InCap 0 1 (assemble (F L) f) := by
  constructor
  · rw [anchor_le_iff,hf.cut_asm,hf.top 0 le_rfl]
  · rw [le_anchor_iff,hf.cut_asm]
    exact hf.bot

private lemma scut_asm (t) : scut (assemble (F L) f) t = f t := by
  rw [scut,hf.cut_asm]
  refine le_antisymm (iSup₂_le fun s h ↦ hf.anti h.le)
    (le_of_tendsto (hf.cont.continuousWithinAt (s := Set.Ioi t)) ?_)
  exact (eventually_mem_nhdsWithin).mono fun _ h ↦ le_iSup₂_of_le _ h le_rfl

end Ramp

variable {C : ℝ} {b : GRW} {K : NF} (H : Hub C (b.scale K) K) (E : Geo)
  (p : Nat.Primes)

private def dig (t : ℝ) : H.firstTape.L :=
  H.prim (b.coord K) b.W p (b.W * (1-t))

private lemma width (b : GRW) : 0 < (b.W : ℝ) := by exact_mod_cast b.W_pos

private lemma dig_ramp : Ramp (H.dig p) where
  anti := fun s t h ↦ H.prim_mono _ _ _ (mul_le_mul_of_nonneg_left
    (sub_le_sub_left h 1) (width b).le)
  one := H.total_first
  law t := by
    rw [dig,H.len_prim,b.vol_coord]
    have := width b
    cash

private lemma short_band (I : Band) : I.ell ≤ logp p := by
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  exact I.ell_le.trans (le_trans (by norm_num) (Real.log_two_gt_d9.le.trans
    (Real.log_le_log (by norm_num) hp)))

private lemma fits (B : Box) (ha : B.h * logp p ≤ b.W) : B.m ≤ b.W :=
  (mul_le_mul_of_nonneg_left (short_band p B.band) B.pos.le).trans ha

variable (b) {s t : ℝ}

private def part (hs : s < 1) (I : Band) : Box :=
  ⟨I,b.W * min 1 (1-s) / logp p,
    div_pos (mul_pos (width b) (lt_min zero_lt_one (sub_pos.mpr hs))) (logp_pos _)⟩

private lemma part_h (hs : s < 1) (I : Band) :
    (part b p hs I).h * logp p = b.W * min 1 (1-s) :=
  div_mul_cancel₀ _ (logp_pos p).ne'

private lemma part_active (hs : s < 1) (I : Band) :
    (part b p hs I).h * logp p ≤ b.W := by
  rw [part_h]
  exact mul_le_of_le_one_right (width b).le (min_le_left ..)

variable {b}

private def period (S : Finset Band) (s : ℝ) : H.firstTape.L :=
  if hs : s < 1 then ⨆ I : S, H.box (b.coord K) b.W (part b p hs I)
  else ⊥

variable [CellAPI] {p : Nat.Primes} {S : Finset Band} {x : ℝ}

private lemma period_ramp (hS : Band.Parts S x (x + logp p)) :
    Ramp (H.period p S) where
  anti s t h := by
    unfold period
    split
    · rw [dite_eq_left (h.trans_lt ‹_›)]
      exact iSup_mono fun I ↦ H.box_mono _ _ ⟨le_rfl, div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_min_left 1 (sub_le_sub_left h 1)) (width b).le)
        (logp_pos p).le⟩
    · exact bot_le
  one := H.total_first
  law s := by
    unfold period
    split
    case isFalse => rw [len_bot]; cash
    rename_i hs
    have ht : ∑ I : S, (part b p hs I).m = b.W * min 1 (1-s) := by
      rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach S (fun I ↦ (part b p hs I).m)]
      unfold part
      rw [hS.sum_m, add_sub_cancel_left, div_mul_cancel₀ _ (logp_pos p).ne']
    have hi := H.box_indep (b.coord K) (fun I : S ↦ part b p hs I)
      (fun I J h ↦ hS.apart I.property J.property (Subtype.coe_injective.ne h))
      (ht.trans_le (mul_le_of_le_one_right (width b).le (min_le_left ..)))
    rw [hi.len_iSup]
    rw [Finset.sum_congr rfl (fun (I : S) _ ↦ H.len_box (b.coord K)
      (fits p _ (part_active b p hs I)))]
    rw [← Finset.mul_sum,ht,b.vol_coord,inv_mul_cancel_left₀ (width b).ne',
      max_eq_right (sub_nonneg.mpr hs.le)]

private lemma shape_le [VDownAPI] [RepAPI] (hS : Band.Parts S x (x + logp p))
    {B : Box} (hb : B.band ∈ S) (ha : B.h * logp p ≤ b.W) :
    (H.probes E).shape B .all 0 0 ≤ assemble (F _) (H.period p S) := by
  have hp := H.period_ramp hS
  let D := H.hdown E b.W B .all 0
  have hz : ∀ i, 0 ≤ (0 : Fin b.g → ℝ) i := fun _ ↦ le_rfl
  rw [le_iff_cut,hp.cut_asm]
  change ∀ t, cut (D.flag (shapeScore B.h 0)) t ≤ _
  intro t
  rcases le_or_gt t 0 with ht|ht
  · rw [hp.top t ht]; exact le_top
  rcases lt_or_ge 1 t with ht'|ht'
  · rw [(D.shape_cap B.pos hz).cut_bot ht']; exact bot_le
  refine ge_of_tendsto (hp.cont.continuousWithinAt (s := Set.Iio t)) ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s ⟨hs,hst⟩
  refine (antitone_cut _ hst.le).trans ?_
  have hs' := hst.trans_le ht'
  rw [D.cut_shape B.pos hz hs, period,dite_eq_left hs']
  let A : Box := ⟨B.band,(1-s)*B.h, mul_pos (sub_pos.mpr hs') B.pos⟩
  have haB : A ≤ B := ⟨le_rfl,mul_le_of_le_one_left B.pos.le (sub_le_self _ hs.le)⟩
  have haA : A ≤ part b p hs' B.band := by
    refine ⟨le_rfl,(mul_le_mul_iff_left₀ (logp_pos p)).mp ?_⟩
    change (1-s)*B.h*logp p ≤ _
    rw [part_h,mul_assoc,mul_comm (b.W : ℝ),min_eq_right (sub_le_self _ hs.le)]
    exact mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs'.le)
  refine le_iSup_of_le (⟨B.band,hb⟩ : S) (le_trans ?_ (H.box_mono _ _ haA))
  have hP : ∀ i, (0 : Fin b.g → Pt) i ∈ Defined E K.field := fun _ ↦ zero_mem _
  have hw := fits p B ha
  rw [← H.hdown_top_all ((Box.m_mono haB).trans hw) hP,
    H.hdown_extend (c := .all) (A := A) hw trivial hP rfl haB.2, top_inf_eq]
  refine D.cut_mono fun x hx ↦ ?_
  change x ∈ profileSupport _ _ at hx
  rw [mem_profileSupport] at hx
  change x.1 < (1-s)*B.h
  simpa [sub_mul] using hx

section Compare
variable {v : K.Pl} (hS : Band.Parts S x (x + logp v.1)) {U : NF} (hU : U ≤ K)
  (hu : Unram U v.1)
include hS hU hu

private lemma period_spec (d : ℝ) (hs : s < 1) :
    H.spec v d (H.period v.1 S s) =
      ⨆ I : S, H.spec v d (H.box (b.coord K) b.W (part b v.1 hs I)) := by
  rw [period,dite_eq_left hs]
  refine iSupIndep.image_iSup ?_ (H.spec_mono v d) (le_max_right ..) (H.len_spec v d)
  have hh := div_pos (width b) (logp_pos v.1)
  refine (H.spec_period _ hU hu d hS hh (div_mul_cancel₀ _ (logp_pos _).ne')).2.mono
    fun I ↦ H.spec_mono v d (H.box_mono _ _ ⟨le_rfl, ?_⟩)
  exact (le_div_iff₀ (logp_pos _)).mpr (part_active b v.1 hs I)

private lemma through_digit (hs : 0 < s) (ht : t < s)
    {d : ℝ} (hd : d ≤ (s - t) * (b.W * Real.exp x)) :
    H.spec v d (H.period v.1 S s) ≤ H.spec v d (H.dig v.1 t) := by
  by_cases hs' : s < 1
  swap
  · rw [period,dite_eq_right hs',H.spec_bot]
    exact bot_le
  rw [H.period_spec hS hU hu d hs']
  refine iSup_le fun I ↦ ?_
  obtain ⟨k,hk⟩ := (eventually_enough v.1 (part b v.1 hs' I) d).exists
  rw [← H.send_box_eq _ hU hu hk (part_active b v.1 hs' I)]
  refine ge_of_tendsto
    (((H.continuous_spec v d _).comp (H.dig_ramp v.1).cont).continuousWithinAt
      (s := Set.Iio t)) ?_
  filter_upwards [eventually_mem_nhdsWithin] with r (hr : r < t)
  refine H.send_slot_le_spec_prim _ _ _ hk ?_
  rw [part_h,min_eq_right (sub_le_self _ hs.le), ← mul_sub, sub_sub_sub_cancel_left,
    mul_comm (b.W : ℝ), mul_assoc]
  exact hd.trans_lt (mul_lt_mul (sub_lt_sub_left hr s) (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (hS.bounds I.property).1) (width b).le)
    (mul_pos (width b) (Real.exp_pos _)) (sub_nonneg.mpr (hr.trans ht).le))

private lemma period_compare :
    H.R v (dil (b.W * Real.exp x) (assemble (F _) (H.period v.1 S))) =
      H.R v (dil (b.W * Real.exp x) (assemble (F _) (H.dig v.1))) := by
  have hp := H.period_ramp hS
  have hg := H.dig_ramp v.1
  have hd := mul_pos (width b) (Real.exp_pos x)
  refine H.image_eq_through v hd.le
    (by simpa using hp.cap.dil hd.le) (by simpa using hg.cap.dil hd.le) ?_ ?_
  · rw [len_dil hd.le,len_dil hd.le,len_capped zero_le_one hp.cap,
      len_capped zero_le_one hg.cap,hp.cut_asm,hg.cut_asm]
    simp_rw [hp.law,hg.law]
  · intro s t ht hts _
    rw [cut_dil hd,cut_dil hd,hp.cut_asm,hg.cut_asm]
    refine H.through_digit hS hU hu (div_pos (ht.trans hts) hd)
      ((div_lt_div_iff_of_pos_right hd).mpr hts) ?_
    rw [← sub_div,div_mul_cancel₀ _ hd.ne']

end Compare

private lemma law_proof [RepAPI] [VDownAPI] (hC : 0 ≤ C) :
    ProbeLaw E (jetBound C E) b H.firstTape (H.probes E) where
  rank := H.total_first
  rep_len hw hc hP := H.len_hdown hw hc hP
  rep_mono hl hw hc hc' h hP := H.hdown_mono hw hc' hP hc hl h
  rep_congr hw hc hP hQ := H.hdown_congr hw hc hP hQ
  rep_indep B c P := H.hdown_indep B c P
  prefix_indep := fun hw hc ↦ fun P ↦ H.hdown_prefix_indep hw hc P
  shape_height hw hc hP hs := H.probe_shape_height hC hw hc hP hs
  cross hw hc hP hs := H.probe_cross hc hP hs hw
  change_pt hw hc hP hs := H.probe_change_pt hc hP hs hw
  digit_cap p := (H.dig_ramp p).cap
  digit_len p s := (congrArg len (congrFun (H.dig_ramp p).cut_asm s)).trans
    ((H.dig_ramp p).law s)
  digit_compl p s := by
    change ∃ U, IsCompl (cut (assemble (F _) (H.dig p)) s) U
    rw [(H.dig_ramp p).cut_asm,dig]
    exact (H.prim_exists_compl ..).imp fun _ h ↦ h.1
  digit_height p := by
    refine le_antisymm ((H.firstTape.height_le_levels zero_le_one
      (H.dig_ramp p).cap 0 ?_).trans ?_) (H.firstTape.arith.nonneg _)
    · intro t _
      rw [(H.dig_ramp p).scut_asm,H.ht_ca,dig,H.cost_prim,mul_zero,WithTop.coe_zero]
    · rw [mul_zero,WithTop.coe_zero]
  digit_compare p hu B ha := by
    obtain ⟨S,hS,hb⟩ := Band.exists_parts_mem le_rfl
      (sub_le_iff_le_add'.mp (short_band p B.band))
    refine ⟨_, (H.period_ramp hS).cap, H.shape_le E hS hb ha, ?_⟩
    rintro v rfl
    obtain ⟨U,hU,un⟩ := hu
    exact (H.period_compare hS hU un).symm

end OAI.NumberTheory.BSD.C02.Hub

namespace OAI.NumberTheory.BSD.C02.Hub

public theorem proofProbe [CellAPI] [RepAPI] [VDownAPI] : ProbeAPI where
  probes_law H E := law_proof H E
  scut_digit H _ p := (H.dig_ramp p).scut_asm
  probes_tint := fun H ↦ fun hw hc hP ↦ H.hdown_tint hw hc hP

end OAI.NumberTheory.BSD.C02.Hub
