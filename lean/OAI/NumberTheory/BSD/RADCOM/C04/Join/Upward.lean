module

public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Basic
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
import OAI.NumberTheory.ShaFiniteness.Flags.CutAdd

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Join

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

section OrderBound

variable {X Y : Type*} [Flags X]
variable {x y : X} {a b : ℝ}

/-- The intermediate flag with low scores already updated. -/
private def stage (x y : X) (a : ℝ) := x ⊔ (y ⊓ anchor a)

variable [CutTheory X]

private lemma stage_lo (h : x ≤ y) (ha : a ≤ b) :
    cut (stage x y b) a = cut y a := by
  rw [stage, cut_sup, cut_inf, cut_anchor, ite_eq_left ha, inf_top_eq,
    sup_of_le_right (cut_mono h _)]

private lemma stage_hi (x y : X) (ha : b < a) :
    cut (stage x y b) a = cut x a := by
  rw [stage, cut_sup, cut_inf, cut_anchor, ite_eq_right ha.not_ge, inf_bot_eq, sup_bot_eq]

variable [ScoreTheory X]

private lemma stage_update {C : Obj X} (h : x ≤ y) (hab : a < b)
    (hx : ∀ s, a < s → s ≤ b → cut x s = cut x b)
    (hy : ∀ s, a < s → s ≤ b → cut y s = cut y b)
    (hc : IsCompl (cut x b) C) :
    stage x y b = cadd (stage x y a) (dil (b-a) (ind (C ⊓ cut y b))) := by
  let U := C ⊓ cut y b
  let z := dil (b-a) (ind U)
  have hd := sub_pos.mpr hab
  have hz (t : ℝ) (ht : 0 < t) : cut z t = if t ≤ b-a then U else ⊥ := by
    simp only [z, cut_dil hd, cut_ind, ite_eq_right (div_pos ht hd).not_ge, div_le_one hd]
  have hp : 0 ≤ z := (dil_zero _).ge.trans (dil_mono _ (ind_nonneg _))
  change _ = cadd _ z
  apply le_antisymm
  · rw [le_iff_cut]
    have hle (t : ℝ) : cut (stage x y a) t ≤ cut (cadd (stage x y a) z) t :=
      cut_mono ((cadd_zero _).ge.trans (cadd_mono le_rfl hp)) _
    intro t
    rcases le_or_gt t a with ha|ha
    · rw [stage_lo h (ha.trans hab.le), ← stage_lo h ha]
      exact hle t
    rcases le_or_gt t b with hb|hb
    · have hu : cut x b ⊔ U = cut y b := by
        rw [show U = _ from rfl, ← sup_inf_assoc_of_le _ (cut_mono h _), hc.sup_eq_top, top_inf_eq]
      rw [stage_lo h hb, hy _ ha hb, ← hu]
      apply sup_le
      · rw [← hx _ ha hb, ← stage_hi x y ha]
        exact hle t
      · have hh := inf_le_cut_cadd (stage x y a) z a (b-a)
        rw [stage_lo h le_rfl, hz _ hd, ite_eq_left le_rfl, add_sub_cancel] at hh
        exact le_trans (le_inf (inf_le_right.trans (antitone_cut _ hab.le)) le_rfl)
          (hh.trans (antitone_cut _ hb))
    · rw [stage_hi x y hb, ← stage_hi x y ha]
      exact hle t
  · rw [le_iff_cut]
    intro t
    refine le_cut_of_forall_lt fun s hs =>
      (cut_cadd_le _ z hs).trans (iSup_le fun r => ?_)
    rcases le_or_gt s r with hsr|hsr
    · refine inf_le_left.trans ((antitone_cut _ hsr).trans (cut_mono ?_ _))
      exact sup_le_sup le_rfl (inf_le_inf le_rfl (anchor_mono hab.le))
    rw [hz _ (sub_pos.mpr hsr)]
    split
    case isFalse => exact inf_le_right.trans bot_le
    rename_i hd'
    rcases le_or_gt s b with hb|hb
    · rw [stage_lo h hb]
      exact inf_le_right.trans (inf_le_right.trans (antitone_cut _ hb))
    · have ha : a < r := by linarith
      rw [stage_hi x y ha]
      refine le_trans (inf_le_inf (show cut x r ≤ cut x b from ?_) (show U ≤ C from inf_le_left))
        (hc.inf_eq_bot.le.trans bot_le)
      rcases le_total r b with hr|hr
      · exact (hx _ ha hr).le
      exact antitone_cut _ hr

variable [Flags Y]
variable (J : X → Y)
variable (hd : ∀ t, 0 ≤ t → ∀ x, J (dil t x) = dil t (J x))
variable (hs : ∀ x y, cadd (J x) (J y) ≤ J (cadd x y))
variable (η : ℝ) (hη : ∀ U, gap 0 (J (ind U)) ≤ η)
include hd hs hη

omit [CutTheory X] [ScoreTheory X] in
private lemma gap_from_indicator (x : X) {t : ℝ} (ht : 0 ≤ t) (U : Obj X) :
    gap (J x) (J (cadd x (dil t (ind U)))) ≤ t * η := by
  refine (gap_anti_right _ (hs _ _)).trans ?_
  rw [hd _ ht]
  have h := cadd_gap_le (J x) (dil t 0) (J x) (dil t (J (ind U)))
  rw [gap_self, zero_add, gap_dil ht, dil_zero, cadd_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hη U) ht)

private lemma upward_steps (g : Levels)
    (hx : g.Supports x) (hy : g.Supports y) (h : x ≤ y)
    (hc : ∀ i : Fin g.n, IsComplemented (cut x (g i.succ))) :
    gap (J x) (J y) ≤ (g.hi - g.lo) * η := by
  suffices hh : ∀ i, gap (J x) (J (stage x y (g i))) ≤ (g i - g.lo) * η by
    have hy' : stage x y g.hi = y := by
      rw [stage, inf_of_le_left hy.cap.2, sup_of_le_right h]
    simpa [hy'] using hh (Fin.last _)
  intro i
  induction i using Fin.induction with
  | zero =>
    have hx' : stage x y g.lo = x := sup_of_le_left (inf_le_right.trans hx.cap.1)
    simp [hx', gap_self]
  | succ i ih =>
    obtain ⟨C,hC⟩ := hc i
    refine (gap_triangle _ (J (stage x y (g i.castSucc))) _).trans ?_
    rw [stage_update h (g.lt_succ i) (fun _ => hx.gap i) (fun _ => hy.gap i) hC]
    refine le_trans (add_le_add ih (gap_from_indicator J hd hs η hη _
      (sub_nonneg.mpr (g.lt_succ i).le) _)) ?_
    exact le_of_eq (by ring)

public lemma upward (hj : Continuous J)
    (hab : a ≤ b) (hx : InCap a b x) (hy : InCap a b y) (h : x ≤ y)
    (hc : ∀ t, IsComplemented (cut x t)) :
    gap (J x) (J y) ≤ (b-a) * η := by
  choose g glo ghi mesh _ using fun n : ℕ =>
    Levels.exists_uniform hab (show (0 : ℝ) < 1 / (n + 1 : ℝ) from by positivity)
  have hm : Tendsto (fun n => (g n).mesh) atTop (𝓝 0) :=
    squeeze_zero (fun n => (g n).mesh_nonneg) mesh tendsto_one_div_add_atTop_nhds_zero_nat
  have hh {z : X} (hz : InCap a b z) :
      Tendsto (fun n => J ((g n).round z)) atTop (𝓝 (J z)) := by
    refine (hj.tendsto _).comp (Levels.tendsto_round_of_clip hm ?_)
    simp only [glo, ghi, hz.clip_eq]
    exact tendsto_const_nhds
  refine le_of_tendsto' ((hh hx).gap (hh hy)) fun n => ?_
  rw [← glo n, ← ghi n]
  apply upward_steps J hd hs η hη _ ((g n).supports_round _) ((g n).supports_round _)
  · refine ((g n).supports_round _).le ((g n).supports_round _) fun i => ?_
    rw [Levels.cut_round, Levels.cut_round]
    exact cut_mono h _
  · intro i
    rw [Levels.cut_round]
    exact hc _

end OrderBound

section
universe u
variable {L R : Type u} [RankLat L] [RankLat R] [FlagTheory.{u}]

/-- Upward bound for an isometric lift restricted and rescaled. -/
public lemma gap_upward {G : F L → F R} (hg : Isometry G) (hz : G 0 = 0)
    {C : R} {s η : ℝ}
    (hη : ∀ U, gap 0 (restr C (dil s (G (ind U)))) ≤ η)
    {a b : ℝ} {x y : F L}
    (hab : a ≤ b) (hx : InCap a b x) (hy : InCap a b y) (h : x ≤ y)
    (hc : ∀ t, IsComplemented (cut x t)) :
    gap (restr C (dil s (G x))) (restr C (dil s (G y))) ≤ (b-a) * η := by
  have hd (x y) : dist (G x) (G y) = 1 * dist x y := by rw [one_mul, hg.dist_eq]
  refine upward (fun z => restr C (dil s (G z))) ?_ ?_ _ hη ?_ hab hx hy h hc
  · intro t _ z
    rw [similarity_dil hz hd, dil_comm, restr_dil]
  · intro x y
    rw [similarity_cadd hz hd, dil_cadd]
    exact cadd_restr_le _ _ _
  · exact (lipschitz_restr C).continuous.comp
      (continuous_dil.comp (continuous_const.prodMk hg.continuous))

end

namespace Trial.Sound

public lemma good_of_call {ι κ : Type} [FlagTheory.{1}] {l : Filter ι} [l.NeBot]
    {k : ι → κ} {T : Trial l k} (S : T.Sound)
    {η : ι → ℝ}
    (hη : (fun i => η i / len (T.C i)) ≤ᵃ[l] (fun _ => 0))
    (hi : ∀ᶠ i in l, ∀ U,
      gap 0 (restr (T.C i) (dil (T.scale i)⁻¹ (T.G (k i) (ind U)))) ≤ η i)
    {f : T.Test} {a b : ℝ} (hf : T.bounds f a b)
    (hc : ∀ᶠ i in l, ∀ t, IsComplemented (cut (f (k i)) t))
    (calls : ∀ t, a ≤ t → t ≤ b →
      (fun i => gap (f (k i)) (anchor t)) ≤ᵃ[l]
        (fun i => gap (T.roll f a b i) (anchor t) / len (T.C i))) :
    T.Good f := by
  refine S.good_of_call_and_order hf calls ?_
  intro g c d hfb hgb h
  have hb := S.le hfb
  apply (hη.const_mul (sub_nonneg.mpr hb)).mono_sub
  filter_upwards [S.rank, S.lift, hi, hfb, hgb, h, hc] with i hr hl hi hfi hgi h hc
  rw [mul_zero, ← mul_div_assoc]
  exact sub_le_sub (div_le_div_of_nonneg_right ((gap_clip_le _ _ _ _).trans
    (gap_upward hl.1 hl.2 hi hb hfi hgi h hc)) hr.le) le_rfl

end Trial.Sound
end OAI.NumberTheory.BSD.RADCOM.C04.Join
