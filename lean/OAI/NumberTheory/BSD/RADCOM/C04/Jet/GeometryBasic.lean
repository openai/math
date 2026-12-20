module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Geometry
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic
import OAI.NumberTheory.HeckeWeil.AR.Cut

/-!
# Consequences of page geometry
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set Tape First OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter Topology

variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : Page T E ι} {w : ℝ} {A B : Box} {C D : Set T.Color} {P Q : Labels T E ι}
    {U V : Event ι} {b : ι → ℝ}

namespace Page.Geometry

variable (h : p.Geometry)
include h

lemma event_le (hw : B.mass ≤ w) (C) (hP : Named T P)
    (hU : IsLowerSet U) (hV : IsLowerSet V) (hs : U ⊆ V) :
    p.event w B C P U ≤ p.event w B C P V :=
  inf_eq_left.mp (by rw [← h.event_inter hw C hP hU hV, inter_eq_self_of_subset_left hs])

lemma event_le_ae (hw : B.mass ≤ w) (C) (hP : Named T P)
    (hU : IsLowerSet U) (hV : IsLowerSet V)
    (hs : ∀ᵐ z ∂fiber B.h p.span, z ∈ U → z ∈ V) :
    p.event w B C P U ≤ p.event w B C P V := by
  apply inf_eq_left.mp
  apply eq_of_len inf_le_left
  rw [← h.event_inter hw C hP hU hV, h.len_event hw C hP (hU.inter hV),
    h.len_event hw C hP hU, measureReal_congr (show (U ∩ V : Event ι) =ᵐ[fiber B.h p.span] U from
      hs.mono fun _ hz => propext ⟨And.left, fun m => ⟨m, hz m⟩⟩)]

lemma event_eq_ae (hw : B.mass ≤ w) (C) (hP : Named T P)
    (hU : IsLowerSet U) (hV : IsLowerSet V)
    (hs : ∀ᵐ z ∂fiber B.h p.span, z ∈ U ↔ z ∈ V) :
    p.event w B C P U = p.event w B C P V :=
  le_antisymm (h.event_le_ae hw C hP hU hV (hs.mono fun _ => Iff.mp))
    (h.event_le_ae hw C hP hV hU (hs.mono fun _ => Iff.mpr))

lemma event_le_packet (hw : B.mass ≤ w) (C) (hP : Named T P)
    (hU : IsLowerSet U) :
    p.event w B C P U ≤ p.packet w B C :=
  inf_eq_left.mp (h.event_restrict hw le_rfl Subset.rfl hP hU)

lemma event_mono_box (hw : B.mass ≤ w) (hA : A ≤ B)
    (hC : C ⊆ D) (hP : Named T P) (hU : IsLowerSet U) :
    p.event w A C P U ≤ p.event w B D P U :=
  (h.event_restrict hw hA hC hP hU).ge.trans inf_le_left

lemma level_mono (hw : B.mass ≤ w) (hA : A ≤ B) (hC : C ⊆ D)
    (hP : Named T P) (hb : 0 ≤ b) {s t : ℝ} (hst : s ≤ t) :
    p.level w A C P b s ≤ p.level w B D P b t :=
  (h.event_mono_box hw hA hC hP (lower_levelTest hb s)).trans
    (h.event_le hw D hP (lower_levelTest hb s) (lower_levelTest hb t)
      (monotone_levelTest _ hst))

lemma packet_mono (hw : B.mass ≤ w) (hA : A ≤ B) (hC : C ⊆ D) :
    p.packet w A C ≤ p.packet w B D := by
  rw [← h.event_univ hw D 0, ← h.event_univ ((Box.mass_le_mass hA).trans hw) C 0]
  exact h.event_mono_box hw hA hC named_zero isLowerSet_univ

lemma level_le_packet (hw : B.mass ≤ w) (C) (hP : Named T P) (hb : 0 ≤ b) (t) :
    p.level w B C P b t ≤ p.packet w B C :=
  h.event_le_packet hw C hP (lower_levelTest hb t)

lemma simplex_mono (hw : B.mass ≤ w) (hA : A ≤ B) (hC : C ⊆ D)
    (hP : Named T P) (hb : 0 ≤ b) :
    p.simplex w A C P b ≤ p.simplex w B D P b := by
  rw [le_iff_cut]
  intro t
  rcases lt_or_ge 0 t with ht|ht
  · rw [h.cut_simplex hw D hP hb ht,
      h.cut_simplex ((Box.mass_le_mass hA).trans hw) C hP hb ht]
    exact h.level_mono hw hA hC hP hb (sub_le_sub_right hA.2 t)
  · rw [(p.simplex_cap w B D P b).cut_top ht]; exact le_top

lemma level_congr (w : ℝ) (B : Box) (b : ι → ℝ)
    (he : ∀ g ∈ C, ∀ i, b i ≠ 0 → P g i = Q g i) (t : ℝ) :
    p.level w B C P b t = p.level w B C Q b t :=
  h.event_congr w B
    (readsOnly_levelTest (I := {i | b i ≠ 0}) (fun _ => id) t)
    (fun g hg i => he g hg i)

lemma simplex_congr (w : ℝ) (B : Box) (b : ι → ℝ)
    (he : ∀ g ∈ C, ∀ i, b i ≠ 0 → P g i = Q g i) :
    p.simplex w B C P b = p.simplex w B C Q b := by
  simp only [simplex, h.level_congr w B b he]

lemma len_level (hw : B.mass ≤ w) (C) (hP : Named T P) (hb : 0 ≤ b) (t) :
    len (p.level w B C P b t) =
      p.scale C * (Age.law B p.span).real (Age.simplex t b) := by
  rw [law_simplex, level, h.len_event hw C hP (lower_levelTest hb t), mul_assoc]

lemma dist_level (hw : B.mass ≤ w) (C) (hP : Named T P) (hb : 0 ≤ b) (s t : ℝ) :
    dist (p.level w B C P b s) (p.level w B C P b t) ≤
      p.scale C * B.ell * dist s t := by
  wlog hs : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s]; exact this t s (le_of_not_ge hs)
  rw [dist_eq_d1, d1_of_le (h.level_mono hw le_rfl Subset.rfl hP hb hs),
    h.len_level hw C hP hb t, h.len_level hw C hP hb s,
    ← mul_sub, mul_assoc, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs)]
  exact mul_le_mul_of_nonneg_left (law_simplex_sub_le B h.valid.pos b hs) (p.scale_nonneg C)

lemma continuous_level (hw : B.mass ≤ w) (C) (hP : Named T P) (hb : 0 ≤ b) :
    Continuous (p.level w B C P b) :=
  (LipschitzWith.of_dist_le_mul
    (K := ⟨_, mul_nonneg (p.scale_nonneg C) B.ell_pos.le⟩)
    (h.dist_level hw C hP hb)).continuous

lemma pureCut_bot (hw : B.mass ≤ w) (C) (hP : Named T P) (hb : 0 ≤ b)
    {t : ℝ} (ht : t ≤ 0) :
    p.pureCut w B C P b t = ⊥ := by
  rw [pureCut, ← h.event_empty hw C P]
  apply h.event_eq_ae hw C hP (lower_pureTest hb _) isLowerSet_empty
  filter_upwards [ae_fiber B.h p.span] with z hz
  exact iff_of_false ((bill_nonneg hb (fun i => (hz.2 i).1.le)).trans' ht).not_gt (fun e => e)

lemma level_thin (hw : B.mass ≤ w) (hA : A ≤ B) (he : A.band = B.band)
    (C) (hP : Named T P) (hb : 0 ≤ b) {t} (ht : t ≤ A.h) :
    p.level w B C P b t = p.level w A C P b t := by
  refine le_antisymm ?_ (h.level_mono hw hA Subset.rfl hP hb le_rfl)
  rw [h.level_sweep hw C hP hb t, h.level_sweep ((Box.mass_le_mass hA).trans hw) C hP hb t, he]
  refine iSup₂_le fun u hu => ?_
  rcases le_total u A.h with hu' | hu'
  · exact le_iSup₂_of_le u (show u ∈ Ioc 0 A.h from ⟨hu.1, hu'⟩) le_rfl
  · rw [h.pureCut_bot ((Box.mass_le_mass (Box.band_box_le hu.2)).trans hw) C hP hb
      (sub_nonpos.mpr (ht.trans hu'))]
    exact bot_le

lemma level_bot (hw : B.mass ≤ w) (C) (hP : Named T P) (hb : 0 ≤ b)
    {t : ℝ} (ht : t ≤ 0) :
    p.level w B C P b t = ⊥ := by
  rw [level, ← h.event_empty hw C P]
  apply h.event_eq_ae hw C hP (lower_levelTest hb _) isLowerSet_empty
  filter_upwards [ae_fiber B.h p.span] with z hz
  exact iff_of_false (ht.trans (add_nonneg hz.1.1.le
    (bill_nonneg hb (fun i => (hz.2 i).1.le)))).not_gt (fun e => e)

lemma level_zero_self (hw : B.mass ≤ w) (C) (hP : Named T P) :
    p.level w B C P 0 B.h = p.packet w B C := by
  rw [level, ← h.event_univ hw C P]
  apply h.event_eq_ae hw C hP (lower_levelTest le_rfl _) isLowerSet_univ
  filter_upwards [ae_fiber B.h p.span,
    ae_affine_ne B.h p.span (c := 1) (b := 0) (Or.inl one_ne_zero) B.h] with z hz ne
  simp at ne
  simp [mem_levelTest, lt_of_le_of_ne hz.1.2 ne]

lemma level_zero (hw : B.mass ≤ w) (C) (hP : Named T P) {t} (ht : t ≤ B.h) :
    p.level w B C P 0 t = p.packet w (B.band.box t) C := by
  have e := Box.band_box_le ht
  have ht' : t ≤ (B.band.box t).h := le_max_left _ _
  have hw' := (Box.mass_le_mass e).trans hw
  rw [h.level_thin hw e rfl C hP le_rfl ht', ← h.level_zero_self hw' C hP]
  rcases le_total 0 t with ht0|ht0
  · rw [Band.h_box_of_nonneg _ ht0]
  · rw [h.level_bot hw' C hP le_rfl ht0, Band.h_box,
      h.level_bot hw' C hP le_rfl (max_le ht0 le_rfl)]

lemma packet_ageTest (hw : B.mass ≤ w) (C) (hP : Named T P) {t} (ht : t ≤ B.h) :
    p.packet w (B.band.box t) C = p.event w B C P (ageTest t) := by
  rw [← h.level_zero hw C hP ht, level]
  apply h.event_eq_ae hw C hP (lower_levelTest le_rfl _) (lower_ageTest _)

  filter_upwards [ae_affine_ne B.h p.span (c := 1) (b := 0) (Or.inl one_ne_zero) t] with z ne
  simp at ne
  simp [mem_levelTest, mem_ageTest, lt_iff_le_and_ne, ne]

lemma event_front (w) (B : Box) (C) (P : Labels T E ι) (i d) :
    p.event w B C P (axisTest i d) = p.front w B C i (fun g => P g i) d :=
  h.event_congr w B (readsOnly_axisTest (mem_singleton _) d) (by
    intro g _ j hj
    rw [mem_singleton_iff.mp hj])

lemma len_front (hw : B.mass ≤ w) (C i) {Q : T.Color → E.Point KB}
    (hQ : ∀ g, Q g ∈ E.rational T.K) {d} (hd : d ∈ Icc 0 (p.span i)) :
    len (p.front w B C i Q d) = (p.scale C * B.mass) * (d / p.span i) := by
  rw [front, h.len_event hw C (fun g _ => hQ g) (lower_axisTest i d),
    ← univ_inter (axisTest i d),
    fiber_axisTest (h.valid.pos i) hd isLowerSet_univ (ReadsOnly.univ _) B.h,
    Measure.real, fiber_univ B.h h.valid.pos,
    ENNReal.toReal_ofReal B.h_nonneg, Box.mass]
  ring

end Page.Geometry

namespace Page.ChartSpec

variable {D : EventChart (p.L w) (Age.law B p.span)}
    (hs : p.ChartSpec w B C P Q D)
include hs

lemma event_full {U} (hU : IsLowerSet U) :
    D.Has (Prod.snd ⁻¹' U) (p.event w B C P U) :=
  (hs.event le_rfl hU).congr ((Age.ae_rectangle B p.span).mono fun _ hr => and_iff_right hr)

lemma level (hA : A ≤ B) (hb : 0 ≤ b) (t) :
    D.Has (Age.rectangle A p.span ∩ Age.simplex t b) (p.level w A C P b t) :=
  hs.event hA (lower_levelTest hb t)

variable (h : p.Geometry)
include h

lemma packet (hw : B.mass ≤ w) (hA : A ≤ B) :
    D.Has (Age.rectangle A p.span) (p.packet w A C) := by
  rw [← h.event_univ ((Box.mass_le_mass hA).trans hw) C P]
  simpa using hs.event hA isLowerSet_univ

lemma front (i d) :
    D.Has {r | r.y i ≤ d} (p.front w B C i (fun g => P g i) d) := by
  rw [← h.event_front]
  exact hs.event_full (lower_axisTest i d)

lemma score (hw : B.mass ≤ w) (hA : A ≤ B) (hP : Named T P) (hb : 0 ≤ b) :
    D.Score ((Age.rectangle A p.span).indicator (Age.score A.h b)) (p.simplex w A C P b) := by
  have wa := (Box.mass_le_mass hA).trans hw
  refine ⟨hs.lo, Eventually.of_forall (fun _ => indicator_nonneg (fun _ _ =>
    Age.score_nonneg ..) _), ⟨A.h, Eventually.of_forall fun r => ?_⟩,
    by simpa using (p.simplex_cap w A C P b).1, ?_⟩
  · by_cases hr : r ∈ Age.rectangle A p.span
    · rw [indicator_of_mem hr]
      exact Age.score_le A.h_nonneg hb hr
    · rw [indicator_of_notMem hr]
      exact A.h_nonneg
  · intro t ht
    rw [h.cut_simplex wa C hP hb ht]
    apply (hs.level hA hb _).congr
    filter_upwards [law_ae_affine_ne B p.span (c := 1) (b := b) (Or.inl one_ne_zero)
      (A.h - t)] with r ne
    rw [one_mul] at ne
    by_cases hr : r ∈ Age.rectangle A p.span
    · simp only [mem_inter_iff, hr, true_and, Age.simplex, mem_ofPred_eq,
        indicator_of_mem hr, Age.score, le_max_iff, ht.not_ge, or_false]
      rw [lt_iff_le_and_ne, and_iff_left ne]
      constructor <;> intro <;> linarith
    · simp [hr, ht.not_ge]

end Page.ChartSpec

end OAI.NumberTheory.BSD.RADCOM.Jet
