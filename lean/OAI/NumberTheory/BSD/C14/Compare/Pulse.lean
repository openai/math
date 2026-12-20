module

public import OAI.NumberTheory.BSD.C14.Compare.Joint
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

open Set Filter intervalIntegral
open MeasureTheory (volume)
open scoped Topology

namespace OAI.NumberTheory.BSD.C14.Wire

variable {C : Stage} [C.Full] {W : Wire C}

/-- Instantaneous rate, defined without derivatives by the pulse length
for a unit block. -/
def pulseRate (W : Wire C) (H : W.Fam) (t : ℝ) : ℝ :=
  len (W.pulse H 1 t)

omit [C.Full] in
lemma len_preimage {X Y : C.Obj} (p : X ⟶ₒ Y) (U : X.DCut) :
    len (p.dcomap U) = Y.vol + len U - len (U ⊔ p.drange) := by
  have h := p.gap_dmap ⊤ U
  rw [Hom.dmap_top, gap_eq_sup, sup_comm, gap_eq, top_inf_eq, DCut.len_top] at h
  cash only [h]

variable {H : W.Fam} {A : W.Antenna} {f : ℝ}

namespace Sharp

/-- Which song we are considering and the corresponding time shift,
abstracted by just the properties we need. -/
structure Side (H : W.Fam) (A : W.Antenna) (f : ℝ) (K : W.Fam) (m : ℝ) : Prop where
  sharp : Sharp H A f
  song : W.IsSong K
  nn : 0 ≤ m
  le : m ≤ A.m
  joint (t : ℝ) : both H A t ≤ W.g K (t+m)
  bound (w : ℝ) : len (K w) - len (K m) ≤ f

lemma left (h : Sharp H A f) : Side H A f H 0 where
  sharp := h
  song := h.song
  nn := le_rfl
  le := h.antenna.m_nn
  joint t := by rw [add_zero]; exact inf_le_left
  bound w := (sub_le_self _ (len_nonneg _)).trans (h.bound w)

lemma right (h : Sharp H A f) : Side H A f (A.plus H) A.m where
  sharp := h
  song := h.song.plus h.antenna
  nn := h.antenna.m_nn
  le := le_rfl
  joint _ := inf_le_right
  bound w := by
    rw [h.antenna.plus_full h.ok H le_rfl, DCut.len_top,
      h.ok.vol_of_nonneg h.antenna.m_nn, ← h.antenna.vol,
      Antenna.plus]
    have hv := (A.eval w).len_dmap_le ⊤
    rw [Hom.dmap_top, DCut.len_top] at hv
    cash only [h.bound w, hv, len_val (H w) (A.eval w).drange,
               len_nonneg (H w ⊓ (A.eval w).drange)]

namespace Side

variable {K : W.Fam} {m : ℝ} (h : Side H A f K m) {a c d e t N b : ℝ}
include h

private lemma pulse_bound' (hd : 0 ≤ d) (ha : 0 ≤ a) (hac : a ≤ c) :
    (∫ t in a..c, len (W.pulse K d (t+m))) ≤
      d * (len (K (c+m)) - len (K (a+m))) := by
  rw [integral_comp_add_right (fun t => len (W.pulse K d t))]
  exact h.song.pulse_bound h.sharp.ok hd (add_nonneg ha h.nn) (by cash)

private lemma anti (hd : 0 ≤ d) :
    Antitone fun t => len (W.pulse K d (t+m)) :=
  fun _ _ h' => h.sharp.ok.len_pulse_anti K hd (by cash)

private lemma low (hd : 0 ≤ d) (ht : 0 ≤ t) (hb : t+A.m ≤ b) :
    signal H A b d t ≤ W.pulse K d (t+m) := by
  rw [pulse, max_eq_left (add_nonneg ht h.nn)]
  exact (W.free_mono (h.joint t) b d).trans
    ((h.sharp.ok.stable_g ..).free_anti h.sharp.ok hd (add_nonneg ht h.nn)
      (by cash only [h.le, hb]))

private lemma upper (hd : 0 ≤ d) (ha : 0 ≤ a) (hac : a ≤ c) (hb : c+A.m ≤ b) :
    (∫ t in a..c, len (signal H A b d t)) ≤
      d * (len (K (c+m)) - len (K (a+m))) :=
  (integral_mono_on hac (len_signal_anti ..).intervalIntegrable
    (h.anti hd).intervalIntegrable (fun t ht =>
      len_mono (h.low hd (ha.trans ht.1) (by cash only [ht.2, hb])))).trans
      (h.pulse_bound' hd ha hac)

lemma integral_signal (hs : Sched H A N f) (hb : N+A.m ≤ b)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ N) :
    (∫ t in a..c, len (signal H A b d t)) =
      d * (len (K (c+m)) - len (K (a+m))) := by
  refine le_antisymm (h.upper hd ha hac (by cash)) ?_
  have hi := hs.signal_area h.sharp.ok h.sharp.antenna (by cash) hb hd
  have antiq := len_signal_anti H A b d
  rw [← integral_add_adjacent_intervals (b:=a)
      antiq.intervalIntegrable antiq.intervalIntegrable,
      ← integral_add_adjacent_intervals (a:=a) (b:=c)
      antiq.intervalIntegrable antiq.intervalIntegrable] at hi
  have hL := h.upper hd le_rfl ha (show a+A.m ≤ b by cash)
  have hR := h.upper hd (ha.trans hac) hc hb
  rw [zero_add] at hL
  cash only [hi, hL, hR, mul_le_mul_of_nonneg_left (h.bound (N+m)) hd]

/-- Pointwise cross-normalized squeeze, even for different block lengths. -/
lemma cross (hs : Sched H A N f) (hb : N+A.m ≤ b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (ht : 0 ≤ t) (htN : t ≤ N) :
    e * len (W.pulse K d (t+m)) ≤ d * len (signal H A b e t) := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [h.sharp.ok.signal_zero h.sharp.song h.sharp.antenna
          ((add_nonneg htN h.sharp.antenna.m_nn).trans hb) he,
        DCut.len_top, h.sharp.ok.vol_of_nonneg he]
    calc
      _ ≤ e * (d * W.rho) :=
        mul_le_mul_of_nonneg_left (h.sharp.ok.len_le hd _) he
      _ = _ := by ring
  refine ge_of_tendsto (((tendsto_signal H A b e t).len).const_mul d) ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with u hu
  -- Compare the average on [u, t].
  have h₁ := integral_lower hu.2.le (h.anti hd).intervalIntegrable
    (fun _ h' => h.anti hd h'.2)
  have h₂ := integral_upper hu.2.le (len_signal_anti H A b e).intervalIntegrable
    (fun _ h' => len_signal_anti H A b e h'.1)
  rw [h.integral_signal hs hb he hu.1.le hu.2.le htN] at h₂
  have l := mul_le_mul_of_nonneg_left
    (h₁.trans (h.pulse_bound' hd hu.1.le hu.2.le)) he
  have r := mul_le_mul_of_nonneg_left h₂ hd
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hu.2)
  cash only [l, r]

lemma signal_eq (hs : Sched H A N f) (hb : N+A.m ≤ b)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (htN : t ≤ N) :
    signal H A b d t = W.pulse K d (t+m) := by
  refine eq_of_len (h.low hd ht (by cash)) ?_
  rcases hd.eq_or_lt with rfl|hd
  · rw [h.sharp.ok.len_zero le_rfl, h.sharp.ok.len_zero le_rfl]
  · exact le_of_mul_le_mul_left (h.cross hs hb hd.le hd.le ht htN) hd

lemma pulse_eq (hd : 0 ≤ d) (ht : 0 ≤ t) :
    W.pulse K d (t+m) = W.pulse H d t := by
  obtain ⟨N,htN,hs⟩ := h.sharp.sched t
  rw [← h.signal_eq hs le_rfl hd ht htN,
    h.sharp.left.signal_eq hs le_rfl hd ht htN, add_zero]

lemma pulse_length (hd : 0 ≤ d) (ht : 0 ≤ t) :
    len (W.pulse K d (t+m)) = d * W.pulseRate H t := by
  obtain ⟨N,htN,hs⟩ := h.sharp.sched t
  have h₁ := h.cross hs le_rfl hd zero_le_one ht htN
  have h₂ := h.cross hs le_rfl zero_le_one hd ht htN
  rw [h.signal_eq hs le_rfl zero_le_one ht htN, h.pulse_eq zero_le_one ht, one_mul] at h₁
  rw [h.signal_eq hs le_rfl hd ht htN, h.pulse_eq zero_le_one ht, one_mul] at h₂
  exact le_antisymm h₁ h₂

lemma length_increment (ht : 0 ≤ t) :
    len (K (t+m)) - len (K m) = ∫ u in (0:ℝ)..t, W.pulseRate H u := by
  obtain ⟨N,htN,hs⟩ := h.sharp.sched t
  have he := h.integral_signal hs le_rfl zero_le_one le_rfl ht htN
  rw [zero_add, one_mul] at he
  rw [← he]
  refine integral_congr ?_
  intro u hu
  rw [uIcc_of_le ht] at hu
  dsimp
  rw [h.signal_eq hs le_rfl zero_le_one hu.1 (hu.2.trans htN),
      h.pulse_eq zero_le_one hu.1, pulseRate]

lemma free_eq (hd : 0 ≤ d) (ht : 0 ≤ t) (hb : t+m ≤ b) :
    W.free (W.g K (t+m)) b d = W.pulse H d t := by
  have h0 := add_nonneg ht h.nn
  rw [← h.pulse_eq hd ht]
  have st := h.sharp.ok.stable_g K (t+m)
  apply le_antisymm
  · rw [pulse, max_eq_left h0]; exact st.free_anti h.sharp.ok hd h0 hb
  · obtain ⟨N,hbN,hs⟩ := h.sharp.sched b
    rw [← h.signal_eq hs le_rfl hd ht (show t ≤ N by cash only [hb,hbN,h.nn])]
    exact (W.free_mono (h.joint t) _ _).trans
      (st.free_anti h.sharp.ok hd (h0.trans hb)
        (hbN.trans (le_add_of_nonneg_right h.sharp.antenna.m_nn)))

lemma g_length {w : ℝ} (ht : 0 ≤ t) (hw : t+m ≤ w) :
    len (W.g K (t+m) w) =
      len (K (t+m)) + (w-(t+m)) * W.pulseRate H t := by
  have ha := add_nonneg ht h.nn
  have hp := h.pulse_length (sub_nonneg.mpr hw) ht
  rw [pulse, max_eq_left ha, free, add_sub_cancel,
    h.sharp.ok.len_tail hw (sub_le_self w ha) (by cash), h.song.pref_g h.sharp.ok] at hp
  cash only [hp]

end Side

variable (h : Sharp H A f) {t d w : ℝ}
include h

lemma len_plus (ht : 0 ≤ t) :
    len (A.plus H (t+A.m)) = len (H t) + A.m * W.rho := by
  have h₁ := h.left.length_increment ht
  have h₂ := h.right.length_increment ht
  rw [add_zero, h.ok.len_zero le_rfl, sub_zero] at h₁
  rw [h.antenna.plus_full h.ok H le_rfl, DCut.len_top,
      h.ok.vol_of_nonneg h.antenna.m_nn, ← h₁] at h₂
  cash only [h₂]

lemma len_pulse (hd : 0 ≤ d) (ht : 0 ≤ t) :
    len (W.pulse H d t) = d * W.pulseRate H t := by
  simpa only [add_zero] using h.left.pulse_length hd ht

lemma len_g (ht : 0 ≤ t) (hw : t ≤ w) :
    len (W.g H t w) = len (H t) + (w-t) * W.pulseRate H t := by
  have this := h.left.g_length ht (w := w) (by simpa)
  rwa [add_zero] at this

lemma integral_rate (ht : 0 ≤ t) :
    (∫ u in (0:ℝ)..t, W.pulseRate H u) = len (H t) := by
  rw [← h.left.length_increment ht, add_zero, h.ok.len_zero le_rfl, sub_zero]

lemma tail_g (ht : 0 ≤ t) (hd : 0 ≤ d) (hw : t+d ≤ w) :
    W.tail d (W.g H t w) = W.pulse H d t := by
  have this := h.left.free_eq hd ht (b := w-d) (by cash)
  rwa [free, add_zero, sub_add_cancel] at this

lemma tail_g_plus (ht : 0 ≤ t) (hd : 0 ≤ d) (hw : t+A.m+d ≤ w) :
    W.tail d (W.g (A.plus H) (t+A.m) w) = W.pulse H d t := by
  have this := h.right.free_eq hd ht (b := w-d) (by cash)
  rwa [free, sub_add_cancel] at this

lemma tendsto_pulse (hd : 0 ≤ d) (t : ℝ) :
    Tendsto (W.pulse H d) (𝓝[<] t) (𝓝 (W.pulse H d t)) := by
  rcases le_or_gt t 0 with ht|ht
  · rw [h.ok.pulse_top H hd ht]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (h.ok.pulse_top H hd ((mem_Iio.mp hu).le.trans ht)).symm)
  · rw [← h.tail_g ht.le hd le_rfl]
    have hl : Tendsto (fun u => W.tail d (W.g H u (t+d))) (𝓝[<] t)
        (𝓝 (W.tail d (W.g H t (t+d)))) :=
      ((W.continuous_tail (t+d) d).tendsto _).comp (W.tendsto_g H t _)
    exact hl.congr' (by
      filter_upwards [Ioo_mem_nhdsLT ht] with u hu
      exact h.tail_g hu.1.le hd (add_le_add_left hu.2.le _))

lemma preimage_length (hw : A.m ≤ w) :
    len ((A.eval w).dcomap (H w)) = len (H w) - len (H (w-A.m)) := by
  have hp := h.len_plus (sub_nonneg.mpr hw)
  rw [sub_add_cancel] at hp
  rw [len_preimage, h.antenna.vol, ← Antenna.plus, hp]
  ring

lemma preimage_le (hw : A.m ≤ w) :
    w * len ((A.eval w).dcomap (H w)) ≤ A.m * len (H w) := by
  rw [h.preimage_length hw]
  cash only [h.song.ratio h.ok (sub_nonneg.mpr hw) (sub_le_self w h.antenna.m_nn)]

lemma g_plus (ht : 0 ≤ t) (hw : t + A.m ≤ w) :
    W.g (A.plus H) (t+A.m) w = W.g H t w ⊔ (A.eval w).drange := by
  have hm := h.antenna.m_nn
  have hw₀ : t ≤ w := by cash
  have hp := h.song.plus h.antenna
  have h1 := h.song.self_le_g t w
  have h2 : H w ⊔ (A.eval w).drange ≤ W.g (A.plus H) (t+A.m) w :=
    hp.self_le_g (t+A.m) w
  apply le_antisymm
  · -- On the prefix of width t+m, already `A.plus H w` suffices.
    -- On the tail, already `W.g H t w` suffices.
    have hd := sub_nonneg.mpr hw
    refine h.ok.le_of_tail hw (sub_le_self w (add_nonneg ht hm)) (add_sub_cancel ..) ?_ ?_
    · rw [hp.pref_g h.ok, ← hp.pref hw]
      exact Hom.dmap_mono _ (le_inf h2 (sup_le_sup h1 le_rfl))
    · rw [h.tail_g_plus ht hd (by cash), ← h.tail_g ht hd (w:=w) (by cash)]
      exact W.tail_mono _ le_sup_left
  · refine sup_le ?_ (le_sup_right.trans h2)
    -- Use the shorter prefix of width t.
    refine h.ok.le_of_tail hw₀ (sub_le_self w ht) (add_sub_cancel ..) ?_ ?_
    · rw [h.song.pref_g h.ok, ← h.song.pref hw₀]
      exact Hom.dmap_mono _ (le_inf h1 (le_sup_left.trans h2))
    · have hd := sub_nonneg.mpr hw₀
      rw [h.tail_g ht hd (by cash), ← h.tail_g_plus ht hd (w:=w+A.m) (by cash)]
      exact (h.ok.stable_g ..).tail_anti h.ok hd (by cash) (by cash)

lemma len_pre_g (ht : 0 ≤ t) (hw : t + A.m ≤ w) :
    len ((A.eval w).dcomap (W.g H t w)) = A.m * W.pulseRate H t := by
  rw [len_preimage, ← h.g_plus ht hw, h.len_g ht (by cash only [hw,h.antenna.m_nn]),
    h.right.g_length ht hw, h.len_plus ht, h.antenna.vol]
  ring

end Sharp

/-- Slot preimage, tested at every width. -/
def Antenna.level (A : W.Antenna) (H : W.Fam) (t : ℝ) : A.obj.DCut :=
  ⨅ w, (A.eval w).dcomap (W.g H t w)

lemma Antenna.level_le (A : W.Antenna) (H : W.Fam) (t w : ℝ) :
    A.level H t ≤ (A.eval w).dcomap (W.g H t w) :=
  iInf_le _ w

lemma Antenna.level_anti (A : W.Antenna) (H : W.Fam) : Antitone (A.level H) :=
  fun _ _ h => iInf_mono fun w => Hom.dcomap_mono _ (W.g_anti H h w)

lemma Sharp.level_eq (h : Sharp H A f) {t w : ℝ} (ht : 0 ≤ t) (hw : t + A.m ≤ w) :
    A.level H t = (A.eval w).dcomap (W.g H t w) := by
  refine le_antisymm (A.level_le ..) (le_iInf ?_)
  have aux {v u : ℝ} (he : v ≤ u) :
      (A.eval u).dcomap (W.g H t u) ≤ (A.eval v).dcomap (W.g H t v) := by
    rw [← h.antenna.pref he, Hom.comp_dcomap]
    exact Hom.dcomap_mono _ (Hom.dmap_le_iff_le_dcomap.mp ((h.ok.stable_g H t).pref he))
  intro v
  rcases le_total v w with he|he
  · exact aux he
  · exact (eq_of_len_eq (aux he) (by rw [h.len_pre_g ht (hw.trans he), h.len_pre_g ht hw])).ge

lemma Sharp.len_level (h : Sharp H A f) {t : ℝ} (ht : 0 ≤ t) :
    len (A.level H t) = A.m * W.pulseRate H t := by
  rw [h.level_eq ht le_rfl, h.len_pre_g ht le_rfl]

end OAI.NumberTheory.BSD.C14.Wire
