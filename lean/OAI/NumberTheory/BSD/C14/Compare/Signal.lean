module

public import OAI.NumberTheory.BSD.C14.Compare.Pulse
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.HeckeWeil.JM.Layer
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Tape and slot comparison flags before translation

Defined from any sharp song, hence in particular an early cut on a
restriction family. Called `echo` (λ) and `reply` (Λ). The latter
also takes an antenna (= slot data). The sharpness hypothesis really
does involve an antenna; the echo itself does not.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C14.Wire
variable {C : Stage} [C.Full] {W : Wire C}

/-- Comparison on the tape (λ). -/
def echo (W : Wire C) (H : W.Fam) (d : ℝ) : F (W.tape d).DCut :=
  assemble _ (W.pulse H d)

/-- Comparison on the slot (Λ). -/
def Antenna.reply (A : W.Antenna) (H : W.Fam) : F A.obj.DCut :=
  assemble _ (A.level H)

variable {A : W.Antenna} {H : W.Fam} {f d u t : ℝ}

lemma Antenna.level_top (A : W.Antenna) (H : W.Fam) (ht : t ≤ 0) :
    A.level H t = ⊤ := by
  apply top_unique
  refine le_iInf fun w => ?_
  rw [W.g_top H ht, Hom.dcomap_top]

lemma Antenna.level_mono (A : W.Antenna) {K : W.Fam}
    (h : H ≤ K) (t : ℝ) : A.level H t ≤ A.level K t :=
  iInf_mono fun w => Hom.dcomap_mono _ (W.g_mono h t w)

lemma pulse_mono (W : Wire C) {H K : W.Fam} (h : H ≤ K) (d t : ℝ) :
    W.pulse H d t ≤ W.pulse K d t :=
  W.free_mono (W.g_mono h t) _ _

lemma OK.pulseRate_top (ok : W.OK) (H : W.Fam) (ht : t ≤ 0) :
    W.pulseRate H t = W.rho := by
  rw [pulseRate, ok.pulse_top H zero_le_one ht, DCut.len_top,
    ok.vol_of_nonneg zero_le_one, one_mul]

namespace Sharp

variable (h : Sharp H A f)
include h

lemma reaches : ∃ u, 0 ≤ u ∧ len (H u) = f := by
  obtain ⟨u, hu, s⟩ := h.sched 0
  exact ⟨u, hu, le_antisymm (h.bound _) (s.bound h.ok h.song h.antenna hu)⟩

lemma len_pulse_all (hd : 0 ≤ d) (t : ℝ) :
    len (W.pulse H d t) = d * W.pulseRate H t := by
  rcases le_total 0 t with ht|ht
  · exact h.len_pulse hd ht
  rw [h.ok.pulseRate_top H ht, h.ok.pulse_top H hd ht, DCut.len_top, h.ok.vol_of_nonneg hd]

lemma len_level_all (t : ℝ) : len (A.level H t) = A.m * W.pulseRate H t := by
  rcases le_total 0 t with ht|ht
  · exact h.len_level ht
  rw [h.ok.pulseRate_top H ht, A.level_top H ht, DCut.len_top, h.antenna.vol]

lemma pulseRate_of_gt (hu : 0 ≤ u) (he : len (H u) = f) (ht : u < t) :
    W.pulseRate H t = 0 := by
  have ha : Antitone (W.pulseRate H) := h.ok.len_pulse_anti H zero_le_one
  have h₁ := integral_lower ht.le ha.intervalIntegrable (fun _ h' => ha h'.2)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=u) (c:=t)
    (μ:=MeasureTheory.volume) ha.intervalIntegrable ha.intervalIntegrable
  rw [h.integral_rate hu, h.integral_rate (hu.trans ht.le), he] at h₂
  refine le_antisymm ?_ (len_nonneg _)
  cash only [ht, h₁, h₂, h.bound t]

private lemma readable {L : Type*} [RankLat L] {c : ℝ}
    (x : ℝ → L) (hx : Antitone x) (hx₀ : ∀ t ≤ 0, x t = ⊤)
    (hxlen : ∀ t, len (x t) = c * W.pulseRate H t)
    (hu : 0 ≤ u) (he : len (H u) = f) :
    cut (assemble (F L) x) = x ∧
    InCap 0 u (assemble (F L) x) ∧
    len (assemble (F L) x) = c * f := by
  have hend (t) (ht : u < t) : x t = ⊥ :=
    len_eq_zero.mp (by rw [hxlen, h.pulseRate_of_gt hu he ht, mul_zero])
  have hl (t) : ContinuousWithinAt x (Set.Iic t) t := by
    rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have hc : Tendsto (W.pulseRate H) (𝓝[<] t) (𝓝 (W.pulseRate H t)) :=
      (h.tendsto_pulse zero_le_one t).len
    rw [← sub_self (c * W.pulseRate H t)]
    apply (((hc.const_mul c).sub_const _).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have e := hx (Set.mem_Iio.mp hz).le
    rw [dist_eq_d1, d1, gap_of_le e, add_zero, gap_eq, inf_eq_right.mpr e, hxlen, hxlen]
  have hc : cut (assemble (F L) x) = x :=
    cut_assemble (isFil_bounded (X:=F L) x hx hl 0 u hx₀ hend)
  have hcap : InCap 0 u (assemble (F L) x) :=
    ⟨anchor_le_iff.mpr (by rw [hc]; exact hx₀ _ le_rfl),
     le_anchor_iff.mpr (by rw [hc]; exact hend)⟩
  refine ⟨hc, hcap, ?_⟩
  rw [← hcap.clip_eq, ← HeckeWeil.JM.value_top, HeckeWeil.JM.cap_formula _ _ hu,
    zero_mul, zero_add, ← he, ← h.integral_rate hu, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun t _ => by rw [HeckeWeil.JM.upper, top_inf_eq, hc]; apply hxlen)

private lemma echo_ok (hd : 0 ≤ d) (hu : 0 ≤ u) (he : len (H u) = f) :
    cut (W.echo H d) = W.pulse H d ∧ InCap 0 u (W.echo H d) ∧ len (W.echo H d) = d * f :=
  h.readable _ (h.ok.pulse_anti H hd) (fun _ => h.ok.pulse_top H hd) (h.len_pulse_all hd) hu he

private lemma reply_ok (hu : 0 ≤ u) (he : len (H u) = f) :
    cut (A.reply H) = A.level H ∧ InCap 0 u (A.reply H) ∧ len (A.reply H) = A.m * f :=
  h.readable _ (A.level_anti H) (fun _ => A.level_top H) h.len_level_all hu he

lemma cut_echo (hd : 0 ≤ d) : cut (W.echo H d) = W.pulse H d := by
  obtain ⟨_, hu, he⟩ := h.reaches
  exact (h.echo_ok hd hu he).1

lemma echo_inCap (hd : 0 ≤ d) (hu : 0 ≤ u) (he : len (H u) = f) :
    InCap 0 u (W.echo H d) :=
  (h.echo_ok hd hu he).2.1

lemma len_echo (hd : 0 ≤ d) : len (W.echo H d) = d * f := by
  obtain ⟨_, hu, he⟩ := h.reaches
  exact (h.echo_ok hd hu he).2.2

lemma cut_reply : cut (A.reply H) = A.level H := by
  obtain ⟨_, hu, he⟩ := h.reaches
  exact (h.reply_ok hu he).1

lemma reply_inCap (hu : 0 ≤ u) (he : len (H u) = f) :
    InCap 0 u (A.reply H) :=
  (h.reply_ok hu he).2.1

lemma len_reply : len (A.reply H) = A.m * f := by
  obtain ⟨_, hu, he⟩ := h.reaches
  exact (h.reply_ok hu he).2.2

end Sharp

/-! ## Time translation

To bound flags when translating by c ≥ 0 we can use suffix trimming.
-/

variable {c : ℝ} {K : W.Fam}

lemma OK.g_suf (ok : W.OK) (hc : 0 ≤ c)
    (h : ∀ v, (W.suf (v+c) v (le_add_of_nonneg_right hc)).dmap (H (v+c)) ≤ K v)
    (t v : ℝ) :
    (W.suf (v+c) v (le_add_of_nonneg_right hc)).dmap (W.g H t (v+c)) ≤
    W.g K (t-c) v := by
  refine le_g.mpr ?_
  intro d hd hdt e he hde
  have h₁ : e+c ≤ v+c := by cash
  have h₂ : d+c ≤ e+c := by cash
  have h₃ : v ≤ v+c := by cash
  have h₄ : e ≤ e+c := by cash
  rw [← Hom.comp_dmap, clip, ← Hom.assoc,
      ← ok.comm h₁ h₃ h₄ he (by cash), Hom.assoc, ok.suf_comp,
      ← ok.suf_comp h₂ (le_add_of_nonneg_right hc), ← Hom.assoc, Hom.comp_dmap]
  exact (Hom.dmap_mono _ (W.g_clip H (add_nonneg hd hc) (by cash) h₁ h₂)).trans (h _)

lemma OK.pulse_suf (ok : W.OK) (hc : 0 ≤ c)
    (h : ∀ v, (W.suf (v+c) v (le_add_of_nonneg_right hc)).dmap (H (v+c)) ≤ K v)
    (hd : 0 ≤ d) (t : ℝ) :
    W.pulse H d t ≤ W.pulse K d (t-c) := by
  rcases le_total (t-c) 0 with ht|ht
  · rw [ok.pulse_top K hd ht]
    exact le_top
  rw [pulse, pulse, max_eq_left (show 0 ≤ t by cash only [ht,hc]), max_eq_left ht,
      free, free, show t+d=t-c+d+c by ring]
  exact (ok.tail_le_suf hd (show d ≤ t-c+d by cash) (le_add_of_nonneg_right hc) _).trans
    (W.tail_mono d (ok.g_suf hc h t _))

/-! ## Naturality -/

/-- A transfer commutes with prefix and suffix image. Used both with an
actual morphism and with extending by a fresh factor. -/
structure Transfer (W R : Wire C)
    (a : ∀ w, (W.tape w).DCut → (R.tape w).DCut) : Prop where
  bot (w) : a w ⊥ = ⊥
  mono (w) : Monotone (a w)
  pref {w d} (h : d ≤ w) (U) :
    a d ((W.pref w d h).dmap U) = (R.pref w d h).dmap (a w U)
  suf {w d} (h : d ≤ w) (U) :
    a d ((W.suf w d h).dmap U) = (R.suf w d h).dmap (a w U)

namespace Transfer
variable {R : Wire C} {a : ∀ w, (W.tape w).DCut → (R.tape w).DCut}
  (τ : Transfer W R a) {J : R.Fam}
include τ

lemma g_le (h : ∀ w, a w (H w) ≤ J w) (t w : ℝ) :
    a w (W.g H t w) ≤ R.g J t w := by
  refine le_g.mpr ?_
  intro d hd hdt e he hde
  rw [clip, Hom.comp_dmap, ← τ.pref, ← τ.suf, ← Hom.comp_dmap]
  exact (τ.mono d (W.g_clip H hd hdt he hde)).trans (h d)

omit [C.Full] in
lemma tail_le {w : ℝ} (U : (W.tape w).DCut) (d : ℝ) :
    a d (W.tail d U) ≤ R.tail d (a w U) := by
  unfold tail
  split
  · rw [τ.suf]
    refine Hom.dmap_mono _ (le_inf (τ.mono w inf_le_left) ?_)
    rw [← Hom.dmap_eq_bot, ← τ.pref, (Hom.dmap_eq_bot _ _).mpr inf_le_right, τ.bot]
  · rw [τ.bot]

lemma pulse_le (h : ∀ w, a w (H w) ≤ J w) (d t : ℝ) :
    a d (W.pulse H d t) ≤ R.pulse J d t :=
  (τ.tail_le ..).trans (R.tail_mono d (τ.g_le h t _))

lemma level_le {B : R.Antenna} (b : A.obj.DCut → B.obj.DCut)
    (hb : ∀ w U, (B.eval w).dmap (b U) ≤ a w ((A.eval w).dmap U))
    (h : ∀ w, a w (H w) ≤ J w) (t : ℝ) :
    b (A.level H t) ≤ B.level J t := by
  refine le_iInf fun w => Hom.dmap_le_iff_le_dcomap.mp ?_
  exact (hb w _).trans
    ((τ.mono w (Hom.dmap_le_iff_le_dcomap.mpr (A.level_le H t w))).trans (τ.g_le h t w))

end Transfer
end OAI.NumberTheory.BSD.C14.Wire

/-!
# Testing a slot cut

Test the slot by eval at each width modulo the song H. For a step
from time a to time t, write U for the live part at a. Add its
t-width image to H; the tail freedom Y then measures mass eliminated.
Both survivors and tail freedoms have sharp constraints via the reply
and echo respectively.

This file works just in the generic fiber, so the slot is represented
by an `Antenna`. Later we also use lattices at each width. Definitions
`live` and `report` are on slot in fixed coordinates and on tape
respectively.
-/


namespace OAI.NumberTheory.BSD.C14.Wire

variable {C : Stage} {W : Wire C}

namespace Antenna
variable (A : W.Antenna) (H : W.Fam) (V : A.obj.DCut)

/-- Survivor at width t. -/
def live (t : ℝ) : A.obj.DCut :=
  V ⊓ (A.eval t).dcomap (H t)

/-- At width t, augment by the input/cut. -/
def augment (t : ℝ) : (W.tape t).DCut :=
  H t ⊔ (A.eval t).dmap V

/-- Output for width d from the step a to t (used with a+d=t). -/
def report (a t d : ℝ) : (W.tape d).DCut :=
  W.tail d (A.augment H (A.live H V a) t)

lemma live_le (t : ℝ) : A.live H V t ≤ V := inf_le_left

lemma eval_live (t : ℝ) : (A.eval t).dmap (A.live H V t) ≤ H t :=
  Hom.dmap_le_iff_le_dcomap.mpr inf_le_right

lemma le_augment (t : ℝ) : H t ≤ A.augment H V t := le_sup_left

lemma augment_le (t : ℝ) : A.augment H V t ≤ A.plus H t :=
  sup_le_sup le_rfl (Hom.dmap_le_drange ..)

lemma augment_length (t : ℝ) :
    len (A.augment H V t) = len (H t) + (len V - len (A.live H V t)) := by
  rw [live, ← gap_eq, ← Hom.gap_dmap, gap_eq_sup, augment, sup_comm]
  ring

lemma report_ge (a t d : ℝ) :
    W.tail d (H t) ≤ A.report H V a t d :=
  W.tail_mono _ (A.le_augment ..)

end Antenna

namespace Sharp
variable {A : W.Antenna} {H : W.Fam} {f : ℝ}
variable (h : Sharp H A f) (V : A.obj.DCut) {a t d : ℝ}
include h

lemma live_zero [C.Strict] : A.live H V 0 = V := by
  rw [Antenna.live, h.ok.top_of_nonpos le_rfl (H 0), Hom.dcomap_top, inf_top_eq]

lemma live_anti : Antitone (A.live H V) := by
  intro a t ha
  change _ ≤ V ⊓ (A.eval a).dcomap (H a)
  refine le_inf (A.live_le ..) (Hom.dmap_le_iff_le_dcomap.mp ?_)
  rw [← h.antenna.pref ha, Hom.comp_dmap, ← h.song.pref ha]
  exact Hom.dmap_mono _ (A.eval_live ..)

lemma live_live (ha : a ≤ t) :
    A.live H (A.live H V a) t = A.live H V t :=
  le_antisymm (inf_le_inf (A.live_le ..) le_rfl) (le_inf (h.live_anti V ha) inf_le_right)

lemma pref_augment (ha : a ≤ t) :
    (W.pref t a ha).dmap (A.augment H (A.live H V a) t) = H a := by
  rw [Antenna.augment, Hom.dmap_sup, h.song.pref, ← Hom.comp_dmap, h.antenna.pref]
  exact sup_eq_left.mpr (A.eval_live ..)

lemma len_report (ha : a ≤ t) (hd : d ≤ t) (he : a+d = t) :
    len (A.report H V a t d) = len (W.tail d (H t)) +
      (len (A.live H V a) - len (A.live H V t)) := by
  rw [Antenna.report, h.ok.len_tail ha hd he, h.pref_augment, A.augment_length,
    h.live_live V ha, h.song.len_tail h.ok ha hd he]
  ring

variable [C.Full]

lemma live_reply (t : ℝ) : A.live H V t ≤ cut (A.reply H) (t - A.m) := by
  rw [h.cut_reply]
  rcases le_total (t - A.m) 0 with ht|ht
  · rw [A.level_top H ht]
    exact le_top
  rw [h.level_eq ht (sub_add_cancel t A.m).le]
  exact inf_le_right.trans (Hom.dcomap_mono _ (h.song.self_le_g _ _))

lemma live_bot (hc : cut (A.reply H) (t - A.m) = ⊥) : A.live H V t = ⊥ :=
  le_bot_iff.mp ((h.live_reply V t).trans_eq hc)

lemma tail_echo (hd : 0 ≤ d) (ht : d ≤ t) :
    W.tail d (H t) ≤ cut (W.echo H d) (t-d) := by
  rw [h.cut_echo hd, ← h.tail_g (sub_nonneg.mpr ht) hd (sub_add_cancel t d).le]
  exact W.tail_mono d (h.song.self_le_g _ _)

lemma report_echo (a t : ℝ) (hd : 0 ≤ d) :
    A.report H V a t d ≤ cut (W.echo H d) (t-d-A.m) := by
  rw [h.cut_echo hd]
  rcases le_total (t-d-A.m) 0 with ht|ht
  · rw [h.ok.pulse_top H hd ht]
    exact le_top
  rw [← h.tail_g_plus ht hd (show (t-d-A.m)+A.m+d ≤ t by cash)]
  exact W.tail_mono d ((A.augment_le ..).trans ((h.song.plus h.antenna).self_le_g _ _))

end Sharp
end OAI.NumberTheory.BSD.C14.Wire

/-! ## Discrete mesh and ordinary pairing sums -/

namespace OAI.NumberTheory.BSD.C14.Compare
open HeckeWeil.JM
open Finset (range)
open MeasureTheory (volume)

/-- Step index in real units. -/
def tick (d : ℝ) (i : ℕ) : ℝ := i*d

variable {d : ℝ} {n : ℕ}

@[simp] lemma tick_zero (d : ℝ) : tick d 0 = 0 := by simp [tick]

lemma tick_succ (d : ℝ) (i : ℕ) : tick d (i+1) = tick d i + d := by
  simp [tick, add_mul]

lemma tick_diff (d : ℝ) (i : ℕ) : tick d (i+1) - tick d i = d := by
  simp [tick_succ]

lemma tick_ann (d : ℝ) (i : ℕ) : tick d (i+1) - d = tick d i := by
  simp [tick_succ]

lemma tick_nn (hd : 0 ≤ d) (i : ℕ) : 0 ≤ tick d i :=
  mul_nonneg (by positivity) hd

lemma tick_mono (hd : 0 ≤ d) : Monotone (tick d) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hd

lemma tick_le (hd : 0 ≤ d) (i : ℕ) : tick d i ≤ tick d (i+1) :=
  tick_mono hd (Nat.le_succ i)

lemma le_tick (hd : 0 ≤ d) (i : ℕ) : d ≤ tick d (i+1) := by
  rw [tick_succ]
  exact le_add_of_nonneg_left (tick_nn hd i)

lemma exists_tick_gt (hd : 0 < d) (u : ℝ) : ∃ n, u < tick d n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (u/d)
  exact ⟨n, (div_lt_iff₀ hd).mp hn⟩

lemma integral_slices (n : ℕ) {g : ℝ → ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b) :
    (∫ x in (0:ℝ)..tick d n, g x) =
      ∑ i ∈ range n, ∫ x in tick d i..tick d (i+1), g x := by
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hg _ _), tick_zero]

variable {g : ℝ → ℝ}

lemma sum_right_le (hd : 0 ≤ d) (hg : Antitone g) (n : ℕ) :
    ∑ i ∈ range n, d * g (tick d (i+1)) ≤ ∫ x in (0:ℝ)..tick d n, g x := by
  rw [integral_slices n (fun _ _ => hg.intervalIntegrable)]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Wire.integral_lower (tick_le hd i) hg.intervalIntegrable (fun _ hx => hg hx.2)
  rwa [tick_diff] at h

lemma le_sum_left (hd : 0 ≤ d) (hg : Antitone g) (n : ℕ) :
    (∫ x in (0:ℝ)..tick d n, g x) ≤ ∑ i ∈ range n, d * g (tick d i) := by
  rw [integral_slices n (fun _ _ => hg.intervalIntegrable)]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Wire.integral_upper (tick_le hd i) hg.intervalIntegrable (fun _ hx => hg hx.1)
  rwa [tick_diff] at h

lemma sum_delta (n : ℕ) (d : ℝ) (g : ℕ → ℝ) :
    ∑ i ∈ range n, d*g i - ∑ i ∈ range n, d*g (i+1) = d*g 0 - d*g n := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_range_sub' (fun i => d*g i) n

section
variable {L : Type*} [RankLat L] {x : F L} (U : L)

lemma value_mesh (hd : 0 ≤ d) (hx : InCap 0 (tick d n) x) :
    ∑ i ∈ range n, d * upper U x (tick d i) ≤ value U x + d * len U ∧
    value U x ≤ (∑ i ∈ range n, d * upper U x (tick d (i+1))) + d * len U := by
  have hv := cap_formula U x (tick_nn hd n)
  rw [hx.clip_eq, zero_mul, zero_add] at hv
  have hl := le_sum_left hd (upper_anti U x) n
  have hr := sum_right_le hd (upper_anti U x) n
  have he := sum_delta n d (fun i => upper U x (tick d i))
  have h₀ : upper U x (tick d 0) ≤ len U := len_mono inf_le_left
  have hn : 0 ≤ upper U x (tick d n) := len_nonneg _
  constructor <;> cash

lemma value_mesh_sub (hd : 0 ≤ d) {m : ℝ} (hm : 0 ≤ m)
    (hx : InCap 0 (tick d n - m) x) :
    ∑ i ∈ range n, d * upper U x (tick d i - m) ≤ value U x + m * len U + d * len U := by
  have hy : InCap 0 (tick d n) (shift x m) := (hx.shift m).mono (by cash) (by cash)
  simpa only [upper, cut_shift, value_shift] using (value_mesh U hd hy).1

end

/-- Pointwise subband inequality to be transferred to rates. -/
lemma bias_mesh {L : Type*} [RankLat L] {x y : F L} {V R : L} {m b : ℝ}
    (hd : 0 ≤ d) (hm : 0 ≤ m) (hx : InCap 0 (tick d n - m) x) (hy : InCap 0 (tick d n) y)
    (h : value (V ⊓ R) x - value (V ⊓ R) y ≤ b * len R) :
    ∑ i ∈ range n, d * len (V ⊓ cut x (tick d i - m) ⊓ R) ≤
    (∑ i ∈ range n, d * len (V ⊓ cut y (tick d (i+1)) ⊓ R)) +
      m * len (V ⊓ R) + (b + 2*d) * len ((⊤ : L) ⊓ R) := by
  rw [top_inf_eq]
  simp_rw [inf_right_comm V (cut x _) R, inf_right_comm V (cut y _) R]
  have hx' := value_mesh_sub (V ⊓ R) hd hm hx
  have hy' := (value_mesh (V ⊓ R) hd hy).2
  unfold upper at hx' hy'
  cash only [hd, hx', hy', h, len_mono (inf_le_right : V ⊓ R ≤ R)]

end OAI.NumberTheory.BSD.C14.Compare

namespace OAI.NumberTheory.BSD.C14.Wire.Sharp

open BSD.C14.Compare
open Finset (range)
variable {C : Stage} [C.Full] {W : Wire C} {A : W.Antenna} {H : W.Fam}
  {f d : ℝ} {n : ℕ}

lemma sum_report (h : Sharp H A f) (V : A.obj.DCut) (hd : 0 ≤ d)
    (hf : len (H (tick d n)) = f) (hv : A.live H V (tick d n) = ⊥) :
    ∑ i ∈ range n, len (A.report H V (tick d i) (tick d (i+1)) d) = f + len V := by
  calc
    _ = ∑ i ∈ range n, ((len (H (tick d (i+1))) - len (H (tick d i))) +
          (len (A.live H V (tick d i)) - len (A.live H V (tick d (i+1))))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h.len_report V (tick_le hd i) (le_tick hd i) (tick_succ ..).symm,
        h.song.len_tail h.ok (tick_le hd i) (le_tick hd i) (tick_succ ..).symm]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => len (H (tick d i))),
          Finset.sum_range_sub' (fun i => len (A.live H V (tick d i))),
          tick_zero, hf, h.ok.len_zero le_rfl, hv, h.live_zero, DCut.len_bot, sub_zero, sub_zero]

end OAI.NumberTheory.BSD.C14.Wire.Sharp
