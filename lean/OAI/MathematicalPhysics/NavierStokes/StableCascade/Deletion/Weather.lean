module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deletion.EmissionInApertureCoordinates
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Forecast
import OAI.Analysis.AsymptoticField.KSet

/-!
# Visible weather

IV §CA.3. Compare the visible run and muted run. Only the near wind
in the aperture was turned off, and this portion of the mic drift,
divided by visibility, can be read out of the chosen signed run
with a small error. We keep both values and variations throughout.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.Deletion
open Analysis.AsymptoticField StableCascade ChronologicalExpansion RegularStages CascadeTransport
open CapsuleExposure SensingAperture Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

wvariable Width

open ClampProbe TwoRegionControl Filter Topology

/-! ## Visible frames

The mic spool on the visible frame, and also a muted version deleting
the aperture near wind. They will be compared through the chosen
signed spool; we first propagate the sharp bounds that way.
-/

section
variable {l : Leg} {x y : Dot (Air l).X}

lemma Shift.silence (h : Shift x y) (hy : y.r.l = 0) : Shift (silence l x) y := by
  refine ⟨?_, h.fee⟩
  rw [← silence_self hy]
  apply le_trans _ h.gap
  rw [Deletion.silence, Deletion.silence, Prod.mk_sub_mk, ← map_sub, ← map_sub]
  exact max_le_max (delete_le ..) (delete_le ..)

wvariable Express Fleet Gimbal FarApart

variable {k : Crew}

lemma temper_shift [Wet] [GimbalLaw] {r : rides l k}
    (h : Shift x y) (hx : Gate l x.val) (hx' : Tame l x k)
    (hy : Tempered r y) : Tempered r x :=
  ⟨hx, fun j => hx' r j gauge_pos mild_lt
    (dm_of_gap ((h.motor r hy.gate j).trans blur_le) (hy.mild j).bound)⟩

end

lemma winds_mute {k} (x : Dot (Spool k).X) (b) :
    winds (mute x) b = silence _ (winds x b) := by
  cases b <;> rfl

section
wvariable Running

section
omit [Running]
variable {m : Mode} {f g : Film}

lemma rx_pass (h : Valid m f) :
    cargo (rx f) true = f.pass.l.r.l :=
  (ship1_at.mp h.pass).mic.run

lemma rx_consign (h : Valid m f) :
    consign (rx f) = f.issue.l.r.l := by
  rw [consign, rx_pass h]
  exact (ship2_at.mp h.issue).mic.run

/-- Actual playback recovers the whole reading. -/
lemma receipt_link (h : Valid m f) (k : Valid m g) (p : g.packet = f.issue.l) :
    receipt (rx f) (pickup g) = balance g.dr g.micRead := by
  have ha : accept (rx f) (pickup g) = g.land.r.l := by
    rw [accept, rx_consign h, ← p]
    exact (ship0_at.mp k.land).mic.run
  rw [receipt, ha, ← k.micRead.run]
  rfl

end

wvariable SignChoice Visible

abbrev clearFrame (a : Shot space) := visible.frame a

wvariable VisibleLaw
variable (a : Shot space)

lemma clear_valid : Valid visible.mode (clearFrame a) :=
  VisibleLaw.platform.valid a

lemma clear_vis :
    (clearFrame a).vis = (cpowN (-Budget.vp 936), 0) :=
  Prod.ext (VisibleLaw.station.vis _) (by
    change (visible.tape _).head.vel.1.1 = 0
    rw [VisibleLaw.platform.good.head]
    rfl)

lemma clear_read :
    receipt (rx (clearFrame a)) (pickup (clearFrame a.next)) =
      balance (clearFrame a.next).dr (clearFrame a.next).micRead :=
  receipt_link (clear_valid a) (clear_valid _) (VisibleLaw.platform.link a)

omit [Running] [Width.Sized] [FarApart] [Palette] [SignChoice] [VisibleLaw] in
lemma clear_mute_read :
    receipt (mute (rx (clearFrame a))) (pickup (clearFrame a.next)) =
      balance (clearFrame a.next).dr (splice (clearFrame a) (clearFrame a.next)) :=
  rfl

wvariable SignedShots PanelLaw

/-- Shift estimate at any offered wire unaffected by the visibility refresh. -/
lemma shift_tap {A : VS} {t} (h : ∀ m, Offered m A t)
    (e : ∀ f, t (Visible.ticket.refresh f) = t f) :
    Shift (t (clearFrame a)) (t (chosenFrame a)) where
  gap := by
    rw [← e (chosenFrame a)]
    exact VisibleLaw.near a (h _)
  fee := by
    have k := SignedShots.platform chosenSign
    let r := (signed chosenSign).strike a
    have w := k.good.hit (h _) (injectRow r)
    change ‖(t ((signed chosenSign).reel (injectRow r))).vel‖ ≤ _
    rw [← w.vel]
    apply ((PanelLaw.tap (h _)).norm_push w.ok _).trans
    change _ * ‖injectRow r‖ ≤ _
    rw [norm_injectRow]
    have hv : ‖r‖ ≤ _ := k.norm a
    trop [hv]

lemma shift_rx : Shift (rx (clearFrame a)) (rx (chosenFrame a)) :=
  shift_tap a tap_rx (fun _ => rfl)

lemma shift_sky (b) : Shift (sky (clearFrame a) b) (sky (chosenFrame a) b) := by
  rw [← winds_rx, ← winds_rx]
  exact (shift_rx a).winds b

lemma shift_pickup : Shift (pickup (clearFrame a)) (pickup (chosenFrame a)) :=
  shift_tap a tap_pickup (fun _ => rfl)

wvariable SignedPlay

lemma shift_silence (b) :
    Shift (silence _ (sky (clearFrame a) b)) (sky (chosenFrame a) b) :=
  (shift_sky a b).silence (dry_lane (SignedPlay.sunny _ _ _))

lemma shift_mute : Shift (mute (rx (clearFrame a))) (rx (chosenFrame a)) :=
  without_expected_type
    (shift_silence a false).pair ((shift_silence a true).pair (shift_rx a).r.r)

wvariable Seasons GimbalLaw

/-- Visible and muted spool: recover sharp bay bounds using the signed ones. -/
lemma clear_packed [Prints] :
    Packed mic_side (rx (clearFrame a)) ∧ Packed mic_side (mute (rx (clearFrame a))) := by
  have h := clear_valid a
  have k := SignedPlay.packed chosenSign a
  have p : dm gauge (clearFrame a).mintMic ≤ Q 1 :=
    dm_of_gap ((shift_rx a).r.r.near.trans (by trop [])) k.price
  suffices ∀ b, Tempered (rides_hop mic_side b) (winds (rx (clearFrame a)) b) ∧
      Tempered (rides_hop mic_side b) (winds (mute (rx (clearFrame a))) b) from
    ⟨⟨fun b => (this b).1, Prints.mic h, p⟩, ⟨fun b => (this b).2, Prints.mic h, p⟩⟩
  intro b
  have w := Seasons.issued h (hop b)
  have y := k.air b
  rw [winds_rx] at y
  rw [winds_mute, winds_rx]
  exact ⟨temper_shift (shift_sky a b) w.gate (w.tame (.inl (by decide))) y,
    temper_shift (shift_silence a b) w.gate_deleted (w.tame_deleted (.inl (by decide))) y⟩

wvariable Bid CapsuleExposure.Regular

lemma clear_welcome : Welcoming (pickup (clearFrame a)) where
  air := by
    have h := Seasons.issued (clear_valid a) .arrive
    exact temper_shift (shift_pickup a).l h.gate (h.tame (.inl (by decide)))
      (SignedPlay.welcome _ _).air
  disc := (shift_pickup a).r.capped (disc_safe (clear_valid a)) (SignedPlay.welcome _ _).disc

end

section
wvariable Width.Poly Width.Sized FarApart

lemma count_ok [Width.Narrow] : CountOK ca := by
  have h : ‖count ca‖ ≤ Real.exp (Expo.visc * 0.00001) :=
    (represents_count ca).norm_le_exp_iff.mpr (Width.Narrow.y.mono (holds_of_all norm_cols_le))
  exact h.trans (by trop [])

end

omit [Params] [Width] in
lemma lane_bound {ι : RepresentativeSequence Type} [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    {E : RepresentativeSequence Type} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {x y z : Dot (ColArray ι E)} {u : 𝓡} {B}
    (h : ∀ i, ‖dget x i - (dget y i + u • dget z i)‖ ≤ B) :
    ‖x - (y + u • z)‖ ≤ B := by
  rw [Prod.norm_def, max_le_iff, ColArray.norm_le_iff, ColArray.norm_le_iff]
  constructor <;> intro i
  · rw [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, cget_sub, cget_add, cget_smul]
    exact le_of_max_le_left (h i)
  · rw [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, cget_sub, cget_add, cget_smul]
    exact le_of_max_le_right (h i)

/-! ## Power stability -/

section
wvariable FarApart

omit [Width] in
private lemma power_calc {m n r v c : 𝓡} (hm : ‖m - 1‖ ≤ dust) (hn : ‖n‖ ≤ dust)
    (hr : ‖r‖ ≤ dust) (hv : ‖v - c‖ ≤ dust) (hc : ‖c‖ ≤ Q 1) :
    ‖((1 + r) / m ^ 2, v / m ^ 2 - 2 * (1 + r) * n / m ^ 3) - (1, c)‖ ≤ Q 1 * dust := by
  have ht := um_eq_one (hm.trans_lt (by trop []))
  have hm0 := norm_pos_iff.mp (one_pos.trans_eq ht.symm)
  have hd : ‖1 - m ^ 2‖ ≤ dust := by
    rw [show 1 - m ^ 2 = -((m + 1) * (m - 1)) by ring]
    trop [hm, ht]
  rw [Prod.mk_sub_mk, Prod.norm_def]
  dsimp only
  rw [show (1 + r) / m ^ 2 - 1 = ((1 - m ^ 2) + r) / m ^ 2 by field_simp; ring,
      sub_right_comm _ _ c,
      show v / m ^ 2 - c = ((v - c) + c * (1 - m ^ 2)) / m ^ 2 by field_simp; ring]
  trop [hd, hc, hr, hv, hn, ht]

/-- Where the signed frame has the level condition with clock variation `c`,
the visible power multiplier is correspondingly close to `(1,c)`. -/
lemma Shift.power {g : Leg} {x y : Dot (CascadeTransport.Air g).X} {t} {c}
    (h : Shift x y) (hy : SightingLevel y t c) (ha : t ∈ g.active) (hc : ‖c‖ ≤ Q 1) :
    ‖CascadeTransport.power x t - (1, c)‖ ≤ Q 1 * dust := by
  have e := h.l.run ((steam_reg g).mono stipend_one) trivial
  have w {u v : Steam.X} (hu : ‖u - v‖ ≤ dust) :
      ‖(vapor u t).1 - (vapor v t).1‖ ≤ dust ∧
      ‖(vapor u t).2.1.2.1 - (vapor v t).2.1.2.1‖ ≤ dust := by
    have z : ‖vapor u t - vapor v t‖ ≤ dust := by
      rw [← vapor_sub]; exact (vapor_norm ..).trans hu
    simp only [Prod.norm_def, max_le_iff] at z
    exact ⟨z.1, z.2.1.2.1⟩
  obtain ⟨p, q⟩ := w (le_of_max_le_left e)
  obtain ⟨r, s⟩ := w (le_of_max_le_right e)
  have k : (vapor ((steam g).run y.l).vel t).2.1.2.1 = 0 :=
    congrArg (fun z => z.2.1) hy.level.1
  rw [hy.rate0, sub_zero] at p
  rw [hy.pose] at q
  rw [hy.rate] at r
  rw [k, sub_zero] at s
  simp only [CascadeTransport.power, ite_eq_left ha]
  exact power_calc q s p r hc
end

/-! ## Gust readouts -/

section
omit [Width] [Params]
variable (x y : Dot (Col ParabolicEvolution.Lane)) (u : AsymptoticVector3) (t : Hyper ℝ)

lemma blast_le : ‖blast x u t‖ ≤ ‖x‖ :=
  max_le_max ((MCad.norm_apply_le ..).trans (gust_le ..))
    ((MCad.norm_apply_le ..).trans (gust_le ..))

lemma blast_eq : blast x u t = (peek (slice x t).1 u, peek (slice x t).2 u) := by
  simp only [blast, gust_apply]
  rfl

lemma blast_mix {z : Dot (Col ParabolicEvolution.Lane)} {c : Dot 𝓡}
    (h : slice x t = slice y t + dscale c (slice z t)) :
    blast x u t = blast y u t + dscale c (blast z u t) := by
  rw [blast_eq, blast_eq, blast_eq, h]
  simp only [dscale, Prod.fst_add, Prod.snd_add, peek_add, peek_smul]
  rfl

lemma covar_eq {v w : Dot CascadeTransport.Motor} (h : v.r = w.r) (s t : 𝓡) :
    (flue v).covar s t = (flue w).covar s t := by
  have m {x y : CascadeTransport.Motor} (he : x.2 = y.2) :
    CascadeTransport.matrix x = CascadeTransport.matrix y :=
    MCad.ext fun t => by rw [matrix_apply, matrix_apply, he]
  rw [flue_covar, flue_covar,
    @m v.1 w.1 (congrArg Dot.val h), @m v.2 w.2 (congrArg Dot.vel h)]
end

variable {b : Bool} {t : Hyper ℝ}
local notation "iRide" => rides_hop mic_side b

section
omit [Params]
variable (x y : Dot (CascadeTransport.Near (route (hop b))).X)
  (i : Ultra (Idx .mic)) (u : AsymptoticVector3) (t : Hyper ℝ)

lemma spray_le : ‖sprayAt x i u t‖ ≤ ‖x‖ :=
  (blast_le ..).trans (norm_dget ..)

lemma spray_sub : sprayAt (x - y) i u t = sprayAt x i u t - sprayAt y i u t := by
  simp only [sprayAt, blast, dget_sub, Prod.fst_sub, Prod.snd_sub,
    gust_sub, MCad.sub_apply, Prod.mk_sub_mk]

lemma spray_smul (c : 𝓡) : sprayAt (c • x) i u t = c • sprayAt x i u t := by
  have h (j) : dget (c • x) j = c • dget x j :=
    Prod.ext (cget_smul ..) (cget_smul ..)
  simp only [sprayAt, blast, h, Prod.smul_fst, Prod.smul_snd, gust_apply, map_smul,
    MCad.smul_apply, peek_smul, Prod.smul_mk]
end

lemma spray_mute (x : Dot (CascadeTransport.Air (hop b)).X) i u :
    sprayAt (silence _ x).r.l i u t =
      if t ∈ Ico openAt shutAt then 0 else sprayAt x.r.l i u t := by
  let j := uport iRide i
  unfold sprayAt blast
  simp only [gust_apply]
  change (peek (Breeze.trace (cget (delete _ x.1).2.1 j) t) u,
    peek (Breeze.trace (cget (delete _ x.2).2.1 j) t) u) = _
  rw [delete_trace, delete_trace]
  split
  · rw [peek_zero]; rfl
  · rfl

/-- Two motors whose difference is switched on over the aperture,
given by emissions with visibility multiplier. -/
structure Notch (x y : Dot CascadeTransport.Motor) (d : Hyper ℝ → Flame) : Prop where
  diffusion : x.r = y.r
  point t u : blast x.l u t - blast y.l u t =
    if t ∈ Ico openAt shutAt then visibility • d t u else 0

section
wvariable TorqueLaw

/-- Torque law → exact drift difference upstairs. -/
lemma motor_notch {x : Dot (CascadeTransport.Air (hop b)).X} {s}
    (hg : Gate (hop b) x.val) (hd : Gate (hop b) (silence _ x).val)
    (hs : x.r.l = visibility • s) (i) :
    Notch (motor iRide x i) (motor iRide (silence _ x) i)
      (fun t u => dscale (CascadeTransport.power x t) (sprayAt s i u t)) := by
  have h := TorqueLaw.torque (hop b)
  obtain ⟨a, m⟩ := h.near (x := x) hg (uport iRide i)
  obtain ⟨c, n⟩ := h.near (x := silence _ x) hd (uport iRide i)
  refine ⟨a.trans c.symm, fun t u => ?_⟩
  refine (congrArg₂ (· - ·) (blast_mix _ _ u t (m t)) (blast_mix _ _ u t (n t))).trans ?_
  rw [show dry (silence _ x) = dry x from rfl, add_sub_add_left_eq_sub]
  change dscale _ (sprayAt x.r.l i u t) -
    (dscale (CascadeTransport.power x t) (sprayAt (silence _ x).r.l i u t)) = _
  rw [spray_mute, hs, spray_smul]
  split
  · rw [dscale_zero, sub_zero, dscale_smul]
  · exact sub_self _
end

/-! ## Primitive estimates through endpoints -/

section
omit [Width]

variable {x y : Dot CascadeTransport.Motor} {d : Hyper ℝ → Flame}

lemma drift_limit {s t : Hyper ℝ} {u} {z : Dot AsymptoticVector3} {B}
    (hs : s.Moderate) (ht : t.Moderate)
    (h : ∀ v ∈ uIoo s t, dm gauge (blast x.l u v - blast y.l u v - z) ≤ B) :
    dm gauge ((flue x).drift s.col t.col u - (flue y).drift s.col t.col u -
      (t.col - s.col) • z) ≤ B * ‖t.col - s.col‖ := by
  obtain ⟨a, c⟩ := z
  rw [flue_drift, flue_drift, Prod.smul_mk, ← MCad.ii_const, ← MCad.ii_const,
    Prod.mk_sub_mk, Prod.mk_sub_mk, ← map_sub, ← map_sub, ← map_sub, ← map_sub]
  refine dm_ii_le hs ht gauge_pos ?_ left_mem_uIcc right_mem_uIcc
  intro v hv
  simp only [MCad.sub_apply, MCad.const_apply]
  exact h v hv

namespace Notch
variable (h : Notch x y d)
include h

lemma off {s t : 𝓡} {a c : Hyper ℝ} (ha : a.ProjectsTo s) (hc : c.ProjectsTo t)
    (k : ∀ v ∈ uIoo a c, v ∉ Ico openAt shutAt) (u : AsymptoticVector3) :
    (flue x).drift s t u = (flue y).drift s t u := by
  have g := drift_limit (x := x) (y := y) (u := u) (z := 0) (B := 0) ha.moderate hc.moderate
    (fun v hv => by rw [h.point, ite_eq_right (k _ hv), sub_zero, dm_zero])
  simpa only [zero_mul, smul_zero, sub_zero, dm_le_zero_iff gauge_pos, sub_eq_zero,
    ha.col, hc.col] using g

lemma left : Coincide (flue x) (flue y) (Icc board tApproach) where
  covar _ _ _ _ := covar_eq h.diffusion ..
  drift s hs t ht u _ := by
    obtain ⟨a, ha⟩ := Hyper.exists_projectsTo s
    obtain ⟨c, hc⟩ := Hyper.exists_projectsTo t
    rw [← min_eq_left hs.2, ← min_eq_left ht.2]
    exact h.off (ha.min openAt_rep) (hc.min openAt_rep) (fun _ hv he =>
      (hv.2.trans_le (max_le (min_le_right ..) (min_le_right ..))).not_ge he.1) u

lemma right : Coincide (flue x) (flue y) (Icc tPack 1) where
  covar _ _ _ _ := covar_eq h.diffusion ..
  drift s hs t ht u _ := by
    obtain ⟨a, ha⟩ := Hyper.exists_projectsTo s
    obtain ⟨c, hc⟩ := Hyper.exists_projectsTo t
    rw [← max_eq_left hs.1, ← max_eq_left ht.1]
    exact h.off (ha.max shutAt_rep) (hc.max shutAt_rep) (fun _ hv he =>
      he.2.not_ge ((le_min (le_max_right ..) (le_max_right ..)).trans hv.1.le)) u

end Notch

/-- Two times strictly increasing downstairs, both in one hop and in the aperture:
lift so the open interval between sees exactly this hop with notch active
(even if one or both times sit at a boundary downstairs). -/
lemma dates_lift {s t : 𝓡} (hs : s ∈ times) (ht : t ∈ times) (hl : s ∈ leg b) (hr : t ∈ leg b)
    (hst : s < t) :
    ∃ a c, Aperture (hop b) a ∧ Aperture (hop b) c ∧ a.col = s ∧ c.col = t ∧
      uIoo a c ⊆ Ico openAt shutAt := by
  rw [← hop_leg, ← image_full] at hl hr
  obtain ⟨p, hp, rfl⟩ := hl
  obtain ⟨q, hq, rfl⟩ := hr
  have ha := (Leg.full_mod hp).represents.max openAt_rep
  have hc := (Leg.full_mod hq).represents.min shutAt_rep
  rw [max_eq_left hs.1] at ha
  rw [min_eq_left ht.2] at hc
  have e := (ha.lt hc hst).le
  have l := hp.1.trans (le_max_left p openAt)
  have r := (min_le_left q shutAt).trans hq.2
  refine ⟨_, _, ⟨⟨l, e.trans r⟩, ha.col.symm ▸ hs⟩,
    ⟨⟨l.trans e, r⟩, hc.col.symm ▸ ht⟩, ha.col, hc.col, ?_⟩
  rw [uIoo_of_le e]
  exact fun _ hv => ⟨(le_max_right ..).trans hv.1.le, hv.2.trans_le (min_le_right ..)⟩

/-- Uniform-in-space time continuity. -/
lemma smoke_pause {V : 𝓡 → Flame} (hv : Smoke V times) :
    ∃ δ > 0, ∀ s ∈ times, ∀ t ∈ times, ‖t - s‖ < δ →
      ∀ u ∈ tight, ‖V t u - V s u‖ ≤ blur := by
  obtain ⟨K, hk, h, r⟩ := exists_kSet_between_balls (0 : AsymptoticVector3)
    (wickRadius_mono (show 0.25 < 0.30 by norm_num))
  have m : K ⊆ ChronologicalExpansion.buffer := fun _ hx => mem_ball_zero_iff.mp (r hx)
  obtain ⟨δ, hd, w⟩ := hv.ni.kuniform (kSet_Icc.prod hk)
    (prod_mono Subset.rfl m) blur_pos
  refine ⟨δ, hd, fun s hs t ht he u hu => ?_⟩
  rw [← dist_eq_norm]
  exact (w (s, u) ⟨hs, h (mem_closedBall_zero_iff.mpr hu)⟩ (t, u)
    ⟨ht, tight_subset_buffer hu⟩ (by simpa [Prod.dist_eq, dist_eq_norm] using he)).le

variable [FarApart]

/-- Local drift difference, to first order in time and up to tolerance. -/
lemma notch_cameo {X Y : Bool → Dot CascadeTransport.Motor} {D : Bool → Hyper ℝ → Flame}
    (h : ∀ b, Notch (X b) (Y b) (D b))
    {V : 𝓡 → Flame} (hv : Smoke V times)
    (he : ∀ b, ∀ t ∈ (hop b).active, t.col ∈ times → Price gauge (D b t - V t.col) blur) :
    Cameo (flue ∘ X) (flue ∘ Y) V := by
  obtain ⟨δ, hd, w⟩ := smoke_pause hv
  intro b s hs hl
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hd)] with t hst small ht hr
  refine ⟨covar_eq (h b).diffusion _ _, fun u hu => ?_⟩
  obtain ⟨p, q, hp, hq, rfl, rfl, k⟩ := dates_lift hs ht hl hr hst
  rw [Metric.mem_ball, dist_eq_norm] at small
  rw [mul_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply]
  apply (drift_limit (Leg.full_mod hp.full) (Leg.full_mod hq.full)
    (B := ‖visibility‖ * blur) ?_).trans
  · rw [mul_comm _ ‖_ - _‖, ← mul_assoc, ← norm_mul]
    exact le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) blur_pos.le) (by trop [])
  · intro v hv'
    rw [(h b).point, ite_eq_left (k hv'), ← smul_sub, dm_smul]
    obtain ⟨a, m, n⟩ := hp.inside hq hv'
    rw [← sub_add_sub_cancel _ (V v.col u)]
    exact mul_le_mul_of_nonneg_left (dm_add_le (he b v a m u hu)
      ((dm_gauge_le _).trans (w _ hs _ m (n.trans_lt small) u hu))) (norm_nonneg _)

end

/-! ## Film notch and stability -/

section
wvariable FarApart

/-- Stability of the power-times-sprayed-field forcing (`Notch` source). -/
lemma spray_near {x y : Dot (CascadeTransport.Air (hop b)).X}
    {v w : Dot (CascadeTransport.Near (route (hop b))).X}
    {c} (h : Shift x y) (hy : SightingLevel y t c) (ha : t ∈ (hop b).active) (hc : ‖c‖ ≤ Q 1)
    (g : Shift v w) (hw : ‖w.val‖ ≤ stageFee) (i) (u) :
    dm gauge (dscale (CascadeTransport.power x t) (sprayAt v i u t) -
      dscale (1, c) (sprayAt w i u t)) ≤ blur := by
  have p := (dm_gauge_le _).trans (h.power hy ha hc)
  have q : ‖((1 : 𝓡), c)‖ ≤ stipend :=
    max_le (norm_one.le.trans stipend_one) (hc.trans (by trop []))
  have m : ‖w‖ ≤ stipend := max_le (hw.trans (by trop [])) g.fee
  have k := (dm_gauge_le _).trans ((spray_le w i u t).trans m)
  refine dscale_shift ((dm_gauge_le _).trans q) k p ?_
  rw [← spray_sub]
  exact (dm_gauge_le _).trans ((spray_le ..).trans (g.gap.trans ε_le))

end

wvariable Running

lemma sprite_offered (b) (m : Mode) : Offered m _ (sprite · b) := by
  cases b
  · exact (Running.offers m).splash1.l.l.l
  · exact (Running.offers m).splash2.l.l.l

section
omit [Running]
variable {m : Mode} {f : Film} (h : Valid m f)
include h

lemma sprite_le (b) : ‖(sprite f b).val‖ ≤ stageFee := by
  cases b
  · have k : max ‖f.vis.val‖ ‖f.splash1.val‖ ≤ stageFee := h.wet1.ok
    exact le_of_max_le_left (le_of_max_le_left (le_of_max_le_left (le_of_max_le_right k)))
  · have k : max ‖f.vis.val‖ ‖f.splash2.val‖ ≤ stageFee := h.wet2.ok
    exact le_of_max_le_left (le_of_max_le_left (le_of_max_le_left (le_of_max_le_right k)))

lemma sprite_in (b) : (sky f b).r.l = dscale f.vis (sprite f b) := by
  cases b
  · change f.tides.r.l.l.l = _
    rw [← h.feedback, Film.sendTides, scaleVis_at h.wet1]
    rfl
  · change f.tides.r.r.l.l = _
    rw [← h.feedback, Film.sendTides, scaleVis_at h.wet2]
    rfl
end

wvariable VisibleLaw TorqueLaw Seasons

variable (a : Shot space)

/-- The extra mic forcing (modulo visibility) while the aperture is open. -/
def effusion (i : Ultra (Idx .mic)) (b : Bool) (t : Hyper ℝ) : Flame :=
  fun u => dscale (CascadeTransport.power (sky (clearFrame a) b) t)
    (sprayAt (sprite (clearFrame a) b) i u t)

lemma notch (i) (b : Bool) :
    Notch (motor (rides_hop mic_side b) (winds (rx (clearFrame a)) b) i)
      (motor (rides_hop mic_side b) (winds (mute (rx (clearFrame a))) b) i)
      (effusion a i b) := by
  have h := Seasons.issued (clear_valid a) (hop b)
  rw [winds_mute, winds_rx]
  apply motor_notch h.gate h.gate_deleted
  rw [sprite_in (clear_valid a), clear_vis, cpowN_neg]
  exact Prod.ext rfl (by simp [dscale, Dot.vel])

def clearFuel (a : Shot space) (i) := fuels mic_side (rx (clearFrame a)) i
def muteFuel (a : Shot space) (i) := fuels mic_side (mute (rx (clearFrame a))) i

lemma shoulders (i) : Shoulders (clearFuel a i) (muteFuel a i) :=
  ⟨(notch a i false).left, (notch a i true).right⟩

wvariable SignedPlay SignedShots PanelLaw GimbalLaw Adapter Legacy
open PacketTravel
wvariable Layout.Sound MemoryGeometry.Roster.Sound Census Secure DirectOk PodLaw
wvariable Wet.SnapLaw Wet.Price Exhibitor
wvariable PaletteLaw

/-- Take `signedWind` for the first-order drift difference (modulo visibility).
We can because it's exactly the signed exchange, and the actual forcing divided
by visibility is close to that. -/
lemma cameo [KernelTheory] (l) (hl : Display (plusRef.frame a) l) (i) :
    Cameo (clearFuel a i) (muteFuel a i) (signedWind a l i) := by
  refine notch_cameo (notch a i) ((sample_ok _ _).wind caps hl.valid i).smoke ?_
  intro b t ha ht u hu
  rw [Pi.sub_apply, ← signed_exchange hl ha ht hu]
  exact spray_near (shift_sky a b) (signed_level chosenSign hl ht ha) ha
    (hl.valid.norm_clock _ ht)
    (shift_tap a (sprite_offered b) (by cases b <;> exact fun _ => rfl))
    (sprite_le (signed_valid _ _) b) i u

/-! ## Visible comparison -/

wvariable Macrame Width.Narrow Prints Bid CapsuleExposure.Regular

/-- Visible mic balance = muted mic balance plus visibility times signed response,
to high precision. Apply the abstract estimate for two close variants of a cast
(`trace`), using readiness, shift, shoulders and finally `cameo`. -/
lemma engraved [KernelTheory] : Engraved where
  error a := by
    obtain ⟨l, hl⟩ := Exhibitor.showings a
    dsimp only
    rw [← clear_read a, ← clear_mute_read a]
    apply lane_bound
    intro i
    have p := SignedPlay.packed chosenSign a
    have q := SignedPlay.welcome chosenSign a.next
    obtain ⟨r, d⟩ := clear_packed a
    have w := clear_welcome a.next
    rw [receipt_lane r w, receipt_lane d w]
    exact (Macrame.impression a hl).trace caps hl.valid count_ok chosenSign
      (sample_ok _ _) (sample_rx _ _) (sample_tx _ _) i
      (ready_receive r w i) (ready_receive d w i)
      ⟨shoulders a i, by
        calc
          _ = publish (parcel (rx (clearFrame a)) i) := rfl
          _ = _ := rfl, rfl⟩
      (close_receive (shift_rx a) (shift_pickup _) r p w q i)
      (close_receive (shift_mute a) (shift_pickup _) d p w q i)
      (cameo a l hl i)

end StableCascade.Deletion

namespace StableCascade.Deletion

open Analysis.AsymptoticField RegularStages CascadeTransport CapsuleExposure PacketTravel
open ChronologicalExpansion ClampProbe SensingAperture

theorem print_engraved [Adapter]
    [KernelTheory] :
    WStep (Macrame Running PaletteLaw SignedShots Exhibitor SignedPlay
      Seasons GimbalLaw TorqueLaw Prints Bid Legacy Layout.Sound
      VisibleLaw PanelLaw
      MemoryGeometry.Roster.Sound Census Secure DirectOk PodLaw
      CapsuleExposure.Regular Wet.SnapLaw Wet.Price Width.Narrow) (: Engraved) := by
  apply Filter.Eventually.of_forall
  intros
  exact engraved

end StableCascade.Deletion

end

end OAI.MathematicalPhysics.NavierStokes
