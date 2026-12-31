module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Studio

/-!
# Overlap and the mean residual

Propagation of matching:

1. At a new tick, cut relations force transmission through the
   **whole** join (even outside the gate). Indeed each point
   connects back to a cut, and the two sides satisfy a common
   equation (fast or optical, respectively for propagating amplitudes
   or phase); their difference solves homogeneous transport along
   this segment. We argue phase and
   amplitude independently; in both cases lower matching is needed.
2. Pointwise matching here implies agreement in jets, so we can
   go on to the next tick. Induct over ticks.
3. In any `Tunic` (nodes open) we have panel jet matching on
   joins through all lower ticks. Hence, even at this tick,
   the macro force agrees between the charts (use at mean).
   Off the band use silence instead of phase matching.

This argument lets the exported matching laws (`Sync`) stay local:
just values on gates (for phase just where also on the phase band).

Also, for use in the recurrence:

* Estimates of values on cuts.
* Change in the mean residual when adding a macro correction.
* Passing to the sounding and lighting conditions of `Studio`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
@[expose] public section
noncomputable section

open Veil ER Set Rows Job.Venue
open Corner hiding Pt

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue} {i : j.Id}

open World
variable {s : Track j} {z : Tick} {t : Tone} {w d : ℋ (World j)}

namespace World

open Focus.Panel
variable {pin : Bool} {w : World j} {n : ℤ} {x : Pt} {B : Branch}

/-! ### Cuts, joins and sync

See `Paths` for the geometry: cuts (working width) in gate, on-band gate
contained in join. -/

lemma AmpSync.echoed (h : AmpSync v w t) (hx : j.echo n x ∈ v.gate i n) :
    (w.ep n).a t x = (w.cp v i n).a t x := by
  funext l
  rw [ep_a, ← echo_lab_amp]
  exact h i n l hx

lemma AmpSync.cut (hs : Scene v) (h : AmpSync v w t) (B : Branch) :
    Tag.Along (w.epA v t B) (w.cpA v t B) :=
  fun _ n _ hx => h.echoed (hs.cut_gate (labels_mono hs.gain hx) B n)

namespace Chart

variable (h : Chart v pin w z)
include h

lemma phase_cut (ht : t.tick ≤ z) (hk : t.k = 0) (he : PhaseSync v w t) (B : Branch) :
    Tag.Along (w.epΦ v t B) (w.cpΦ v t B) := by
  intro i n y hy
  have hs := h.scene
  have hx := hs.cut_join hy B
  have g := he i n ⟨hs.cut_gate (labels_mono hs.gain hy) B n, hs.from_band hx.2 n⟩
  rw [coef_phase, echo_lab_phase, h.phase hx.1 ht, ite_eq_left hk, ite_eq_left hk] at g
  exact Complex.ofReal_injective g

lemma join_phase_sync (ht : t.tick ≤ z)
    (he : t.k = 0 → ∀ i n, EqOn ((w.ep n).φ t) ((w.cp v i n).φ t) (v.join i)) :
    PhaseSync v w t := by
  intro i n x hx
  have hy := h.scene.gate_join hx.1 hx.2
  rw [← j.echo_echo_neg n x, coef_phase, echo_lab_phase, h.phase hy.1 ht]
  split
  · exact congrArg Complex.ofReal (he ‹_› i n hy)
  · rfl

lemma join_amp_sync (ht : t.tick ≤ z)
    (he : ∀ i n, EqOn ((w.ep n).a t) ((w.cp v i n).a t) (v.join i)) :
    AmpSync v w t := by
  intro i n l x hx
  have hy := h.scene.gate_overlap hx
  rw [← j.echo_echo_neg n x, echo_lab_amp]
  by_cases hu : j.echo (-n) x ∈ j.tubes (2*j.w)
  · exact congrFun (he i n (h.scene.overlap_join hy hu)) l
  exact congrFun ((h.dark.ep_off h.scene hy.2 hu n t).trans
    (h.silent hy.1 (fun g => hu (Job.tube_tubes g.2)) ht).symm).val l

end Chart

/-- Agreement of pencil inputs through all lower ticks at the joins. -/
def Joined (v : j.Venue) (w : World j) (z : Tick) : Prop :=
  ∀ (t : Tone), t.tick < z → ∀ i n, ∀ x ∈ v.join i, (w.ep n).jet x t = (w.cp v i n).jet x t

omit [c.Ready] in
lemma Joined.below (h : Joined v w z) (hz : z ≠ 0) (hx : x ∈ v.join i) :
    Below (w.ep n) (w.cp v i n) x z :=
  ⟨hz, fun t ht => h t ht i n x hx⟩

namespace Chart
section

variable (h : Chart v pin w t.tick) (hj : Joined v w t.tick)
include h hj

/-- At mean: phase matching (all derivatives) propagated from cut values. -/
lemma phase_meet (hk : t.k = 0) (he : Eik v w t)
    (hc : ∀ B, Tag.Along (w.epΦ v t B) (w.cpΦ v t B))
    (hx : x ∈ v.join i) :
    Match x ((w.ep n).φ t) ((w.cp v i n).φ t) := by
  by_cases hz : t.tick = 0
  · obtain rfl : t = 0 := Tone.tick_eq_zero.mp hz
    exact ((h.sight h.scene n hx.2 0).phase.trans (h.view (join_beamlet hx)).phase.symm)
  refine Match.boundary ((h.sight h.scene n hx.2 _).φ _ le_rfl)
    ((h.view (join_beamlet hx)).φ _ le_rfl) (h.scene.join_dense hx) ?_
  suffices EqOn ((w.ep n).φ t - (w.cp v i n).φ t) 0 (v.join i) from
    fun _ hy => sub_eq_zero.mp (this hy)
  refine h.scene.join_phase ?_ (fun B _ hy => sub_eq_zero.mpr (hc B i n hy))
  intro y hy
  have e := h.sight h.scene n hy.2 t.tick
  have p := h.view (n := n) (join_beamlet hy)
  refine ⟨CAt.lower ((e.φ _ le_rfl).sub (p.φ _ le_rfl)) le_top, ?_⟩
  have g := e.optic p.toSmooth (hj.below hz hy) hk
  rw [(h.eik_band h.scene).mp he _ _ _ hy.2,
    h.eye i n _ le_rfl (beamlet_mono h.scene.gain (join_beamlet hy)),
    (h.match_g (join_overlap hy) le_rfl).val, sub_self, Sight.drive_zero] at g
  simpa using g.symm

omit [c.Ready] hj in
lemma ep_a_mean (hk : t.k = 0) : (w.ep n).a t x = 0 :=
  funext fun l => congrFun (h.neat.mean l _ hk) _

/-- Likewise for amplitude (any harmonic). -/
lemma amp_meet (he : t.k ≠ 0 → Wave v w t)
    (hc : ∀ B, Tag.Along (w.epA v t B) (w.cpA v t B))
    (hx : x ∈ v.join i) :
    Match x ((w.ep n).a t) ((w.cp v i n).a t) := by
  refine Match.boundary ((h.sight h.scene n hx.2 _).a _ le_rfl)
    ((h.view (join_beamlet hx)).a _ le_rfl) (h.scene.join_dense hx) ?_
  by_cases hk : t.k = 0
  · exact fun _ hy => (h.ep_a_mean hk).trans (h.amp_mean hy.1 le_rfl hk).symm
  suffices EqOn ((w.ep n).a t - (w.cp v i n).a t) 0 (v.join i) from
    fun _ hy => sub_eq_zero.mp (this hy)
  refine h.scene.join_amp ?_ (fun B _ hy => sub_eq_zero.mpr (hc B i n hy))
  intro y hy
  have e := h.sight h.scene n hy.2 t.tick
  have p := h.view (n := n) (join_beamlet hy)
  refine ⟨CAt.lower ((e.a _ le_rfl).sub (p.a _ le_rfl)) le_top, ?_⟩
  have hz : t.tick ≠ 0 := fun hz => hk (congrArg Tone.k (Tone.tick_eq_zero.mp hz))
  have g := e.fast p.toSmooth (hj.below hz hy) hk
  rw [h.wave_band h.scene (he hk) n hy.2.1, h.fastNode i n _ le_rfl hk hy.1] at g
  rw [Pi.zero_apply, sub_self] at g
  exact (smul_eq_zero.mp g.symm).resolve_left (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk))

lemma meet (he : Eik v w t) (hw : Wave v w t) (hs : Sync v w t) (hx : x ∈ v.join i) :
    (w.ep n).jet x t = (w.cp v i n).jet x t :=
  jet_congr (fun _ => h.match_g (join_overlap hx) le_rfl) (fun _ => rfl)
    (fun hk => h.phase_meet hj hk he (h.phase_cut le_rfl hk hs.2) hx)
    (fun _ => h.amp_meet hj (fun _ => hw) (hs.1.cut h.scene) hx)

/-- Same mean residual on the **whole overlap**, even with no
sync or cut hypothesis at this tick. -/
lemma force_meet (hz : t.tick ≠ 0) (hk : t.k = 0) :
    EqOn (w.extPanel.force j t ∘ j.echo n) ((w.cp v i n).force j t) (v.overlap i) := by
  intro x hx
  rw [Function.comp_apply, ← ep_force _ h.scene.ground]
  apply force_eq
  by_cases hm : x ∈ j.tubes (2*j.w)
  · have hp := h.deck (n := n) hx.1
    have he := h.toShape.deck h.scene n hx.2 t.tick
    exact (he.simple hp.toSmooth (hj.below hz (h.scene.overlap_join hx hm))).mean_same hk
      (h.match_g hx le_rfl) rfl
  exact silent_local (fun _ _ _ => h.dark.ep_off h.scene hx.2 hm _ _)
    (fun _ hi _ => h.silent hx.1 (fun g => hm (Job.tube_tubes g.2)) hi)
    (fun _ hi _ => h.match_g hx hi) (fun _ _ _ => rfl)

end

/-- From solves through lower ticks, jet matching there. -/
lemma joined (h : Chart v pin w z)
    (hl : ∀ t : Tone, t.tick < z → Eik v w t ∧ Wave v w t ∧ Sync v w t) :
    Joined v w z := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro t ht i n x hx
    have g := h.mono ht.le
    exact g.meet (ih _ ht g (fun _ hu => hl _ (hu.trans ht)))
      (hl t ht).1 (hl t ht).2.1 (hl t ht).2.2 hx

omit [c.Ready] in
lemma gap_iff (v : j.Venue) (w : World j) (t : Tone) (B : Branch) :
    Tag.Along (w.gap v t B) 0 ↔ Tag.Along (w.epΦ v t B) (w.cpΦ v t B) :=
  ⟨fun h i n _ hx => sub_eq_zero.mp (h i n hx), fun h i n _ hx => sub_eq_zero.mpr (h i n hx)⟩

lemma phase_sync (h : Chart v pin w t.tick) (hj : Joined v w t.tick)
    (he : Eik v w t) (hc : t.k = 0 → ∀ B, Tag.Along (w.gap v t B) 0) :
    PhaseSync v w t :=
  h.join_phase_sync le_rfl fun hk _ _ _ hx =>
    (h.phase_meet hj hk he (fun B => (gap_iff ..).mp (hc hk B)) hx).val

lemma amp_full_cut (h : Chart v pin w t.tick)
    (hc : ∀ u : Tone, u.tick = t.tick → 0 < u.k → Tag.Along (w.epA v u B) (w.cpA v u B)) :
    Tag.Along (w.epA v t B) (w.cpA v t B) := by
  intro i n x hx
  change (w.ep n).a t (v.cutPt i B x) = (w.cp v i n).a t (v.cutPt i B x)
  have hy := h.scene.cut_join hx B
  rcases lt_trichotomy t.k 0 with hk | hk | hk
  · apply star_injective
    rw [← Pi.star_apply, ← ((h.sight h.scene n hy.2 _).real t le_rfl hk.ne).val,
      ← h.amp_opp hy.1 le_rfl]
    exact hc t.opp (by simp) (by simpa using hk) i n hx
  · rw [h.ep_a_mean hk, h.amp_mean hy.1 le_rfl hk]
  · exact hc t rfl hk i n hx

lemma amp_sync (h : Chart v pin w t.tick) (hj : Joined v w t.tick)
    (hw : t.k ≠ 0 → Wave v w t)
    (hc : ∀ u : Tone, u.tick = t.tick → 0 < u.k → ∀ B,
      Tag.Along (w.epA v u B) (w.cpA v u B)) :
    AmpSync v w t :=
  h.join_amp_sync le_rfl fun _ _ _ hx =>
    (h.amp_meet hj hw (fun B => h.amp_full_cut (fun u hu hk => hc u hu hk B)) hx).val

end Chart
end World

namespace Track

lemma Shell.joined (h : s.Shell w z) (hl : ∀ u < z, s.Runs w u) : Ev (World.Joined s.v w z) := by
  have g := ev_tones_lt fun t ht =>
    let r := hl _ ht
    Ev.and_iff.mpr ⟨r.eik t rfl, Ev.and_iff.mpr ⟨r.wave t rfl, r.sync t rfl⟩⟩
  have hw := h.chart
  evt [g, hw]
  exact hw.joined g

lemma Tunic.joined (h : s.Tunic w z) :
    Ev (World.Joined s.v w z) := h.toShell.joined h.lower

/-! ### Cut tag estimates -/

lemma Canvas.epΦ_good (h : s.Canvas w) (t : Tone) (B : Branch) :
    Tag.Good s.K (s.pin && t.δ) (w.epΦ s.v t B) :=
  h.cut_good (fun hp => h.seams (Bool.and_eq_true_iff.mp hp).1) (h.healthy.idle_phase t.tick) _

lemma Canvas.epA_tag (h : s.Canvas w) (t : Tone) (B : Branch) :
    Tag.Good s.K (s.pin && t.δ) (w.epA s.v t B) ∧ Tag.Tight s.v s.b (w.epA s.v t B) :=
  ⟨h.cut_good (fun hp => h.seams (Bool.and_eq_true_iff.mp hp).1) (h.healthy.idle_amp t) _,
    h.cut_tight h.width (h.healthy.ampFine t).aim _⟩

namespace Shell

variable (h : s.Shell w z) (ht : t.tick ≤ z)
include h ht

lemma cpΦ_good (B : Branch) : Tag.Good s.K (s.pin && t.δ) (w.cpΦ s.v t B) where
  smooth := h.weft.mono fun hw i n _ hx =>
    ((hw.actual (h.cut_room hx B)).φ t ht).chain (h.cut_reg hx B)
  bound i n x hx := UnitSym.chain
    (h.far i n ht (div_pos h.sound.half_pos (by norm_num : (0 : ℝ) < 4))
      (hx.mono fun hy => ⟨h.cut_room hy B, h.cut_rad hy B⟩)).1
    (h.cut_unit hx B)
  beat := h.weft.mono fun hw _ _ => by
    split
    · next hp => exact fun hn _ _ => congrFun (hw.cp_early hp hn).2.1 _
    · next hp => exact fun _ _ => congrFun (hw.cp_echo (Bool.eq_false_iff.mpr hp)).2.2.1 _

lemma cpA_good (B : Branch) : Tag.Good s.K (s.pin && t.δ) (w.cpA s.v t B) where
  smooth := h.weft.mono fun hw i n _ hx =>
    ((hw.actual (h.cut_room hx B)).a t ht).chain (h.cut_reg hx B)
  bound i n x hx := UnitSym.chain
    (h.far i n ht (div_pos h.sound.half_pos (by norm_num : (0 : ℝ) < 4))
      (hx.mono fun hy => ⟨h.cut_room hy B, h.cut_rad hy B⟩)).2
    (h.cut_unit hx B)
  beat := h.weft.mono fun hw _ _ => by
    split
    · next hp => exact fun hn _ _ => congrFun (hw.cp_early hp hn).2.2 _
    · next hp => exact fun _ _ => congrFun (hw.cp_echo (Bool.eq_false_iff.mpr hp)).2.2.2 _

lemma cpA_tight (B : Branch) : Tag.Tight s.v s.b (w.cpA s.v t B) := by
  intro a ha
  refine Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n => ?_
  let b := min a (2*j.w)
  have hb : s.b < b := lt_min ha (by linarith only [h.margin, h.sound.pos])
  have hr := h.ray i n ht hb
  evt [hr]
  intro x hx hn
  have hy := h.cut_room hx B
  have g := (h.ray_beamlet ((min_le_right ..).trans h.two.2) hy (hr _ hy hn)).2
  rw [h.cut_dec hx] at g
  exact ⟨g.1, g.2.1.trans (min_le_left ..), g.2.2.trans (min_le_left ..)⟩

end Shell
end Track

/-! ### Change of mean residual

Read the residual (negative scaled) on both panels. A mean
correction with singular contribution kept fixed reduces this
force, on both panels at once, by the macro acceleration of the
increment.
-/

namespace World
open Focus.Panel

/-- The mean force is `q` on both charts. Used for a macro
message; also, when zero, to get mean equations. -/
structure Bass (v : j.Venue) (w : World j) (t : Tone) (q : TenF) : Prop where
  ext : EqOn q (w.extPanel.force j t) v.exterior
  node (i : j.Id) (n : ℤ) : EqOn (q ∘ j.echo n) ((w.cp v i n).force j t) (v.room i)

variable {w d : World j} {pin : Bool}

section
omit [c.Ready]

lemma Message.bass {f} (h : Message v w t f) : Bass v w t (pullTen j.base.phi f) :=
  ⟨h.ext, h.node⟩

/-- Agreement through all lower data except inner forks. -/
def Stored (z : Tick) (w d : World j) : Prop :=
  ∀ u < z, Parallel w d u ∧
    ∀ i n, (w u).fork i n .outer = (d u).fork i n .outer

lemma Touch.stored (h : Touch z w d) : Stored z w d :=
  fun u hu => ⟨Parallel.of_eq (h u hu.ne), fun _ _ => by rw [h u hu.ne]⟩

lemma Stored.ext (h : Stored z w d) (hz : z ≠ 0) (x : Pt) :
    Below w.extPanel d.extPanel x z := ext_below hz (fun _ hu => (h _ hu).1) x

lemma Stored.node (h : Stored z w d) (hz : z ≠ 0) (i : j.Id) (n : ℤ) (x : Pt) :
    Below (w.cp v i n) (d.cp v i n) x z := by
  refine ⟨hz, fun u hu => ?_⟩
  obtain ⟨he, ho⟩ := h _ hu
  obtain ⟨hs, hp, ha⟩ := cp_same (v := v) (t := u) (ho i n)
  exact jet_congr (fun _ => .eq (by rw [cp_g, cp_g, hs, ep_g, ep_g, he.chord]))
    (fun _ => by rw [cp_d, cp_d, ep_d, ep_d, he.ink])
    (fun _ => .eq hp) (fun _ => .eq ha)

lemma force_zero_of_wave {x : Pt} {P : Panel} (j : Job c) (h : P.wave t x = 0) :
    P.force j t x = 0 := by
  rw [Panel.force, h]
  change (j.factor x)⁻¹ • -(0 : Ten ℝ) = 0
  rw [neg_zero, smul_zero]

private lemma bass_zero {P : Panel} {S : Set Pt} (hk : t.k = 0)
    (h : ∀ x ∈ S, AtDeck P j x t.tick) :
    EqOn 0 (P.force j t) S ↔ EqOn (P.wave t) 0 S := by
  exact ⟨fun g _ hx => (h _ hx).force_zero le_rfl hk (g hx).symm,
    fun g _ hx => (force_zero_of_wave j (g hx)).symm⟩

lemma Touch.same {E : Type} (h : Touch z w d) {f : Leaf j → E} (he : f (w z) = f (d z))
    (t : Tick) : f (w t) = f (d t) := by
  by_cases ht : t = z
  · exact ht ▸ he
  · rw [h _ ht]

lemma Touch.scroll_eq (h : Touch z w d) (hc : (w z).chord = (d z).chord)
    (hp : (w z).phase = (d z).phase) (ha : (w z).notes = (d z).notes) :
    w.scroll = d.scroll := by
  simp only [World.scroll, h.same hc, h.same hp, h.same ha]

end

namespace Weft

variable (hw : Weft v pin w t.tick) (hk : t.k = 0)
include hw hk

/-- Cancel a common force even on nodes. The action uses the
*regular* metric increment, also on the node panel since the
snag hasn't changed in the room. -/
lemma restore (hz : t.tick ≠ 0) {q : TenF}
    (hd : Weft v pin d t.tick)
    (hb : Bass v w t q)
    (hl : Stored t.tick w d)
    (hs : ∀ i n, EqOn (d.snag v i n t) (w.snag v i n t) (v.room i))
    (ha : ∀ x ∈ j.arena, j.action x
      (d.extPanel.g t - w.extPanel.g t)
      (d.extPanel.d t - w.extPanel.d t) = q x) :
    Bass v d t 0 := by
  constructor
  · intro x hx
    have he := (hd.ext_deck hd.scene hx _).step
      (hw.ext_deck hw.scene hx _).toSmooth (hl.ext hz x).symm hk
    rw [ha _ hx.1, hb.ext hx] at he
    exact (sub_eq_iff_eq_add.mp he).trans (neg_add_cancel _) |>.symm
  · intro i n x hx
    have he := (hd.deck hx).step (hw.deck hx).toSmooth (hl.node hz i n x).symm hk
    have g := ha _ (hw.scene.hall_echo (room_hall hx) n)
    rw [hw.scene.ground.echo_action] at g
    have g' : j.action x ((d.cp v i n).g t - (w.cp v i n).g t)
        ((d.cp v i n).d t - (w.cp v i n).d t) =
        (w.cp v i n).force j t x := by
      refine Eq.trans ?_ (g.trans (hb.node i n hx))
      apply rate_congr _ rfl
      rw [cp_g, cp_g]
      refine Match.germ ((hw.scene.room_open.eventually_mem hx).mono fun y hy => ?_)
      rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply, hs i n hy, add_sub_add_right_eq_sub]
      rfl
    rw [g'] at he
    exact (sub_eq_iff_eq_add.mp he).trans (neg_add_cancel _) |>.symm

lemma bass_ext :
    EqOn 0 (w.extPanel.force j t) v.exterior ↔ Wave v w t := by
  rw [hw.toShape.wave]
  exact bass_zero hk fun _ hx => hw.ext_deck hw.scene hx _

lemma bass_node (b) (i : j.Id) (n : ℤ) :
    EqOn 0 ((w.cp v i n).force j t) (v.room i) ↔
      ∀ l, Vanishes (v.hub i b).punct ((w.coil i n).outerWave (v.hub i b) l) t := by
  rw [hw.wave_iff le_rfl]
  exact bass_zero hk fun _ hx => hw.deck hx

end Weft
end World

/-! ### Mean and phase completion criteria -/

namespace Track

omit [c.Ready] in
lemma Session.new_tick (h : s.Session w z) : 0 < z :=
  (Tick.zero_le z).lt_of_ne (by rintro rfl; exact lt_irrefl _ h.step_pos)

lemma Sounded.bass (h : s.Sounded w t.tick) (hk : t.k = 0) :
    Ev (Bass s.v w t 0) := by
  have he := h.wave _ rfl hk
  have hn : Ev (∀ i n l, Vanishes (s.v.hub i s.b).punct
      ((w.coil i n).outerWave (s.v.hub i s.b) l) t) :=
    Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n =>
      Ev.forall_finite.mpr (h.mean i n t rfl hk)
  have hw := h.weft
  evt [he, hn, hw]
  exact ⟨(hw.bass_ext hk).mpr he, fun i n => (hw.bass_node hk s.b i n).mpr (hn i n)⟩

/-- Zero force gives mean equations. -/
lemma Tunic.sounded (h : s.Tunic w z)
    (hb : ∀ t : Tone, t.tick = z → t.k = 0 → Ev (Bass s.v w t 0)) : s.Sounded w z := by
  have hw := h.weft
  refine ⟨h, ?_, ?_⟩
  · rintro t rfl hk
    specialize hb t rfl hk; evt [hb, hw]
    exact (hw.bass_ext hk).mp hb.ext
  · rintro i n t rfl hk l
    specialize hb t rfl hk; evt [hb, hw]
    exact (hw.bass_node hk s.b i n).mp (hb.node _ _) l

attribute [local instance] branchFinite

/-- Given exterior eikonal at mean, only check cuts. -/
lemma Sounded.light (h : s.Sounded w z)
    (he : ∀ t : Tone, t.tick = z → t.k = 0 → Ev (Eik s.v w t))
    (hc : ∀ t : Tone, t.tick = z → t.k = 0 → ∀ B,
      Ev (Tag.Along (w.gap s.v t B) 0)) :
    s.Lit w z := by
  have hw := h.chart
  have hj := h.toTunic.joined
  have he' (t : Tone) (ht : t.tick = z) : Ev (Eik s.v w t) := by
    by_cases hk : t.k = 0
    · exact he t ht hk
    evt [hw]; exact hw.fast_eik hk
  refine ⟨h, he', ?_⟩
  rintro t rfl
  specialize he' t rfl
  have hg : Ev (t.k = 0 → ∀ B, Tag.Along (w.gap s.v t B) 0) :=
    Ev.imp_iff.mpr fun hk => Ev.forall_finite.mpr (hc t rfl (Ev.const_iff.mp hk))
  evt [he', hw, hj, hg]
  exact hw.phase_sync hj he' hg

lemma Lit.relight (h : s.Lit w z) (hd : s.Sounded d z)
    (he : Ev (Hold z w d)) (hp : Ev ((w z).phase = (d z).phase))
    (hn : Ev (∀ t : Tone, t.tick = z → ∀ i n, (w.cp s.v i n).φ t = (d.cp s.v i n).φ t)) :
    s.Lit d z := by
  have hw := h.chart
  apply hd.light
  · rintro t rfl hk
    have hd' := hd.weft
    have he' := h.eik t rfl
    evt [he, hp, hw, hd', he']
    exact he'.replace hw.toShape hd'.toShape
      (fun _ _ => he.touch.same he.chord _) (fun _ _ => he.touch.same hp _)
  · rintro t rfl hk B
    have hs := h.phaseSync t rfl
    evt [hs, hw, hp, hn]
    refine (Chart.gap_iff ..).mpr ?_
    intro i n y hy
    change (d.ep n).φ t (s.v.cutPt i B y) = (d.cp s.v i n).φ t (s.v.cutPt i B y)
    rw [ep_φ, ← hp, ← hn t rfl]
    exact hw.phase_cut le_rfl hk hs B i n hy

end Track

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
