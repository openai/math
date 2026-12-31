module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Studio
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicVoiceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Ray -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTransportBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing

-- internal

/-!
# Leading packets and circularity

Supporting the K recurrence. Public lemmas: `Scene.returned`,
`Track.Shell.song`, `Track.Funded.{round, second_ext, second_cut}`.

* A tip transported through a corner chart gives the calibrated incoming/outgoing
  regular packet with exactly the unsigned duration factor. Hence synchronization
  at launch.
* For Train, both panels see circular leading polarization, so the row-two second
  harmonic test passes without amplitude. We may also repeat this test in the corner
  chart after dropping precisely that row outside (cutTwo).
* Calibration of interference via conic action (`LitRay.stress`, used by `SpectrumAPI`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open scoped Price

open Veil ER Set Filter Topology Rows Job.Venue
open Corner hiding Pt
open Veil (Branch)
open Focus.Panel (Polar)
open Control World Aug

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue} {i : j.Id}
variable {s : Track j} {t : Tone} {w d : World j}

/-- Calibration of a homogeneous lift in the node chart. -/
public lemma Scene.returned (hs : Scene v) {b : ℝ} (B : Branch) {T : Trace}
    (ht : ∀ y ∈ (v.hub i b).unit, T y ≠ 0 → y ∈ (v.hub i b).cap j.w)
    {x : Pt} (hx : x ∈ v.beamlet i (4*j.w)) :
    (rad (v.loc i x))⁻¹ • liftTip (v.hub i b) B T (v.loc i x) =
      j.returned i B T x := /-impl-/ by
  have hg := hs.hub (b := 0) ⟨le_rfl, by price only [hs.sound.pos]⟩ i
  have hp := loc_punct hx.1 0
  have ha : 4*j.w ≤ 32*j.w := by price only [hs.sound.pos]
  have sign (C : Branch) :
      0 < C.sgn * (x 0 - (v.hub i 0).label C (v.loc i x) 0) := by
    simpa only [loc_time] using hg.label_sgn C hp
  change _ • liftTip (v.hub i 0) B T _ = _
  unfold Job.returned liftTip
  dsimp only
  split
  next h =>
    obtain ⟨C, hl⟩ := hs.label ha hx 0
    rw [hs.dec_label ha hx.1 hl] at h ⊢
    have uniq {B C : Branch} {t : ℝ} (h : 0 < B.sgn * t) (g : 0 < C.sgn * t) : B = C := by
      cases B <;> cases C <;> try rfl
      all_goals simp only [Branch.sgn, neg_mul, one_mul] at h g; exfalso; linarith only [h, g]
    have e : B = C := uniq h (sign C)
    subst C
    have dt := hg.duration B hp
    rw [loc_time] at dt
    rw [Job.project, loc_time, smul_smul, dt, abs_mul, abs_mul, abs_of_pos hp.2,
      abs_of_pos (hg.ratio_pos B hp), B.abs_sgn, one_mul, mul_inv]
    rfl
  next h =>
    have he : T ((v.hub i 0).label B (v.loc i x)) = 0 := by
      by_contra hf
      have hl := Hub.cap_subset_labels (v.hub i 0) _ (ht _ (hg.label_unit B hp) hf)
      rw [hs.dec_label (a := j.w) (by price only [hs.sound.pos]) hx.1 hl] at h
      exact h (sign B)
    simp [he]

local notation "two" => (Tick.mk 2 false)

-- begin internal

section

omit [c.Ready] in
lemma strum_return (v : j.Venue) (u : Harp j) (i : j.Id) (k : ℤ) (x : Pt) :
    v.strum u i k x =
      j.returned i .incoming (v.tip u i k) x - j.returned i .outgoing (v.tip u i k) x := by
  rw [v.strum_eq]
  simp only [Job.returned, Branch.sgn, neg_mul, one_mul, neg_pos, sub_neg, sub_pos, Job.project]
  rcases lt_trichotomy (x 0) ((j.beam i).dec x 0) with h | h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), sub_zero, abs_of_neg (sub_neg.mpr h), neg_sub]
  · simp [h]
  · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h, zero_sub, abs_of_pos (sub_pos.mpr h),
        ← neg_smul, ← inv_neg, neg_sub]

namespace Track
variable {w d : ℋ (World j)}

/-- Amplitude on a beamlet at the insertion tick. -/
lemma Fits.singingNode (hf : s.Fits) (ho : s.Opening w) (ht : t.tick = s.e)
    (i : j.Id) (n : ℋ ℤ) :
    Ev (EqOn ((w.cp s.v i n).a t) (s.v.strum s.u i t.k) (s.v.beamlet i (2*j.w))) := by
  have hw : Ev (∀ l, ∀ x ∈ (s.v.hub i s.b).punct, _) :=
    Ev.forall_finite.mpr fun l => (ho.starts i n).wave l t ht
  have hs := ((ho.tip i).good t ht).support j.w (hf.width.2.trans (by price only [hf.sound.pos]))
  evt [hw, hs] with hw hs
  intro x hx
  have hx' := beamlet_mono hf.gain hx
  rw [strum_return, ← hf.returned .incoming hs hx', ← hf.returned .outgoing hs hx']
  funext l
  rw [cp_a, hw l _ (loc_punct hx.1 s.b), smul_sub]; rfl

namespace Shell

lemma song_join (hw : s.Shell w s.e) (ho : s.Opening w) (ht : t.tick ≤ s.e)
    (i : j.Id) (n : ℋ ℤ) :
    Ev (EqOn ((w.ep n).a t) ((w.cp s.v i n).a t) (s.v.join i)) := by
  rcases ht.eq_or_lt with he | hl
  · evt [ho.enters t he i n, hw.singingNode ho he i n] with hext hnode
    exact fun x hx => (hext hx.2).trans (hnode (join_beamlet hx)).symm
  · have h : Ev (∀ l, _) := Ev.forall_finite.mpr fun l =>
      (ho.starts i n).lower (.front .outer (.amp l)) t hl
    evt [ho.mute t hl, h] with hm h
    intro x hx
    funext l
    rw [cp_a, ep_a, hm]
    have e : coef t ((w.coil i n).amp .outer l) (s.v.loc i x) = 0 :=
      h l (loc_punct hx.1 s.b)
    rw [e, smul_zero]; rfl

lemma song_phase (hw : s.Shell w s.e) (ho : s.Opening w) (ht : t.tick ≤ s.e)
    (i : j.Id) (n : ℋ ℤ) :
    Ev (EqOn ((w.ep n).φ t) ((w.cp s.v i n).φ t) (s.v.join i)) := by
  by_cases hz : t = 0
  · subst t
    evt [hw.chart] with h
    intro x hx
    exact (h.toShape.sight hw.toScene n hx.2 s.e).phase.val.trans
      (h.view (join_beamlet hx)).phase.val.symm
  have hn : t.tick ≠ 0 := mt Tone.tick_eq_zero.mp hz
  have h (B : Branch) : Coil.Agrees (s.v.hub i s.b) (w.coil i n)
      (Coil.rest (s.v.hub i s.b)) (.front .outer (.chi B)) t := by
    rcases ht.eq_or_lt with he | hl
    · exact (ho.starts i n).quiet _ (by intros; simp) t he
    · exact (ho.starts i n).lower _ t hl
  have := branchFinite
  have he : Ev (∀ B, _) := Ev.forall_finite.mpr h
  evt [ho.quiet _ ht hn, he] with hq he
  intro x hx
  have e (B) : coef t ((w.coil i n).chi .outer B) (s.v.loc i x) = 0 := by
    apply (he B (loc_punct hx.1 s.b)).trans
    simp [Coil.rest, Face.const, hz]
  rw [ep_φ, hq.2.1]
  change 0 = (coef t (w.inside s.v i n).φ x).re
  rw [inside_phase, ite_eq_right hz, Coil.coef_mix, e, e]
  simp

end Shell

omit [c.Ready] in
lemma Funded.beatOne (hf : s.Funded) (h1 : j.order = 1) : s.e = ⟨1, false⟩ := by rw [hf.inject, h1]

end Track

/-! ### Conic transfer on the two-width band -/

open Focus.Panel
variable {x : Pt}

structure LitRay (v : j.Venue) (i : j.Id) (x : Pt) : Prop where
  scene : Scene v
  punct : x ∈ (j.beam i).punct j.G (2*j.w)
  arena : x ∈ j.arena

-- Parentheses to save generating unexpanders.

local notation "Y" => (Beam.dec (j.beam i) x)
local notation "ax" => (Beam.a (j.beam i))
local notation "tipG" => (j.base.pull (Axis.pos ax (Y 0)))
local notation "Rₓ" => (Conic.RC ax j.base.ice j.base.pull Y (x 0))
local notation "D" t : max => (Conic.density ax j.base.pull Y t (fun p => -p 0))
local notation "qx" => (grad4 (Beam.phase (j.beam i)) x)

namespace LitRay

variable (h : LitRay v i x)
include h

omit [c.Ready] in
lemma beam : (j.beam i).Good j.G j.arena (2*j.w) :=
  h.scene.sound.beam_of h.scene.two.2 i

omit [c.Ready] in
lemma label : Y ∈ Labels (j.beam i).o (2*j.w) := h.beam.mem h.punct

omit [c.Ready] in
lemma unit (b : ℝ) : Y ∈ (v.hub i b).unit :=
  ⟨(labels_time h.label).trans_lt (by
      change 2*j.w < v.T
      price only [h.scene.sound.narrow, h.scene.sound.pos]), h.label.1⟩

omit [c.Ready] in
lemma fire : (ax).fire j.G Y (x 0) = x := h.beam.fire_dec h.punct

omit [c.Ready] in
lemma phase_q : qx = (ax).q j.G Y (x 0) :=
  (Beam.Good.grad_phase ((h.beam.dec_reg h.punct).differentiableAt (by simp))).trans
    (h.beam.jac_dec h.punct)

lemma good : Conic.Good ax j.base.ice j.base.pull Y (x 0) :=
  h.scene.ray_good (labels_mono h.scene.gain h.label) h.punct.1 (h.fire.symm ▸ h.arena)

lemma scale : Conic.ScaleOK ax j.base.ice j.base.pull Y (x 0) (fun p => -p 0) :=
  fun _ ht => ⟨(contDiffAt_pi.mp contDiffAt_id 0).neg,
    h.scene.ground.deck.ice_z
      ((h.beam.along h.label h.punct.1 (by rw [h.fire]; exact h.arena) ht).1)⟩

variable {p q : Ten ℂ}

lemma polar (hp : Quartic.Czero tipG (X.tail Y) p) :
    Polar (j.base.pull x) qx ((Rₓ).mulVec p) := by
  refine ⟨fun _ => h.scene.null h.scene.two.2 h.punct, ?_⟩
  have e := h.good.lorenzC p
  rw [h.good.launch.q_self h.label.1, h.fire, ← h.phase_q] at e
  exact e.mpr hp

lemma action (hp : Quartic.Czero tipG (X.tail Y) p)
    (hq : Quartic.Czero tipG (X.tail Y) q) :
    D (x 0) • Raw.deWitt (Quartic.cup (j.base.pull x)) ((Rₓ).mulVec p) ((Rₓ).mulVec q) =
    D (Y 0) • Raw.deWitt (Quartic.cup tipG) p q := by
  have e := h.good.actionC h.scale (v := p) (w := q)
  rw [h.good.launch.q_self h.label.1, h.fire] at e
  exact e hp hq

lemma spin (hp : Quartic.Circular tipG (X.tail Y) p) :
    Spin (j.base.pull x) qx ((Rₓ).mulVec p) := by
  refine ⟨h.polar hp.1, ?_⟩
  have e := h.action hp.1 hp.1
  rw [hp.2, smul_zero] at e
  exact (smul_eq_zero.mp e).resolve_left (h.good.density_pos _).ne'

end LitRay

namespace Panel

lemma real_symC (u : Ten ℂ) (q : Four ℂ) (r : ℝ) (a : Ten ℂ) :
    Raw.symC u q (r • a) = r • Raw.symC u q a :=
  ((Raw.symC_linear u q).mk' _).map_smul_of_tower _ _

lemma real_witt (u : Ten ℂ) (r : ℝ) (a b : Ten ℂ) :
    Raw.deWitt u (r • a) (r • b) = r^2 • Raw.deWitt u a b := by
  have m (a b : Ten ℂ) : Raw.deWitt u a (r • b) = r • Raw.deWitt u a b :=
    ((Raw.deWitt_linear u a).mk' _).map_smul_of_tower _ _
  rw [m, Raw.deWitt_comm _ _ b, m, Raw.deWitt_comm _ a b, smul_smul, sq]

variable {g : Ten ℝ} {q : Four ℝ} {a : Ten ℂ}

lemma Polar.smul (h : Polar g q a) (r : ℝ) : Polar g q (r • a) :=
  ⟨fun hn => h.null (fun e => hn (by rw [e, smul_zero])), by rw [real_symC, h.lorenz, smul_zero]⟩

lemma Spin.smul (h : Spin g q a) (r : ℝ) : Spin g q (r • a) :=
  ⟨h.toPolar.smul r, by rw [real_witt, h.circle, smul_zero]⟩

lemma Polar.zero : Polar g q 0 :=
  ⟨fun h => (h rfl).elim, (Raw.symC_linear ..).map_zero⟩

lemma Spin.zero : Spin g q 0 := ⟨.zero, (Raw.deWitt_linear ..).map_zero⟩

end Panel

open Pencil (lead)

omit [c.Ready] in
lemma Scene.rayExt (hs : Scene v) (hx : x ∈ v.band i (2*j.w)) : LitRay v i x :=
  ⟨hs, hs.sound.exterior_punct hs.two.2 hx.2 hx.1, hx.1.1⟩

lemma Scene.rayNode (hs : Scene v) (hx : x ∈ v.beamlet i (2*j.w)) : LitRay v i x :=
  ⟨hs, hs.beamlet_punct hs.two.2 hx, hs.hall_arena (room_hall hx.1)⟩

/-- Circular tip, and both chart amplitudes at lead tone on-band. -/
structure Leading (v : j.Venue) (u : Harp j) (w : World j) : Prop where
  spin (i : j.Id) : ∀ y ∈ (v.hub i 0).unit,
    Quartic.Circular (j.base.pull ((j.beam i).a.pos (y 0))) (X.tail y) (v.tip u i 1 y)
  ext (i : j.Id) (n : ℤ) :
    EqOn ((w.ep n).a lead) (v.strum u i 1) (v.band i (2*j.w))
  node (i : j.Id) (n : ℤ) :
    EqOn ((w.cp v i n).a lead) (v.strum u i 1) (v.beamlet i (2*j.w))

lemma Leading.spun {u : Harp j} (h : Leading v u w) (hx : LitRay v i x) :
    Spin (j.base.pull x) qx (v.strum u i 1 x) := by
  rw [v.strum_eq]
  exact (hx.spin (h.spin _ _ (hx.unit 0))).smul _

namespace Track.Funded

variable (hf : s.Funded) (h1 : j.order = 1) {w d : ℋ (World j)}
include hf h1

lemma leading (ho : s.Opening w) : Ev (Leading s.v s.u w) := by
  have h : lead.tick = s.e := (hf.beatOne h1).symm
  have he : Ev (∀ i n,
      EqOn ((w.ep n).a lead) (s.v.strum s.u i 1) (s.v.band i (2*j.w))) :=
    Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr (ho.enters lead h i)
  have hc : Ev (∀ i n,
      EqOn ((w.cp s.v i n).a lead) (s.v.strum s.u i 1) (s.v.beamlet i (2*j.w))) :=
    Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr (hf.singingNode ho h i)
  evt [he, hc, (hf.train h1).2.circular] with he hc hs
  exact ⟨fun i y hy => hs i y hy.2 hy.1, he, hc⟩

end Track.Funded

namespace World
open Corner.Coil

def drops (z : Tick) : Front → Bool
  | .amp _ => decide (z = two)
  | _ => false

lemma cut_field (q : Coil) (t : Tone) (l : Front) :
    coef t (q.cutTwo (.front .outer l)) =
      if drops t.tick l then 0 else coef t (q (.front .outer l)) := by
  cases l <;> by_cases h : t.tick = two <;>
    simp [cutTwo, editFace, edit, coef, drops, h, Coil.amp]

variable {pin : Bool}
omit [c.Ready] in
lemma Weft.cut (h : Weft v pin w two) (hd : Shape v pin d)
    (he : ∀ i n, d.coil i n = (w.coil i n).cutTwo) :
    Weft v pin d two := by
  refine ⟨hd, h.scene, ?_, ?_, ?_⟩
  · intro i n
    rw [he]
    constructor
    · intro l t ht
      have e : coef t ((w.coil i n).cutTwo (.bg l)) = coef t ((w.coil i n) (.bg l)) := by
        simp [cutTwo, editFace, edit, coef]
      rw [e]; exact (h.smoothNode i n).bg l t ht
    intro l t ht
    rw [cut_field]; split
    · exact fun _ _ => contDiffAt_const
    exact (h.smoothNode i n).field l t ht
  · intro i n t ht l
    rw [he]
    constructor
    · intro x hx
      rw [cut_field, Tone.tick_opp, cut_field]
      split
      · simp
      exact (h.slot i n t ht l).1 x hx
    intro hk x hx
    rw [cut_field]; split
    · rfl
    exact (h.slot i n t ht l).2 hk x hx
  · intro i n l x hx
    rw [he, Coil.sing, cut_field, ite_eq_right (by simp [drops])]
    exact h.baseSing i n l x hx

lemma Chart.cut_wave {u : Harp j} (hw : Chart v pin w two) (hl : Leading v u w)
    (hd : Shape v pin d) (he : ∀ i n, d.coil i n = (w.coil i n).cutTwo)
    (hp : Paint two w d) (i : j.Id) (n : ℤ) (b : ℝ) (ht : t.tick = two) (hk : t.k ≠ 0) :
    ∀ l, Vanishes (v.hub i b).punct ((d.coil i n).outerWave (v.hub i b) l) t := by
  have hc := hw.toWeft.cut hd he
  apply (hc.wave_iff ht.le b).mpr
  intro x hx
  have hg := hc.deck (n := n) hx
  have ha (t : Tone) (ht : t.tick = two) (_ : t.k ≠ 0) : Match x ((d.cp v i n).a t) 0 := by
    apply Match.eq
    funext x l
    rw [cp_a, he, Coil.amp, cut_field, ite_eq_left (by simp [drops, ht]), Pi.zero_apply, smul_zero]
    rfl
  have ea := (cp_same_tick (i := i) (n := n) (v := v) (t := lead) (hp.touch _ (by decide))).2.2.2
  by_cases h : x ∈ v.beamlet i (2*j.w)
  · have ef := (cp_same_tick (i := i) (n := n) (v := v) (t := 0) (hp.touch _ (by decide))).2.2.1
    have em := (hw.view (n := n) h).phase
    rw [ef] at em
    refine (hg.model _).second (hg.base em) hg.toActual ?_ ha ht hk
    rw [← ea, hl.node i n h]
    exact hl.spun (hw.scene.rayNode h)
  refine (hg.model _).second (hg.base (.eq rfl)) hg.toActual ?_ ha ht hk
  rw [← ea, (hw.silent (t := lead) hx h (by decide)).val]
  exact .zero

end World

/-! ### Density normalization and calibrated stress -/

open Kernel

private lemma sky_density {g : Mat 4} (hg : Temporal g) :
    |g.skyFrame.slice.det| * Real.sqrt |g.det| = (g.lapse^2)^2 := by
  have e : g.skyFrame.det = g.skyFrame.slice.det := by
    rw [Mat.det, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero]
    simp [hg.skyFrame_time, dtCov]; rfl
  rw [← e, ← Real.sqrt_sq_eq_abs, mul_comm, ← Real.sqrt_mul (abs_nonneg _),
    ← abs_of_nonneg (sq_nonneg g.skyFrame.det), ← abs_mul, ← Mat.det_pull,
    hg.skyFrame_pull, Mat.det_smul, mink_det, mul_neg_one, abs_neg]
  rw [show 4 = 2*2 by decide, pow_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]

lemma vertex_density {a : Axis} {g : TenF} {y : Pt} (ha : a.GoodAt (tensor g) (y 0))
    (hy : Label y) :
    Conic.density a g y (y 0) (fun p => -p 0) =
      ((tensor g) (a.pos (y 0))).lapse^2 * Real.exp (2 * -y 0) := by
  have hg := ha.at_pos.temporal
  simp only [Conic.density, Conic.jacReg, ite_true, Conic.vel_eq, ha.fire_self hy,
    Axis.pos_time, ha.q_self hy, hg.skyQ_raise, Pi.smul_apply, hg.skyVec_time]
  rw [smul_eq_mul, mul_one, abs_neg, abs_inv,
    abs_of_nonneg (sq_nonneg (tensor g (a.pos (y 0))).lapse),
    mul_right_comm _ (Real.exp _), ha.frame.self_of_nhds, sky_density hg,
    mul_right_comm _ (Real.exp _), sq (_ ^ 2),
    mul_inv_cancel_right₀ (pow_ne_zero _ hg.lapse_pos.ne')]

lemma port_hit (G : Pt → Mat 4) (a : Axis) {y : Pt} (hy : Label y) :
    (Port.onAxis a y).hit G = a.fire G y :=
  congrArg (Sky.hit G (a.pos (y 0))) (ang_of_mem hy)

lemma port_q (G : Pt → Mat 4) (a : Axis) {y : Pt} (hy : Label y) :
    (Port.onAxis a y).q G = a.q G y :=
  congrArg (Sky.q G (a.pos (y 0))) (ang_of_mem hy)

lemma port_l (a : Axis) (g : TenF) {y : Pt} (hy : Label y) (t : ℝ) :
    (Port.onAxis a y).l (tensor g) t = -Conic.vel a g y t := by
  rw [Port.l, port_q _ _ hy, port_hit _ _ hy, Conic.vel_eq]

section
variable {g : Ten ℝ} {ω : X 3} {p q : Ten ℂ}

lemma cz_star (hp : Quartic.Czero g ω p) : Quartic.Czero g ω (star p) := by
  funext i
  have h : star (Raw.symC (Quartic.cup g) (Quartic.cq g ω) p i) =
      Raw.symC _ _ (star p) i :=
    Raw.symC.polyrel (mapPoly (starRingEnd ℂ)) 0 0 0
      (fun _ => Quartic.cup g) (Quartic.cup g) (fun _ => Complex.conj_ofReal _)
      (fun _ => Quartic.cq g ω) (Quartic.cq g ω) (fun _ => Complex.conj_ofReal _)
      (fun _ => p) (star p) (fun _ => rfl) i
  rw [← h, hp, Pi.zero_apply, star_zero]

lemma cz_neg (hp : Quartic.Czero g ω p) : Quartic.Czero g ω (-p) := by
  rw [Quartic.Czero, ← neg_one_smul ℝ, real_symC, hp, smul_zero]

lemma intensity_smul (g : Ten ℝ) (r : ℝ) (p q : Ten ℂ) :
    Quartic.intensity g (r • p) (r • q) = r^2 * Quartic.intensity g p q := by
  rw [Quartic.intensity, star_smul, star_trivial, real_witt, Complex.real_smul, Complex.re_ofReal_mul]
  rfl

lemma intensity_zero (g : Ten ℝ) (p : Ten ℂ) :
    Quartic.intensity g p 0 = 0 := by
  rw [Quartic.intensity, (Raw.deWitt_linear ..).map_zero]; rfl

lemma intensity_zero_left (g : Ten ℝ) (p : Ten ℂ) :
    Quartic.intensity g 0 p = 0 := by
  rw [Quartic.intensity, star_zero, Raw.deWitt_comm, (Raw.deWitt_linear ..).map_zero]; rfl

namespace LitRay
variable (h : LitRay v i x)
include h

lemma intensity (hp : Quartic.Czero tipG (X.tail Y) p)
    (hq : Quartic.Czero tipG (X.tail Y) q) :
    Quartic.intensity (j.base.pull x) ((Rₓ).mulVec p) ((Rₓ).mulVec q) =
    D (Y 0) * Quartic.intensity tipG p q / D (x 0) := by
  have es : star ((Rₓ).mulVec p) = (Rₓ).mulVec (star p) := by
    funext i
    simp [Conic.RC, Matrix.mulVec, dotProduct]
  rw [eq_div_iff (h.good.density_pos _).ne', mul_comm, Quartic.intensity, es,
    ← Complex.re_ofReal_mul, ← Complex.real_smul, h.action (cz_star hp) hq,
    Complex.real_smul, Complex.re_ofReal_mul]
  rfl

private lemma weight (z : ℝ) :
    |x 0 - Y 0|⁻¹ ^ 2 * (D (Y 0) * z / D (x 0)) =
      (z / Conic.jacFire ax j.G Y (x 0)) *
        ((j.G ((ax).pos (Y 0))).lapse^2 * Real.exp (2 * (x 0 - Y 0)) /
          (-Conic.vel ax j.base.pull Y (x 0) 0 * Real.sqrt |(j.G x).det|)) := by
  have hn : x 0 ≠ Y 0 := h.beam.ne h.punct
  rw [vertex_density h.good.launch h.label.1]
  simp only [Conic.density, h.fire, abs_of_neg h.good.vel_neg, Conic.jacReg, ite_eq_right hn]
  rw [inv_pow, sq_abs, inv_mul_eq_div, div_div,
    show 2 * (x 0 - Y 0) = 2 * -Y 0 - 2 * -x 0 by ring, Real.exp_sub]
  rw [mul_comm _ ((x 0 - Y 0)^2), ← mul_assoc ((x 0 - Y 0)^2),
    ← mul_assoc ((x 0 - Y 0)^2), ← mul_assoc ((x 0 - Y 0)^2),
    mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hn)), show tensor j.base.pull = j.G from rfl]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma sidePolar (A : Trace) (ha : Quartic.Czero tipG (X.tail Y) (A Y)) :
    Polar (j.base.pull x) qx (j.returned i .outgoing A x) := by
  simp only [Job.returned, Job.project]
  split
  · exact (h.polar ha).smul _
  · exact .zero

/-- Calibrated interference stress on the working band. The net leader on an
outgoing ray corresponds to **negative** tip; the burst itself uses positive
duration convention. On incoming rays the burst vanishes. -/
lemma stress (u : Harp j) (A : Trace) (Z : Pt → ℝ)
    (hp : Quartic.Czero tipG (X.tail Y) (v.tip u i 1 Y))
    (ha : Quartic.Czero tipG (X.tail Y) (A Y))
    (hz : Z Y = Quartic.intensity tipG (-v.tip u i 1 Y) (A Y)) :
    Quartic.intensity (j.base.pull x) (v.strum u i 1 x) (j.returned i .outgoing A x) •
      Raw.symMul qx qx = packet j.G (j.beam i) (8*j.w) Z x := by
  have s : x ∈ (j.beam i).punct j.G (8*j.w) :=
    Beam.punct_mono (by price only [h.scene.sound.pos]) h.punct
  simp only [Job.returned, Branch.sgn, one_mul, sub_pos, packet, s, true_and]
  split
  next ht =>
    have e : v.strum u i 1 x = j.project i Y (x 0) (-v.tip u i 1 Y) := by
      simp only [v.strum_eq, Job.project, Matrix.mulVec_neg, abs_of_pos (sub_pos.mpr ht)]
      rw [← neg_sub (x 0), inv_neg, neg_smul, smul_neg]
    rw [e, Job.project, Job.project, intensity_smul, h.intensity (cz_neg hp) ha, ← hz, h.weight]
    simp only [emission, port_hit _ _ h.label.1, port_q _ _ h.label.1, h.fire]
    rw [port_l _ _ h.label.1, h.phase_q, smul_smul]
    rfl
  next => rw [intensity_zero, zero_smul]

end LitRay
end

end

-- end internal

public section

namespace Track
variable {w d : ℋ (World j)}

namespace Shell

/-- Matching on joins upon injection. -/
lemma song (hw : s.Shell w s.e) (ho : s.Opening w) (ht : t.tick ≤ s.e) :
    Ev ((∀ i n, EqOn ((w.ep n).a t) ((w.cp s.v i n).a t) (s.v.join i)) ∧
        (∀ i n, EqOn ((w.ep n).φ t) ((w.cp s.v i n).φ t) (s.v.join i))) := /-impl-/ by
  apply Ev.and_iff.mpr
  exact ⟨Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr (hw.song_join ho ht i),
    Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr (hw.song_phase ho ht i)⟩

end Shell

namespace Funded
open scoped EvRW

variable (hf : s.Funded) (h1 : j.order = 1)
include hf h1

omit [c.Ready] in
/-- Circular launch on every node coil. -/
lemma round (ho : s.Opening w) (i : j.Id) (n : ℋ ℤ) :
    Coil.Round (s.v.hub i s.b) s.K (w.coil i n) (s.v.tip s.u i) := /-impl-/ by
  refine ⟨hf.beatOne h1 ▸ ho.tip i, hf.beatOne h1 ▸ ho.starts i n, ?_⟩
  evt [(hf.train h1).2.circular] with hc
  exact fun y hy => hc i y hy.2 hy.1

/-- Exterior fast waves in circular row two with absent new amplitude. -/
lemma second_ext (hw : s.Canvas w) (ho : s.Opening w) (ha : Ev ((w two).notes = 0))
    (ht : t.tick = two) (hk : t.k ≠ 0) :
    Ev (World.Wave s.v w t) := /-impl-/ by
  evt [hw.healthy.shape, hw.dark, hf.leading h1 ho, ha] with hs hd hl ha
  refine hs.fast_wave hw.toScene hk hd ?_
  intro i n x hx
  have hp := hs.sight hw.toScene n hx two
  refine (hw.ground.floor hx.1.1 _).second hp.scope hp.toActual ?_ ?_ ht hk
  · rw [hl.ext _ n hx]
    exact hl.spun (hw.rayExt hx)
  intro t ht _
  rw [ep_a]
  apply Panel.Match.eq
  change (w t.tick).notes t.k ∘ j.echo n = 0
  rw [ht, ha]; rfl

/-- Cutting the second node amplitude: circularity preserves
fast equations and hence certifies the new open state. -/
lemma second_cut (hw : s.Shell w two) (ho : s.Opening w) (hd : s.Healthy d)
    (hp : Ev (Paint two w d))
    (he : Ev (∀ i n, d.coil i n = (w.coil i n).cutTwo)) :
    s.Shell d two := /-impl-/ by
  refine ⟨⟨hw.toFits, hd⟩, ?_⟩
  intro i n
  have he' : Ev (d.coil i n = (w.coil i n).cutTwo) := he.mono (fun h => h i n)
  evrw [he']
  apply (hw.node i n).cutTwo_spec (hw.hub i)
  intro t ht hk l
  evt [hw.chart, hf.leading h1 ho, hd.shape, hp, he] with hw hl hd hp he
  rw [← he]
  exact hw.cut_wave hl hd he hp i n _ ht hk l

end Funded
end Track

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
