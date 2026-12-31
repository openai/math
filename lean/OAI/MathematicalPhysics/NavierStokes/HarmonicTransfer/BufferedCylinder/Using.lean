module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Regular
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.SchedStatement
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Pull
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.TubeBasic

/-!
# Using and composing scheduled motifs

* Fast/slow timing and dynamics: using drives on motifs and replaying a loop.
* Composition tools for `Score`: affine time change and reorientation;
  splicing of motifs along a timeline, also simpler splicing of plays
  on just two legs; and timing estimates.

Sequences splice at common dates after scheduling the pieces individually.
In particular, all rotations and time changes on every piece of a replay are
exact. For the time changes one has to budget dilation not just for command cost
but also for analyticity (time width); the available time, even per piece, is
designed to be much more than adequate for this.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.BufferedCylinder

open Analysis.AsymptoticField Asymptotic.Wind Set
open scoped FastCol

variable [Scale] [p : Params]

/-! ## Scene rules -/

section
variable {T : Tube} {P : 𝓡 → Play} {t : 𝓡}

theorem Scene.congr {P' : 𝓡 → Play} {t'} (s : Scene T P t)
    (h : ∀ δ, (P δ).f t = (P' δ).f t') :
    Scene T P' t' where
  pull := fun hd x => by rw [← h]; exact s.pull hd x
  stage := fun hw => by simpa only [shot, h] using s.stage hw

theorem Scene.conj [DynamicAPI] (s : Scene T P t) (r : T.Ready) (k : O2) :
    Scene T (fun δ => (P δ).conj k) t where
  pull {δ} hd x := by
    have h := s.pull hd (k⁻¹.act x)
    simpa only [Play.conj, inv_one, one_smul, Function.comp_def, one_mul, mul_one] using
      (PullBound.polar k _).comp (h.comp (PullBound.polar k⁻¹ x))
  stage {w} hw := by
    simpa [shot, Play.conj, Stage.orient] using orient_stage r (s.stage hw) k

theorem Arena.plot [HarmCol] {width} (a : Arena T P univ width)
    {v w} (hv : WDisc t width v) (hw : Disc w) :
    Stage.Plot T (fun z => shot P (v z) (w z)) where
  stress := hw
  pos {x} hx := by
    have g := a.good hx.1
    exact ((g.atAll t).on_f (T.norm_le_one hx.2) one_pos le_rfl
      (p := v) (by simpa) (.const _ (by simpa using g.space_pos.le))).disc
  pair hz hd hx hy := by
    have g := a.good hd
    rw [hv.center]
    exact g.pair_time (hv.lt g.time_pos hz) (T.norm_le_one hx) (T.norm_le_one hy)

end

/-! ## Dynamics -/

variable {M : Motif} {w : ℝ} {T : Tube} {K : Kit} {d : Dial} {s : Straight}

omit p in
lemma short_dates : Short dates where
  conn := ⟨fun _ hx _ hy _ ht =>
    um_pass ((col_step (Icc_subset_uIcc ht)).trans (um_sub hy hx)) hx⟩
  small := fun hx hy => um_sub hx hy

namespace Motif.Good

lemma width_pos (h : M.Good T w) : 0 < w := (h.arena.good zero_phase).time_pos

lemma width_le (h : M.Good T w) : w ≤ 1 := (h.arena.good zero_phase).time_le

lemma dip_le (h : M.Good T w) (t) : ‖M.dip t‖ ≤ 1 :=
  (norm_mono (h.bounds t).1 (h.bounds t).2).trans_eq (norm_one)

open Metric

lemma dip_map (h : M.Good T w) : DiscMap 𝓡 univ (closedBall 0 w) M.dip 1 :=
  fun t _ _ hv => (h.disc (.line t (mem_closedBall_zero_iff.mp hv))).bdisc fun _ _ => dip_le h _

lemma regular_dip (h : M.Good T w) : Regular M.dip :=
  (dip_map h).regOn (.univ_closedBall h.width_pos) h.ni

lemma jet_dip (h : M.Good T w) (t) : JetBound (closedBall 0 w) M.dip t 1 :=
  (dip_map h).cjet (.univ_closedBall h.width_pos) h.ni (mem_univ _)

lemma small_stress (h : M.Good T w) (hd : d.OK) (t) : ‖M.stress d t‖ ≤ dn (-1e5) :=
  um_sub hd.base (um_mul_left (h.dip_le t) hd.cut)

lemma good_drive (h : M.Good T w) (hd : d.OK) (k) : (M.drive d).Good T k where
  good := fun {t} _ => (h.arena.scene (mem_univ t)).stage (small_stress h hd t)
  family := {
    stress := (NearlyInternalOn.const d.base).sub
      ((h.ni.mono (subset_univ k)).mul (NearlyInternalOn.const d.cut))
    pos := h.arena.family.f.comp
      ((NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd.snd)
      (fun _ hx => ⟨⟨hx.2.1, trivial⟩, trivial⟩)
  }
  clock := .const _
  small := fun _ => hd.clock

lemma fluent [HarmCol] (h : M.Good T w) (d : Dial) :
    (M.drive d).Fluent T dates w where
  pos := width_pos h
  mem := fun ht hr => um_add ht (hr.le.trans h.width_le)
  stage := fun {t _} _ hr =>
    h.arena.plot (.affine t hr)
      ((Disc.const _).sub ((h.disc (.affine t hr)).mul (.const _)))
  clock := fun _ _ => .const _

variable [DriveAPI] [DynamicAPI]

lemma follows (h : M.Good T w) (hd : d.OK) (hs : s.Good T) :
    Tracks T s (M.drive d) dates (M.run d T s) ∧
      EqOn (M.run d T s tEnd) s.initial T.dom :=
  tracks_follow short_dates (good_drive h hd dates) straight_date
    ⟨h.ready, hs, by rw [sub_self]; exact (localBox h.ready hs).zero⟩

lemma tracks (h : M.Good T w) (hd : d.OK) (hs : s.Good T) :
    Tracks T s (M.drive d) dates (M.run d T s) :=
  (h.follows hd hs).1

lemma straight (h : M.Good T w) (hd : d.OK) (hs : s.Good T) :
    EqOn (M.run d T s tEnd) s.initial T.dom :=
  (h.follows hd hs).2

lemma straight_symm (h : M.Good T w) (hd : d.OK) (hs : s.Good T) (g : O2) :
    EqOn ((M.run d T s tEnd).orient g) (M.run d T s tEnd) T.dom := by
  intro x hx
  have hy : (x.1, g⁻¹.act x.2) ∈ T.dom := ⟨hx.1, (space_act _).mpr hx.2⟩
  have f := (follows h hd hs).2
  unfold State.orient
  rw [f hy, f hx]
  exact congrFun (orient_initial hs g) x

end Motif.Good

open Motif.Good in
/-- Analytic dependence through the solution on any one motif. -/
lemma plot_run [DriveAPI] [DynamicAPI]
    {d : 𝓡 → Dial} {T : 𝓡 → Tube} {s : 𝓡 → Straight}
    (e : ∀ z, ‖z‖ < 1 → (T z).R = (T 0).R)
    (h : ∀ z, ‖z‖ < 1 → M.Good (T z) w)
    (hd : ∀ z, ‖z‖ < 1 → (d z).OK)
    (hs : ∀ z, ‖z‖ < 1 → (s z).Good (T z))
    (dp : Dial.Plot d) (sp : Straight.Plot s) :
    ∀ t ∈ dates, Sig.Plot (T 0).dom (fun z => M.run (d z) (T z) (s z) t) := by
  refine plot_tracks (p := fun z => M.drive (d z)) (X := fun z => M.run (d z) (T z) (s z))
    e short_dates (fun z hz => good_drive (h z hz) (hd z hz) dates)
    (fun z hz => (follows (h z hz) (hd z hz) (hs z hz)).1)
    sp ?_ (fun _ _ => dp.clock) straight_date ?_
  · intro t _
    exact { stress := dp.base.sub ((Disc.const (M.dip t)).mul dp.cut)
            pos := fun _ => .const _
            pair := fun _ _ _ _ => rfl }
  · intro x hx
    refine (plot_initial sp x hx).congr fun z hz => ((follows
      (h z hz) (hd z hz) (hs z hz)).2 ?_).symm
    unfold Tube.dom Tube.space
    rw [e z hz]
    exact hx

/-! ## Affine replay and the solo dynamics -/

lemma Dial.OK.solo (hd : d.OK) : d.solo.OK where
  clock := um_mul_left norm_loopScale_lt.le hd.clock
  base := hd.base
  cut := (norm_zero.trans_le (Real.exp_pos _).le)

namespace Scheduling

section
variable {a d t : 𝓡} {P : Play}

omit p

lemma arg : -a / d + d⁻¹ * t = (t - a) / d := by
  rw [neg_div, mul_comm, ← div_eq_mul_inv, neg_add_eq_sub, ← sub_div]

lemma at_stamp (hd : d ≠ 0) (u) : -a / d + d⁻¹ * (a + u * d) = u := by
  rw [arg, add_sub_cancel_left, mul_div_cancel_right₀ _ hd]

lemma fit_rest {e} (h : P.Rest ((t - a) / d) e) : (fit P a d).Rest t e :=
  .inTime (by rwa [arg])

include p in
lemma near_of_date {r} (hd : d ≠ 0) (h : schedWidth ≤ legWidth * ‖d‖)
    (ht : ‖t - (a + d * r)‖ < schedWidth) :
    ‖(t - a) / d - r‖ < legWidth := by
  rw [← sub_sub] at ht
  rw [div_sub' hd, norm_div]
  exact (div_lt_iff₀ (norm_pos_iff.mpr hd)).mpr (ht.trans_le h)

end

def bare (P : 𝓡 → Play) : Motif := ⟨P, fun _ => 0⟩

lemma good_bare {w P} (r : T.Ready) (h : Arena T P univ w) : (bare P).Good T w :=
  ⟨r, h, fun _ => ⟨le_rfl, zero_le_one⟩, .const _, fun _ => .const _⟩

end Scheduling

open Scheduling

lemma Kit.Nice.solo (k : K.Nice T) : K.solo.Good T legWidth :=
  good_bare k.ready k.loop

/-- Read a slice where a loop is playing as evolution on the solo loop,
by matching drives after affine time change and orienting back.
This restores its native unit of time; hence also a factor on the clock
(in `Dial.solo`); no dip during this slice. -/
lemma Visit.tracks_solo [DriveAPI] {a b} {g : O2} (v : Visit K M a b g)
    (h : M.Good T w) (hd : d.OK) {X}
    (hx : Tracks T s (M.drive d) (Icc a b) X) :
    Tracks T s (K.solo.drive d.solo) (Icc 0 K.dur)
      (fun u => (X (a + loopScale * u)).orient g⁻¹) := by
  simp_rw [mul_comm loopScale]
  have m : MapsTo (fun u => a + u * loopScale) (Icc 0 K.dur) (Icc a b) := by
    rw [v.stop, mul_comm loopScale]
    exact fun _ hu => ⟨le_add_of_nonneg_right (mul_nonneg hu.1 loopScale_pos.le),
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hu.2 loopScale_pos.le)⟩
  have d' := good_affine (h.good_drive hd _) m norm_loopScale_lt.le
  refine tracks_match (good_orient h.ready d' g⁻¹) (tracks_orient d' (tracks_affine hx m) g⁻¹) ?_
  intro t ht
  have ht' := m ht
  refine ⟨?_, ?_, rfl⟩
  · intro x hx
    change g⁻¹.act ((M.play x.1).f (a + t * loopScale) (g⁻¹⁻¹.act x.2)) = (K.loop x.1).f t x.2
    rw [(v.play hx.1 ht').f, Play.conj_f, O2.inv_act_cancel, inv_inv, O2.inv_act_cancel]
    simp only [fit, Play.inTime, at_stamp loopScale_pos.ne']
  · change d.base - M.dip (a + t * loopScale) * d.cut = d.base - 0 * 0
    rw [v.dip ht', zero_mul, zero_mul]

namespace Scheduling

open TwoRegionControl

/-! ## Widths and timing -/

omit [Scale] in
lemma width_sched_pos : 0 < schedWidth := Real.exp_pos _
omit [Scale] in
lemma width_leg_pos : 0 < legWidth := Real.exp_pos _
lemma sched_leg [FarApart] : schedWidth ≤ legWidth :=
  schedWidth_le.trans (mul_le_of_le_one_right width_leg_pos.le norm_loopScale_lt.le)

lemma leg_loop [FarApart] : legWidth < ‖loopScale‖ := by trop [norm_loopScale]

section
omit p

lemma lt_straight {x : 𝓡} (h : ‖x - tReset‖ < 1) : x < tEnd :=
  (sub_lt_sub_iff_right tReset).mp
    (col_lt (by norm_num [tEnd, tReset]) (h.trans_eq norm_end_sub.symm))

lemma norm_left {x : 𝓡} (h : ‖x - tReset‖ < 1) : ‖tEnd - x‖ = 1 := by
  rw [← sub_sub_sub_cancel_right tEnd x tReset,
    um_sub_eq_left (h.trans_eq norm_end_sub.symm), norm_end_sub]

end

lemma start_near (k : K.Timing) : ‖K.start - tReset‖ < 1 := by
  unfold Kit.start
  rw [sub_right_comm]
  trop [k.near, k.norm, norm_loopScale_lt]

lemma start_mem (k : K.Timing) : K.start ∈ dates :=
  um_pass (um_symm (norm_left (start_near k)).le) straight_date

/-! ## Motif operations -/

variable {N : Motif} {t : 𝓡}

/-- Agreement at one time. -/
structure Same (M N : Motif) (t : 𝓡) : Prop where
  dip : M.dip t = N.dip t
  play {δ} : δ ∈ phases → (M.play δ).Same (N.play δ) t

lemma same_of_rest {w e}
    (g : M.Good T w) (h : N.Good T w) (l : M.Rest t e) (r : N.Rest t e) : Same M N t :=
  ⟨l.dip.trans r.dip.symm, fun hd =>
    (g.arena.good hd).same_rest (h.arena.good hd) (l.play hd) (r.play hd)⟩

omit p in
lemma Same.rest {e} (h : Same M N t) (r : N.Rest t e) : M.Rest t e :=
  ⟨h.dip.trans r.dip, fun hd => (h.play hd).rest (r.play hd)⟩

/-- Time substitution, new `t` corresponds to old `a + b*t`. -/
def affine (M : Motif) (a b : 𝓡) : Motif where
  play δ := (M.play δ).inTime a b
  dip t := M.dip (a + b * t)

/-- Reorient a motif. -/
def orient (M : Motif) (g : O2) : Motif where
  play δ := (M.play δ).conj g
  dip := M.dip

lemma orient_good [Play.Laws] [DynamicAPI] {w} (h : M.Good T w) (g : O2) :
    (orient M g).Good T w :=
  { h with
    arena := {
      good := fun hd => (h.arena.good hd).conj g norm_one
      family := Play.family_conj h.arena.family (.const g) (.const 1) (fun _ _ => norm_one)
      scene := fun ht => (h.arena.scene ht).conj h.ready g } }

section
omit p

lemma orient_one [Play.Laws] (M : Motif) : orient M 1 = M := by
  simp [orient, Play.conj_one]

lemma orient_rest [Play.Laws] {e} (h : M.Rest t e) (g : O2) :
    (orient M g).Rest t (fun x => g.act (e (g⁻¹.act x))) :=
  ⟨h.dip, fun hd => by simpa using! (h.play hd).conj g 1⟩

lemma orient_rest_id [Play.Laws] (h : M.Rest t id) (g : O2) :
    (orient M g).Rest t id := by simpa using! orient_rest h g

lemma same_conj {P Q : Play} (h : P.Same Q t) (g : O2) :
    (P.conj g).Same (Q.conj g) t := by
  simp only [Play.Same, Play.conj, h.f, h.b, h.cmd, and_self]

end

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {S : Set I}

/-- Near-internal motif family, total in time and for good phases. -/
structure Family (P : I → Motif) (S : Set I) : Prop where
  play : Play.Family (fun p : 𝓡 × I => (P p.2).play p.1) ((phases ×ˢ S) ×ˢ univ)
  dip : NearlyInternalOn (fun x => (P x.1).dip x.2) (S ×ˢ univ)

lemma family_const {w} (h : M.Good T w) : Family (fun _ => M) S where
  play := h.arena.family.reindex NearlyInternalOn.id.fst fun _ h => h.1
  dip := h.ni.after NearlyInternalOn.id.snd

section
omit p

lemma Family.affine_time {P : I → Motif} (h : Family P S)
    {a b : I → 𝓡} (ha : NearlyInternalOn a S) (hb : NearlyInternalOn b S) :
    Family (fun i => affine (P i) (a i) (b i)) S where
  play := Play.family_inTime h.play
    ha.liftRight hb.liftRight
  dip := h.dip.comp (NearlyInternalOn.id.fst.prod
    (ha.liftLeft.add (hb.liftLeft.mul NearlyInternalOn.id.snd)))
    fun _ hx => ⟨hx.1, trivial⟩

lemma Family.oriented [Play.Laws] {P : I → Motif} (h : Family P S)
    {g} (hg : NearlyInternalOn g S) : Family (fun i => orient (P i) (g i)) S where
  play := Play.family_conj h.play hg.liftRight (.const 1) (fun _ _ => norm_one)
  dip := h.dip

omit [Scale] in
lemma select {Y : Type} {Y₀} [Model Y Y₀] (g : Model.Germ Y)
    {b : I → Bool} {f : Bool → I → Y} (hb : NearlyInternalOn b S)
      (h : ∀ c, NearlyInternalOn (f c) S) :
    NearlyInternalOn (fun i => f (b i) i) S :=
  hb.bool_cases g fun c => ((h c).mono (fun _ hx => hx.1)).congr (fun x hx => by rw [hx.2])

lemma family_select {b : I → Bool} {P : Bool → I → Motif}
    (hb : NearlyInternalOn b S) (h : ∀ c, Family (P c) S) :
    Family (fun i => P (b i) i) S where
  play := by
    have hc := (hb.liftRight (s := phases)).liftLeft (t := (univ : Set 𝓡))
    have hf := hc.liftLeft (t := (univ : Set AsymptoticVector3))
    exact ⟨select .mv hf (fun c => (h c).play.f),
      select .mv hf (fun c => (h c).play.b), select .mv hc (fun c => (h c).play.cmd)⟩
  dip := select .mv hb.liftLeft (fun c => (h c).dip)

end

/-! ## Splicing motifs -/

def splice (A : Timeline) (P : Hyper ℕ → Motif) : Motif where
  play δ := Play.splice A (fun i => (P i).play δ)
  dip t := (P (A.idx t)).dip t

/-- When the slot motifs can be spliced. The plays must agree in collars,
and so must the dips. Family regularity (near-internality) is joint even
in the hypernatural index. -/
structure Sequence (T : Tube) (A : Timeline) (P : Hyper ℕ → Motif) : Prop where
  fits : A.Fits schedWidth
  good {i} : i < A.n → (P i).Good T schedWidth
  family : Family P (Iio A.n)
  seam {i} : i + 1 < A.n → ∀ t, ‖t - A.t (i + 1)‖ < schedWidth → Same (P i) (P (i + 1)) t

namespace Sequence

variable {A : Timeline} {P : Hyper ℕ → Motif} (h : Sequence T A P)
include h

lemma matches_play {δ} (hd : δ ∈ phases) :
    Play.Matches A (fun i => (P i).play δ) schedWidth :=
  fun _ hi t ht => (h.seam hi t ht).play hd

lemma agree {j} (hj : j < A.n) (hj' : t ∈ thicken schedWidth (A.row j)) :
    Same (splice A P) (P j) t where
  play := fun hd => Play.splice_same h.fits (h.matches_play hd) hj hj'
  dip := h.fits.idx_eq_row (fun i => (P i).dip t) (fun _ hi ht => (h.seam hi t ht).dip) hj hj'

lemma good_splice : (splice A P).Good T schedWidth where
  ready := (h.good A.pos).ready
  arena := {
    good := fun {δ} hd => Play.good_splice h.fits (fun _ hi => (h.good hi).arena.good hd)
      (h.family.play.reindex ((NearlyInternalOn.const δ).prod NearlyInternalOn.id)
        (fun _ hi => ⟨hd, hi⟩))
      (h.matches_play hd)
    family := Play.family_splice A (P := fun δ i => (P i).play δ) h.family.play fun _ hd _ hi =>
      h.matches_play hd _ hi _ (by simpa using width_sched_pos)
    scene := fun {t} _ =>
      Scene.congr ((h.good (A.idx_lt t)).arena.scene (mem_univ t)) fun _ => rfl }
  bounds t := (h.good (A.idx_lt t)).bounds t
  ni := by
    refine A.niOn_idx_row (f := fun i t => (P i).dip t) NearlyInternalOn.id ?_ ?_
    · exact h.family.dip.mono (fun _ hx => ⟨hx.1, trivial⟩)
    · intro i hi t _ ht
      exact (h.seam hi t (by simpa [show t = _ from ht] using width_sched_pos)).dip
  disc := by
    intro t p hp
    refine ((h.good (A.idx_lt t)).disc hp).congr fun z hz =>
      (h.agree (A.idx_lt t) ⟨_, A.row_idx t, hp.lt width_sched_pos hz⟩).dip.symm

end Sequence

/-! ## Joining legs -/

section

variable {a b c d : 𝓡} {x y z : AsymptoticVector3 → AsymptoticVector3}

omit p in
lemma onLeft {w} (h : Fringe w t a) (hw : 0 < w) :
    t ∈ thicken w (Iic a) :=
  (mem_thicken_Iic' hw).mpr h

omit p in
lemma onRight {w} (h : Fringe w a t) (hw : 0 < w) :
    t ∈ thicken w (Ici a) :=
  (mem_thicken_Ici' hw).mpr h

/-- A leg on [a,b], with guarded rests. -/
structure Leg (T : Tube) (a b : 𝓡)
    (x y : AsymptoticVector3 → AsymptoticVector3) (P : 𝓡 → Play) : Prop where
  lt : a < b
  arena : Arena T P univ schedWidth
  start {δ t} : δ ∈ phases → Fringe schedWidth t a → (P δ).Rest t x
  stop {δ t} : δ ∈ phases → Fringe schedWidth b t → (P δ).Rest t y

variable {P Q : 𝓡 → Play} {δ : 𝓡}
variable (h : Leg T a b x y P) (k : Leg T b c y z Q)
include h k

lemma Leg.seam (hd : δ ∈ phases) (t) (ht : ‖t - b‖ < schedWidth) : (P δ).Same (Q δ) t :=
  (h.arena.good hd).same_rest (k.arena.good hd) (h.stop hd (.ball' ht)) (k.start hd (.inr ht))

lemma Leg.left (hd : δ ∈ phases) (ht : Fringe schedWidth t b) :
    (Play.cut b (P δ) (Q δ)).Same (P δ) t :=
  Play.cut_left_near (h.seam k hd) (onLeft ht width_sched_pos)

lemma Leg.right (hd : δ ∈ phases) (ht : Fringe schedWidth b t) :
    (Play.cut b (P δ) (Q δ)).Same (Q δ) t :=
  Play.cut_right_near (h.seam k hd) (onRight ht width_sched_pos)

lemma Leg.concat :
    Leg T a c x z (fun δ => Play.cut b (P δ) (Q δ)) where
  lt := h.lt.trans k.lt
  start := fun hd ht => (h.left k hd (ht.trans_le h.lt.le)).rest (h.start hd ht)
  stop := fun hd ht => (h.right k hd (ht.of_le k.lt.le)).rest (k.stop hd ht)
  arena := {
    good := fun hd => (h.arena.good hd).cut (k.arena.good hd) (h.seam k hd)
    family := Play.family_cut h.arena.family k.arena.family fun _ hd =>
      h.seam k hd _ (by simpa using width_sched_pos)
    scene := by
      intro t _
      rcases le_or_gt t b with e | e
      · exact (h.arena.scene (mem_univ t)).congr fun _ => (Play.cut_left_full _ _ e).f.symm
      · exact (k.arena.scene (mem_univ t)).congr fun _ => (Play.cut_right_strict _ _ e).f.symm }

end

omit p in
lemma shift_fit (P : Play) (a b d : 𝓡) :
    (fit P b d).inTime (-a) 1 = fit P (a + b) d := by
  unfold fit Play.inTime
  have e (t) : -b / d + d⁻¹ * (-a + 1 * t) = -(a + b) / d + d⁻¹ * t := by ring
  simp only [e, one_smul]

omit p in
lemma shift_cut (P Q : Play) (a b : 𝓡) :
    (Play.cut b P Q).inTime (-a) 1 = Play.cut (a + b) (P.inTime (-a) 1) (Q.inTime (-a) 1) := by
  unfold Play.cut Play.inTime
  simp only [one_mul, neg_add_le_iff_le_add, one_smul]

/-! ## Playing in allotted time -/

/-- Duration outweighing the time for a launch loop. -/
structure Long (d : 𝓡) : Prop where
  pos : 0 < d
  large : ‖loopScale‖ < ‖d‖
  small : ‖d‖ ≤ 1

variable {P : 𝓡 → Play} {a d : 𝓡}

variable [FarApart]

lemma arena_fit [Play.Laws] (g : Arena T P univ legWidth)
    (a) (large : ‖loopScale‖ ≤ ‖d‖) :
    Arena T (fun δ => fit (P δ) a d) univ schedWidth where
  good := fun hd => (g.good hd).inTime _ width_sched_pos sched_leg (by trop [large, norm_loopScale])
  family := Play.family_inTime g.family (.const _) (.const _)
  scene := fun {t} _ =>
    Scene.congr (g.scene (mem_univ (-a / d + d⁻¹ * t))) (fun _ => rfl)

namespace Long

variable (h : Long d)
include h

lemma wide : schedWidth ≤ ‖d‖ := sched_leg.trans (leg_loop.trans h.large).le

omit [FarApart] in
lemma inc (a) : a < a + d := lt_add_of_pos_right _ h.pos

lemma left (ht : Fringe schedWidth t a) : (t - a) / d ≤ 1 / 4 := by
  rw [div_le_iff₀ h.pos, sub_le_iff_le_add']
  exact (ht.upper (lt_add_of_pos_right _ (mul_pos (by norm_num) h.pos))
    (by rw [add_sub_cancel_left]; trop [h.wide])).le

lemma right (ht : Fringe schedWidth (a + d) t) : 3 / 4 ≤ (t - a) / d := by
  rw [le_div_iff₀ h.pos, le_sub_iff_add_le']
  refine (ht.lower (add_lt_add_right (mul_lt_of_lt_one_left h.pos (by norm_num)) a) ?_).le
  rw [add_sub_add_left_eq_sub, show d - 3 / 4 * d = d / 4 by ring]
  trop [h.wide]

variable [Play.Laws] {U : Play} {x y : AsymptoticVector3 → AsymptoticVector3}
variable (g : Arena T (fun _ => U) univ legWidth)
variable (st : ∀ {t}, t ≤ 1 / 4 → U.Rest t x) (e : ∀ {t}, 3 / 4 ≤ t → U.Rest t y)
include g st e

lemma forward (a) : Leg T a (a + d) x y (fun _ => fit U a d) where
  lt := h.inc a
  arena := arena_fit g _ h.large.le
  start := fun _ ht => fit_rest (st (h.left ht))
  stop := fun _ ht => fit_rest (e (h.right ht))

lemma reverse (a) : Leg T a (a + d) y x (fun _ => fit U (a + d) (-d)) := by
  have eq (t) : (t - (a + d)) / (-d) = 1 - (t - a) / d := by
    rw [div_neg, ← sub_sub, sub_div, div_self h.pos.ne', neg_sub]
  refine ⟨h.inc a, arena_fit g _ ((norm_neg d).symm ▸ h.large.le), ?_, ?_⟩
  · refine fun _ ht => fit_rest (e ?_)
    rw [eq, le_sub_comm]
    exact (h.left ht).trans (by norm_num)
  · refine fun _ ht => fit_rest (st ?_)
    rw [eq, sub_le_comm]
    exact le_trans (by norm_num) (h.right ht)

end Long

end Scheduling
end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
