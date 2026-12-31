module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Channel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEAttach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Collar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMargin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Echo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Drum.Seam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CanonicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Stability
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPersist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthVariationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPara
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension

/-!
# Marked trials

Geometry near the raw metric, and how to get all rendering
hypotheses once we have the cusp packets at these trials.

1. `Rolls` = convergence of audition takes. Along such convergence,
   we have convergence of marks and thus of the linearized rate read.
   `Start` = convergence to raw (`first`), without assuming trial
   validity. Along starts we do have auditions: make trial wing
   geometry (stitch and persist); optical unique mark and red damping.
   We also check how perturbation for exterior attachment follows once
   we have solutions. Finally test raw transversality by approximating
   low residual targets of the form `D u` by smooth targets; mark read convergence
   lets us compare rates with raw even though the metric representatives
   need not agree globally.
2. Canonical slots at any audition. Gives good trials for radial crossing;
   also slots convergence and linearity even for the pinned linearization.
3. Linear seam: each audition satisfies the Echo hypotheses. We get
   high inverse (zone) near raw (choice of pitch), with the usual
   estimates and rough surjectivity. With `Sound` (cusp hypotheses)
   therefore packet density; can feed it all to the abstract rendering
   setup (`Near`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render

noncomputable section
open scoped Factory
set_option autoImplicit false
open scoped Accelerate FastAdditive

section

open Set Cyl ER Filter Topology

variable {k : ℕ∞} {F : Factory} {a : Take F}

lemma small_tube : Cyl.tube 0.3 ⊆ Cyl.tube 1 := fun _ h => (tube_mem.mp h).trans (by norm_num)

theorem mark_reg {f : TenF} (hf : COn k f (Cyl.tube 1)) :
    COn k (tensor f) (Cyl.tube 0.3) :=
  fun _ hx => ((TubeCv.fixed hf).tensorCv _ _ cv_const (.all (small_tube hx))).reg

theorem mark_cv {f : ℋ TenF} {g} (h : TubeCv k f g) :
    MarkCv k (tensor f) (tensor g) :=
  fun x y hx he => h.tensorCv x y hx (he.mono fun t => small_tube t)

namespace Take

variable {z : ℋ (Take F)}

abbrev metric (a : Take F) := tensor a.lab

theorem Audition.markDomain (ha : a.Audition) : MarkDomain a.metric F.L :=
  ha.wing.choose_spec.markDomain (by bill F)

theorem Audition.mark (ha : a.Audition) : IsMark a.metric F.L a.mark :=
  ha.wing.choose_spec.mark

theorem Audition.unique (ha : a.Audition) {n} (hn : IsMark a.metric F.L n) : a.mark = n :=
  ha.wing.choose_spec.mark_unique (by bill F) hn

theorem mark_near {g : TenF} {m : Mark} (dom : MarkDomain (tensor g) F.L)
    (hm : IsMark (tensor g) F.L m) (hz : Ev z.Audition) (hc : TubeCv 3 z.lab g) :
    MarkNear F.L z.metric z.mark (tensor g) m := by
  obtain ⟨n, h⟩ := exists_mark_near dom hm (by evt [hz]; exact hz.markDomain) (mark_cv hc)
  exact ⟨dom, h.domain, h.metric, hm, by evt [hz]; exact hz.mark, h.init.congr_ev (by
    evt [hz, h.mark] with ha hn
    rw [ha.unique hn])⟩

theorem read_cv {g : TenF} {m : Mark}
    (h : MarkNear F.L z.metric z.mark (tensor g) m)
    {u : ℋ (Reel IdS)} {f} (hu : Scenes F.L 2 (decode u) f) :
    Cv (z.d.read u) (linRates (tensor g) F.L m (tensor f)) :=
  h.linRates_cv (by evt [hu.ev] with hu; exact mark_reg hu.reg) (mark_cv hu.cv)

/-- Convergence (as metric and environment paths), within auditions. -/
structure Rolls (z : ℋ (Take F)) (a : Take F) : Prop extends Con z a where
  last : a.Audition
  late : Ev z.Audition

theorem Audition.rolls (ha : a.Audition) : Rolls a a := ⟨ha.fixed, ha, Ev.const_iff.mpr ha⟩

theorem Rolls.near (h : Rolls z a) : MarkNear F.L z.metric z.mark a.metric a.mark :=
  mark_near h.last.markDomain h.last.mark h.late (h.lab.cv.mono (by bill F))

theorem Rolls.rates (h : Rolls z a) : Cv z.v a.v := h.near.rates

/-- Linearized rate readout converges as we vary even the base trial.
Only low convergence needed for the input to the linearized readout. -/
theorem Rolls.read (h : Rolls z a) {u : ℋ (Reel IdS)} {v} (hu : F.studio.X₀.Con u v) :
    Cv (z.d.read u) (a.d.read v) :=
  read_cv h.near (hu.scenes_decode (k := 2) (by decide) (by norm_num))

theorem Audition.low_read (ha : a.Audition) : F.studio.X₀.Lin (Room.full _) a.d.read := by
  have reg u (h : F.studio.X₀.Has u) :=
    mark_reg (h.scene_decode (k := 2) (by decide) (by norm_num)).reg
  change F.studio.X₀.Lin _ (fun u => linRates a.metric F.L a.mark (tensor (decode u)))
  refine Room.lin_of_con (fun u v hu hv => ?_)
    (fun u v h => (Room.full _).con (ha.rolls.read h))
  rw [hu.decode_add hv (by norm_num)]
  exact linRates_add ha.mark ha.markDomain (reg u hu) (reg v hv)

end Take

/-! ## Fitting wings near the raw geometry

Stitch the decoded field to a nearby exterior via the collar construction
(no equation needed here), then apply geometric persistence to the pair.
-/

namespace Factory
variable (F)

theorem geo : StationGeo F.c.M F.c.α F.L F.b.G F.b.H F.b.mark :=
  F.raw.good.geometry.geo

theorem dom : MarkDomain (F.b.G .inner) F.L := F.geo.markDomain (by bill F)

end Factory

namespace Take

/-- Starting near raw, with no geometry yet assumed at these trials.
Allows smoothed environment as well as constant raw settings
(so we can treat the raw take itself by the same argument). -/
structure Start (z : ℋ (Take F)) : Prop extends Con z F.first where
  settings : Ev (F.par z.i = F.b.par) ∨ F.b.SmoothMove 1 (F.par z.i)

namespace Start
variable {z : ℋ (Take F)} (h : Start z)
include h

theorem plays : Ev z.Plays := F.first_play.continue_ev (F.studio.low.con h.work)

theorem lab_raw : TubeCv F.t z.lab (F.b.g .inner) :=
  tube_congr h.lab.cv (h.lab.ev.mono fun ha => ha.reg)
    (F.scene_raw.reg.lower (by bill F))
    (Ev.all (fun _ => rfl)) F.star_lab.symm

/-- Geometrical part of making an audition: fit wings, giving station
optics with our chosen mark, and rates in the window. -/
private theorem wing : ∃ w : ℋ Wings,
    Ev (z.optic w) ∧ Ev (|z.v.s - (F.r + 1/2)| < 1/10) := by
  -- Fit a nearby exterior.
  have per : Ev (Periodic z.lab F.L) := h.lab.ev.mono fun ha => ha.per
  obtain ⟨v, cv, hg⟩ := Collar.stitch (k := 4 * F.c.M)
    (F.geo.good.of_le (by bill F)) F.pos (F.raw.good.periodic .outer)
    F.first_play.scene.per per F.star_lab.symm
    (fun _ _ _ _ hx => h.work.jet_decode (by bill F) (by bill F) hx)

  let w : ℋ Wings := ⟨v, F.b.H⟩
  have good : Ev (Good (4*F.c.M) (z.bg w).G) := hg.mono fun p => p.1.of_le (by bill F)
  have periods : Ev (∀ s, Periodic ((z.bg w).G s) F.L) := by
    evt [per, hg]
    exact fun
      | .inner => Collar.per_tensor per
      | .outer => Collar.per_tensor hg.2
  have cmp (s) : MetCmp 11 ((z.bg w).G s) 0 (F.b.G s) := by
    cases s
    · exact (h.lab_raw.mono (by bill F)).met
    · exact (cv.tubeCv.mono (by bill F)).met

  -- Continue the mark and apply persistence.
  have dom : Ev (MarkDomain z.metric F.L) := by
    evt [good, periods]
    exact ⟨F.pos, periods .inner,
      fun x hx => (good.of_le (by bill F)).good .inner x (small_tube hx)⟩
  obtain ⟨m, hm⟩ := exists_mark_near F.dom F.geo.mark dom
    (mark_cv (h.lab_raw.mono (by bill F)))
  obtain ⟨hgeo, -⟩ := F.geo.perturb (by bill F) F.c.α_pos
    (Source.Config.EReady.alpha_lt F.c) good periods hm.mark hm.rates cmp

  -- Thus our epsilon choice of mark is this one.
  have e : Ev (m = z.mark) := by
    evt [hgeo]
    apply hgeo.mark_unique (by bill F)
    exact Classical.epsilon_spec (p := IsMark z.metric F.L) ⟨_, hgeo.mark⟩
  refine ⟨⟨w.outer, fun s => theHorizon s ((z.bg w).G s)⟩, ?_, ?_⟩
  · evt [hgeo, e]
    rw [e] at hgeo
    exact hgeo.toStationOpt
  have cv : Cv z.v F.b.v := hm.rates.congr_ev (by evt [e]; rw [e])
  exact cv.ev (Rates.window F.geo.rates.pos F.raw.good.geometry.rates)

/-- Takes near raw actually satisfy the audition geometry. -/
theorem audition : Ev z.Audition := by
  obtain ⟨w, hw, hr⟩ := h.wing
  have red := F.raw.good.trial (b' := z.bg w) (Ev.all rfl) hw hr
    (h.lab_raw.mono (by bill F)) h.settings
  evt [h.work.ev, h.plays, hw, hr, red] with hg hp hw hr red
  exact ⟨hg, hp.safe, ⟨_, hw⟩, hr, red⟩

theorem near : MarkNear F.L z.metric z.mark (F.b.G .inner) F.b.mark :=
  mark_near F.dom F.geo.mark h.audition (h.lab_raw.mono (by bill F))

end Take.Start

namespace Factory
variable (F)

theorem firstAlbum : F.first.Album := ⟨F.first_play, F.star_bg⟩

theorem firstStart : Take.Start F.first :=
  ⟨⟨(F.env_has _).const, (F.bg_work.has F.star_bg).const⟩, Or.inl (Ev.all F.zero)⟩

theorem firstAudition : F.first.Audition := Ev.const_iff.mp F.firstStart.audition

abbrev takes (g : ℋ (Reel IdS)) : ℋ (Take F) := ⟨F.index, g⟩

theorem start {g : ℋ (Reel IdS)} (hg : F.studio.X.Con g F.star) :
    Take.Start (F.takes g) :=
  ⟨⟨F.env_con, hg⟩, Or.inr (F.move.mono (by bill F))⟩

/-- For attaching an exterior once we have a rendered solution. -/
theorem perturb_master {g : ℋ (Reel IdS)} (hg : F.studio.X.Con g F.star)
    {p : ℋ Line} (hc : Ev ((F.takes g).Master p)) :
    F.b.Perturb F.c.W (F.par F.index) (decode g) (F.mark g) := by
  have h := F.start hg
  exact {
    move := F.move.mono (by bill F)
    periodic := h.lab.ev.mono fun q => q.per
    reg := h.lab.ev.mono fun q => q.reg.lower (by bill F)
    solves := hc.mono fun q _ hx => q.law_solves hx
    mark := h.near.mark
    metric := h.lab_raw.mono (by bill F)
    rates := h.near.rates
    squad := fun _ _ hx => h.near.squad hx }

end Factory

theorem Take.Start.rolls {z : ℋ (Take F)} (h : Start z) : Rolls z F.first :=
  ⟨h.toCon, F.firstAudition, h.audition⟩

end

section
namespace Factory

open Set Cyl ER Torus Wave Filter

/-! ## Low test for transversality -/

variable (F : Factory)

theorem star_extra : F.studio.Extra.Has F.star :=
  (F.scene_raw.enc F.pos (k := F.bg) (j := F.studio.k + 2) (by bill F)
    (by bill F)).lower le_rfl (by bill F)

theorem star_clear : F.band.Clear F.star :=
  ⟨F.first_play.base, cut_encode (F.scene_raw.reg.lower (by bill F))⟩

/-- Compatibility of our linear rate readout at the raw take with raw
transversality data. We may have different representatives of the metric,
but the constant raw take is also a start: just use mark convergence between
the representatives. -/
theorem first_read {w} (hw : F.studio.X₀.Has w) {g : TenF} (e : EqOn (decode w) g (Cyl.tube 1)) :
    F.first.d.read w = linRates (F.b.G .inner) F.L F.b.mark (tensor g) := by
  have h := Take.read_cv F.firstStart.near (u := w)
    (hw.const.scenes_decode (k := 2) (by decide) (by norm_num))
  exact (tendsto_nhds_unique cv_const h).trans
    (linRates_congrOn F.geo.mark (fun x hx => congrArg unpack (e (small_tube hx))))

def Test (w : Reel IdS) (v : Rates) :=
  F.studio.X₀.Has w ∧ F.band.Trace 40 w ∧ F.first.d.read w = v

private theorem try_smooth {f : TenF} (hf : Scene F.L ⊤ f) (v : Rates) :
    ∃ w, F.Test w v ∧ F.first.d.W w - F.first.d.D w = encode f := by
  obtain ⟨u, hreg, hper, eq, er⟩ := F.raw.transverse f hf.reg hf.per v
  have hu : Scene F.L 60 u := ⟨hper, hreg⟩
  have hj := hu.lower (m := 2) (by decide)
  have e := decode_encode hj.reg
  have h : (reel F.L 5 40).Has (encode u) := by
    exact_mod_cast hu.enc F.pos (k := 40) (j := 5) (by decide) (by decide)
  have hw : F.studio.X₀.Has (encode u) := h.lower le_rfl (by norm_num)
  have hc : F.band.Clear (encode u) :=
    ⟨F.studio.base_low.has hw, cut_encode hj.reg⟩
  refine ⟨_, ⟨hw, hc.trace (h.lower (by decide) le_rfl), (F.first_read hw e).trans er⟩, ?_⟩
  apply F.first_play.lin_force hw (F.scene_raw.lower (by bill F)) hj F.star_lab e
  rw [F.first_law]; exact fun _ hx => eq _ hx

private theorem try_reel {u} (hu : ∀ j s, (reel F.L j s).Has u) (v : Rates) :
    ∃ w, F.Test w v ∧ F.first.d.W w - F.first.d.D w = F.band.cut u := by
  have h (k : ℕ) := (hu k (k + 2)).scene_decode le_rfl le_rfl
  have hf : Scene F.L ⊤ (decode u) := by
    refine ⟨(h 0).per, fun x hx => contDiffAt_infty.mpr (fun n => ?_)⟩
    exact_mod_cast (h n).reg x hx
  rw [← show encode (decode u) = F.band.cut u from
    encode_of_eq (fun t => (hu 0 2).slice t) (eqOn_refl _ _)]
  exact F.try_smooth hf v

/-- Raw transversality testing, in the form needed for `Score.Raw`: `D u`
is approximated by residuals `(W − D) w` with any prescribed rate readout
on w. Approximate the target by smooth reels, using that the target is already
projected to the cylinder (`cut`), and appeal to the raw hypothesis on
smooth cylinder targets. -/
theorem test (u v) (hu : F.studio.X₀.Has u) :
    ∃ w : ℋ (Reel IdS), Ev (F.Test w v) ∧
      (reel F.L 3 (40 - 1)).Con (F.first.d.W w - F.first.d.D w) (F.first.d.D u) := by
  have hd : (reel F.L 3 (40 - 1)).Has (F.first.d.D u) :=
    ((F.firstAlbum.lin le_rfl (by bill F)).has hu).lower (by decide) (by bill F)
  obtain ⟨z, hz, he⟩ := smooth_cycle (Wave.Acc IdS) F.pos hd
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp (he.mono fun h => F.try_reel h v)
  exact ⟨w, hw.mono fun h => h.1, ((F.band.cut_lin _ _).con hz).congr
    (hw.mono fun h => h.2.symm) (F.first_play.cut_D hu)⟩

end Factory
end

/-!
## Canonical slots
-/

section

open Set Cyl ER Filter Source

theorem core_subset : Cyl.tube 0.35 ⊆ Cyl.tube 1 := fun _ h => (tube_mem.mp h).trans (by norm_num)

namespace Take
variable {F : Factory} {a : Take F} {k : ℕ∞}

theorem Plays.coreMedium (ha : a.Plays)
    (hr : COn k a.lab (Cyl.tube 1)) (hb : k ≤ F.wall) :
    Medium k a.ice a.lab F.L :=
  ⟨F.pos, ha.scene.per, ha.scene_ice.per,
    fun _ hx => ha.temporal (core_subset hx),
    fun _ hx => hr _ (core_subset hx),
    fun _ hx => (ha.scene_ice.reg _ (core_subset hx)).lower hb⟩

namespace Audition
variable (ha : a.Audition)
include ha

theorem source : Source.Good F.c a.v := by
  refine ⟨ha.wing.choose_spec.rates, by bill F, by bill F, ?_⟩
  have q : F.r < a.v.s := by linarith only [(abs_lt.mp ha.rates).1]
  exact lt_trans (by bill F) q

theorem slotMedia : Medium F.t a.ice a.lab F.L :=
  ha.plays.coreMedium ha.lab_scene.reg (by bill F)

/-- Canonical slot hypothesis: from trial medium, geometry and damping. -/
theorem canon : CanonBase F.c a.ice a.lab F.L a.mark := by
  obtain ⟨n, hn, hp, hd⟩ := ha.red.damp
  exact (ha.slotMedia.of_le (by bill F)).canonBase
    (fun _ hx => hd _ (core_subset hx)) (fun _ hx => hn _ (core_subset hx)) hp ha.mark ha.source

theorem normal : NormalSlots a.ice a.lab F.L a.mark a.slots := ha.canon.slots

theorem valid (t) : (a.slots t).Valid := ha.normal.frame.valid t

theorem usable (t) : Usable F.t a.ice a.lab a.v t (a.slots t) :=
  ha.slotMedia.usable ha.source t (ha.valid t)

theorem focus_eq (t) : F.focus a.x t = a.mark.x t := by
  unfold Mark.x
  rw [ha.normal.frame.tracks.ray t]
  rfl

theorem focus_in (t) : F.focus a.x t ∈ Cyl.tube 1 :=
  (ha.focus_eq t).symm ▸ small_tube (ha.mark.mem t)

end Audition

/-- Enough at the station for the augmented orbit. -/
theorem Master.slots_mid {p : Line} (ha : a.Master p) (t) :
    CAt (7 * F.r / 10 : ℕ) a.slots t := by
  apply CAt.lower (ha.canon.slots_reg (k := 7 * F.r / 10) _ t) (by bill F)
  exact ha.plays.coreMedium (fun x _ => (ha.cAt x).lower (by bill F))
    (by bill F)

end Take

/-- Room for variations used in matching to augmented control.
The control problem gives these actors but doesn't immediately give the
high regularity X used for rendering. -/
abbrev Factory.actors (F : Factory) :=
  reel (ι := IdS) F.L (2 * F.c.W) ((2 * F.c.W : ℕ) : ℝ)

variable {F : Factory} {u v : Reel IdS}

theorem Factory.actor (F : Factory) : F.studio.X.Lin F.actors (fun u => u) :=
  (Wave.Acc _).cycle_lower _ (by bill F) (by bill F)

theorem Factory.actor_low (F : Factory) : F.actors.Lin F.studio.X₀ (fun u => u) :=
  (Wave.Acc _).cycle_lower _ (by bill F) (by bill F)

theorem Room.Has.actor_scene (hu : F.actors.Has u) : Scene F.L F.c.W (decode u) :=
  hu.scene_decode (by bill F) (by bill F)

theorem Room.Has.actor_core (hu : F.actors.Has u) :
    COn (F.c.arity + 3) (decode u) (Cyl.tube 0.35) :=
  fun _ hx => (hu.actor_scene.reg _ (core_subset hx)).lower (by bill F)

namespace Take
variable {a : Take F}

namespace Audition
variable (ha : a.Audition)
include ha

/-- Linearizing the slots in an actor direction (metric variation):
there's a unique choice of rate and slot variation, periodic with
homogeneous pins. The rate choice is precisely the linear mark readout. -/
theorem response_iff (hu : F.actors.Has u) (v ds) :
    SlotResponse a.ice a.lab a.v F.L a.slots (decode u) v ds ↔
      v = a.d.read u ∧ ds = a.dslots u :=
  ha.canon.response hu.actor_core hu.actor_scene.per v ds

theorem response (hu : F.actors.Has u) :
    SlotResponse a.ice a.lab a.v F.L a.slots (decode u) (a.d.read u) (a.dslots u) :=
  (ha.response_iff hu _ _).mpr ⟨rfl, rfl⟩

theorem dslots_add (hu : F.actors.Has u) (hv : F.actors.Has v) :
    a.dslots (u + v) = a.dslots u + a.dslots v := by
  unfold dslots Factory.dslots
  rw [hu.decode_add hv (by bill F)]
  exact ha.canon.dSlots_add hu.actor_core hu.actor_scene.per hv.actor_core hv.actor_scene.per

end Audition

namespace Rolls
variable {z : ℋ (Take F)} (h : Rolls z a) {t : ℋ ℝ} {r}
include h

private theorem canonCv :
    CanonCv F.c F.c.W z.ice z.lab F.L z.mark a.ice a.lab a.mark :=
  ⟨h.late.mono (fun hz => hz.canon), h.last.canon, h.rates, h.near.squad cv_const,
    fun y _ x he hx => (h.lab.cv x y hx (he.mono fun p => core_subset p)).lower (by bill F),
    fun y _ x he hx =>
      (h.ice h.last.plays x y hx (he.mono fun p => core_subset p)).lower (by bill F)⟩

theorem slots (ht : Cv t r) :
    CvJet F.c.W z.slots t a.slots r :=
  h.canonCv.slots ht

/-- Canonical convergence applies also to the response. W is
a common joint (space and time) regularity here and subsequently;
we have room even with the weaker `actors` input convergence. -/
theorem dslots {w : ℋ (Reel IdS)} (hw : F.actors.Con w u) (ht : Cv t r) :
    CvJet F.c.W (z.dslots w) t (a.dslots u) r :=
  h.canonCv.d_slots ht (hw.ev.mono fun p => p.actor_core)
    (hw.ev.mono fun p => p.actor_scene.per) hw.has.actor_scene.per
    (fun _ _ _ _ hx =>
      (hw.jet_decode (k := 2 * F.c.W - 2) (by bill F) (by bill F) hx).lower (by bill F))

end Rolls

theorem Audition.dslots_lin (ha : a.Audition) (t : ℝ) :
    F.actors.Lin (Room.full _) (fun u => a.dslots u t) :=
  Room.lin_of_con (fun _ _ hu hv => congrFun (ha.dslots_add hu hv) t)
    (fun _ _ h => (Room.full _).con (ha.rolls.dslots h cv_const).val)

theorem Audition.trial (ha : a.Audition) {w} (hw : a.optic w) :
    (a.trial w).Good where
  opt := hw
  source := ha.source
  rates := ha.rates
  metric := ha.lab_scene.reg.lower (by bill F)
  normal := ha.normal.frame
  periodic := ha.normal.periodic
  slots := fun _ _ => (ha.rolls.slots cv_const).reg
  wave := ha.wave_reg.lower (by bill F)
  wave_hyp := a.wave_hyp
  wave_space := ha.plays.wave_space
  wave_time := ha.plays.wave_time
  wave_eq := ha.plays.wave_eq

end Take
end

/-!
## Rolling the script: linear seam, requirements for sound
-/

open ER Cyl Wave Torus Set Filter

namespace Take
variable {F : Factory} {a : Take F}

namespace Audition
variable (ha : a.Audition)
include ha

theorem beat : F.drum.Valid a.wave := by
  refine ⟨F.pos, F.band.cover, F.band.cover.samples_self,
    ha.wave_reg.lower (by bill F), a.wave_hyp, ha.plays.wave_space, ha.plays.wave_time, ?_⟩
  have bar := (ha.wing.choose_spec.good.side .inner).barrier
    (q := a.wave.wp) (t := 0) (u := F.L)
    (fun _ hx => congrArg Prod.fst (ha.plays.wave_eq hx.2))
  exact bar.outflow unit_cylDomain (eqOn_refl _ _) fun t _ x k =>
    congrArg Prod.fst (ha.plays.wave_space t x k)

theorem drum : F.band.Ready a.wave := by
  refine ⟨ha.beat, ?_⟩
  change F.band.Compatible a.d.aPath
  rw [Take.d, F.score_coeff]
  exact ha.plays.coef

/-- Now all the optical seam results apply. -/
private theorem echo {w} (hw : a.optic w) : Echo F.drum (a.trial w) :=
  ⟨rfl, rfl, ha.trial hw, ha.red, ha.beat⟩

theorem decay {s} (hs : F.studio.high ≤ s) : F.drum.Decay a.wave s :=
  (ha.echo ha.wing.choose_spec).decay hs

end Audition

theorem Zone.high (ha : a.Zone) : F.band.High a.wave F.studio.high :=
  ⟨ha.drum, by bill F, ha.inverse⟩

theorem Zone.top (ha : a.Zone) : F.band.High a.wave F.studio.top :=
  ⟨ha.drum, by bill F,
    ha.beat.higher F.band.corr (ha.decay (by bill F)) (by bill F)
      (by bill F) ha.inverse⟩

namespace Rolls
variable {z : ℋ (Take F)} (h : Rolls z a)
include h

theorem jets100 : JetsCv 100 univ z.wave a.wave :=
  fun x he y hy hx => (h.jets x he y hy hx).lower (by bill F)

theorem beat : Ev (F.drum.Valid z.wave) := h.late.mono fun hz => hz.beat

/-- Persistence of invertibility at the high level. -/
theorem zone (ha : a.Zone) : Ev z.Zone := by
  obtain ⟨_, _, he⟩ := ha.beat.high_uniform F.band.corr (by bill F) h.beat h.jets100
    (ha.decay le_rfl) ha.inverse
  evt [h.late, he] with hz he
  exact ⟨hz, he.1⟩

/-- Uniform surjectivity at low levels. -/
theorem rough (ha : a.Zone) {r} (hr : 1 ≤ r) (hl : r ≤ F.studio.raw) :
    ∃ C, Ev (F.band.BoundLift z.wave r C) := by
  have nd := (ha.echo ha.wing.choose_spec).noDefect h.beat h.jets100 hr
    (hl.trans (by bill F))
  obtain ⟨C, _, he⟩ := ha.beat.rough F.band.corr h.beat h.jets100 hr
    (hl.trans (by bill F)) ha.inverse nd
  exact ⟨C, he⟩

end Rolls

theorem Zone.split (ha : a.Zone) : F.band.Split a.wave F.studio.raw := by
  obtain ⟨_, h⟩ := ha.rolls.rough ha (by bill F) le_rfl
  obtain ⟨j, _, hj⟩ := Ev.const_iff.mp h
  exact ⟨ha.drum, by bill F, j, hj⟩

end Take

/-- The pitch was chosen for high invertibility at precisely this take. -/
theorem Factory.firstZone (F : Factory) : F.first.Zone :=
  ⟨F.firstAudition, F.pitch_bij (F.firstAudition.beat.high_inverse
    (by bill F) (F.firstAudition.decay le_rfl))⟩

/-! ## Sound: what we need from cusp waves to render -/

/-- Interface to `Lines`. At auditions we want:
the cusp S and its wave residual W S converging per profile,
in subcritical and high regularity respectively; basic cutoff
and linearity facts about S; and a way to truncate the cusp at
each seam so `Trial.test` gives the jump (after projection),
with convergence of data and forcing as in `Band.Trunc`. -/
structure Factory.Sound (F : Factory) : Prop where
  cusp {z : ℋ (Take F)} {a} : Take.Rolls z a → ∀ p,
    (traj F.L 0 F.body).Con (duo (z.d.S p)) (duo (a.d.S p))
  wave {z : ℋ (Take F)} {a} : Take.Rolls z a → ∀ p,
    (F.band.forcesAt F.studio.top).Con (z.d.W (z.d.S p)) (a.d.W (a.d.S p))
  clear {a : Take F} : a.Audition → ∀ p, F.band.Clear (a.d.S p)
  column {a : Take F} : a.Audition → Column a.d.S
  trunc {a : Take F} : a.Audition → ∀ (p : Line) (w : Wings),
    ∃ J : ℕ → (Y IdS).Space F.studio.high,
      (∀ n, (J n).val = (a.trial w).test p.val n) ∧
      ∀ r ≤ F.studio.raw, F.band.Trunc a.wave r F.studio.high (a.d.S p) J

namespace Factory.Sound
variable {F : Factory} (s : F.Sound) {a : Take F}
include s

theorem live (ha : a.Zone) : a.d.Live where
  top := ha.top
  coeff := ha.coeff
  seed p := ⟨s.clear ha.toAudition p, (s.wave ha.rolls p).has⟩
  trace p := ⟨s.clear ha.toAudition p, ((s.cusp ha.rolls p).has.lower le_rfl (by bill F)).slice 0⟩
  column := s.column ha.toAudition
  high := ha.high
  read := ha.low_read

/-- The optical flux criterion applied to the jumps gives packet density. -/
theorem rich (ha : a.Zone) {r} (hr : 1 ≤ r) (hb : r ≤ F.studio.raw) :
    F.band.Rich a.wave r a.d.K := by
  obtain ⟨w, hw⟩ := ha.wing
  choose J eq tr using fun p => s.trunc ha.toAudition p w
  have reg := (ha.echo hw).fluxReg hr (hb.trans (by bill F)) J eq
  have l := s.live ha
  exact ha.top.split.rich ha.high hr (hb.trans (by bill F)) (by bill F) l.column l.seed
    (fun p => (l.trace p).lower hb) (fun p => tr p r hb) reg

theorem full {z : ℋ (Take F)} (h : Take.Rolls z a) (ha : a.Zone) {r}
    (hr : 10 ≤ r) (hb : r ≤ F.studio.raw) : F.band.Full z.wave r z.d.K :=
  have hl : 1 ≤ r := le_trans (by norm_num) hr
  ⟨Band.steady_of_jets ha.drum (h.late.mono fun hz => hz.drum) h.jets100,
    hr, (h.zone ha).mono fun hz => s.rich hz hl hb, h.rough ha hl hb⟩

theorem raw : F.first.d.Raw where
  toGain := F.firstAlbum.gain (s.live F.firstZone)
  full := s.full F.firstAudition.rolls F.firstZone (by norm_num) (by bill F)
  split := F.firstZone.split
  test := F.test

theorem ready (ha : a.Zone) (hi : a.i ≠ 0) : a.d.Ready :=
  ha.ready hi (s.live ha)

theorem follow {z : ℋ (Take F)} (hc : Take.Con z a) (ha : a.Zone)
    (hz : Ev z.Zone) (hi : a.i ≠ 0) (e : Ev (z.i = a.i)) :
    Score.Follow z.d a.d := by
  have h : Take.Rolls z a := ⟨hc, ha.toAudition, hz.mono fun b => b.toAudition⟩
  exact {
    limit := s.ready ha hi
    ev := by evt [hz, e]; exact s.ready hz (e.symm ▸ hi)
    decay := ha.decay le_rfl
    jets := h.jets100
    coeff := h.coeff
    R := h.high hi e
    cusp := fun p => (s.cusp h p).lower le_rfl (by bill F)
    wave := s.wave h }

theorem house {i} (hi : i ≠ 0) :
    F.script.House (F.envIn i) (F.zone i) where
  ready g h := s.ready (a := ⟨i, g⟩) h hi
  continuous g hg z hc hz p :=
    (s.follow (z := ⟨i, z⟩) (a := ⟨i, g⟩) ⟨(F.env_has _).const, hc⟩ hg hz hi (Ev.all rfl)).phi p

/-- Thus these cusp hypotheses suffice: we get everything
for the compact rendering argument at raw. -/
theorem near :
    F.script.Near F.Z (F.envIn 0) F.star (F.envIn F.index) (F.zone F.index) where
  smooth := F.script_smooth
  star := s.raw
  extra := F.star_extra
  clear := F.star_clear
  solved := F.raw_wave
  env := F.env_con
  trial _ hg := (F.start hg).rolls.zone F.firstZone
  localPhi := F.late.mono fun hi => s.house hi
  full _ hg _ := s.full (F.start hg).rolls F.firstZone
  rates _ hg _ _ hv := (F.start hg).rolls.read hv

theorem master {p} (ha : a.Cut p) : a.Master p :=
  ⟨ha, s.ready ha.toZone ha.fresh, (s.cusp ha.rolls p).has⟩

end Factory.Sound

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render
