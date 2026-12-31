module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Hive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GlideTrips
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspDesk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Assembly of the clasp, including TT compatibility

Here we use the anchor frames on E. At a speaking label
(the code belongs to a single ray) we can read the canonical
pixel via an EH window at any seating point. This proves
equivariance (also under the conjugate/antipodal involution),
slice compatibility and analyticity of density multipliers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace ClaspDesk

open ZoomCalc Place Aurora Rotate Axis T.Glide
open Elastic.Taylor.Oven (Bench)
open scoped ArrayFast ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book}

theorem bell_neg {a : Atlas b} (c y q) : a.bell c (-y) q = -a.bell c y q := by
  simp only [Atlas.bell, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Atlas.graver, Pi.neg_apply, Atlas.weight, neg_dotProduct, mul_neg,
    neg_smul, neg_add]
  have m (x y z : K) : ![-x, 0, -y, -z] = -![x, 0, y, z] := by
    funext i; fin_cases i <;> simp
  rw [m, smul_neg]

variable [E.Size] [FrameTheory] [Socket]
variable {o : Office b}

structure BoothCamera (o : Office b) extends Rig o where
  film : ReelBox o.toJar
  valid : film.Valid o.vignette
  nn : 0 ≤ o.wide
  windows ⦃k w⦄ : o.plan.Has k → eh k ≠ 0 → w ∈ o.plan.windows k →
    ∃ c job, Anchor o.toJar c job (eh k) ∧ w = film.window c (eh k, gh k)

namespace BoothCamera

abbrev pitch (o : Office b) (k : Stem o.a) (q : KV 4) :=
  (o.a.bell k.c k.page 0 0)⁻¹ • o.a.bell k.c k.page q

def benchAt (o : Office b) (k : Stem o.a) (q : KV 4) : Bench :=
  ⟨(o.a.lensAt k.c).metric b.ann o.a.lamp q, pitch o k q⟩

def plates (o : Office b) (k : Stem o.a) (q : KV 4) : PlatePair :=
  ⟨(benchAt o k q).u, SW.pols (benchAt o k q).co⟩

variable {e : Age} {k : Stem o.a}

omit [Socket] [FrameTheory] in
theorem flip (q) : plates o (Rig.flipStem k) q = plates o k q := by
  have e : benchAt o (Rig.flipStem k) q = benchAt o k q := by
    rw [benchAt, pitch, Rig.page_flip, bell_neg, bell_neg, Pi.neg_apply,
      inv_neg, neg_smul_neg]
    rfl
  rw [plates, e]; rfl

variable (H : BoothCamera o)
include H

theorem travel {q} (hq : q ∈ Glass.patch) (t z) :
    plates o k (slide t z q) = plates o k q := by
  have e : benchAt o k (slide t z q) = benchAt o k q := by
    rw [benchAt, pitch, H.r.slide_bell, (H.r.lit k.c).slide_metric hq]
    rfl
  rw [plates, e]; rfl

open scoped Classical

theorem secular (c) {l} (hs : Code.Single l.1) :
    (H.film.scene c l).sec := decide_eq_true hs

section
variable [Pane.Factory]

theorem ticket {c job l} (h : Anchor o.toJar c job l.1) :
    (Anchor.plate o.toJar c).Ticket (H.film.scene c l) :=
  Pane.Factory.ticket (H.valid.plate c) (H.valid.proper h).ready

theorem picture {c job l} (h : Anchor o.toJar c job l.1) (hs : l.1.Single)
    {d : PixelSite} {q} (hq : q ∈ (H.film.window c l).S)
    (x : (H.film.window c l).chart q = d.2.2) (t) :
    ((px o d l).emit t).IsSymm ∧
    (px o d l).label ((px o d l).emit t) = t ∧
    SW.Slice ((H.film.window c l).v q) (examine (H.film.window c l) q ((px o d l).emit t)) := by
  have v : px o d l = (H.film.window c l).pixel q := by
    rw [px, ← x]
    exact (H.valid.proper h).view hs hq
  rw [v]
  exact Picture.window (H.ticket h).good (H.secular c hs) hq t

end

section
variable {σ : Show o.toJar} (he : σ.Sound) {d : PixelSite} (h : σ.Speaks d k)
include he h

omit he in
theorem point : ∃ q, o.toJar.Point k.c d q :=
  (H.geo.seating.center h.active.lit h.active.slot.window).imp (fun _ g => g.1)

theorem read : Show.Read k := (H.admission he).grammar.read h

theorem anchor : Anchor o.toJar k.c k.job k.code :=
  ⟨(H.read he h).ne, _, he, _, _, h.entry⟩

omit [FrameTheory] [Socket] H in
theorem face : (d.2.2, k.code) ∈ Vignette.faces o.toJar :=
  ⟨_, he, _, k, h, rfl, rfl⟩

theorem seats {q} (g : o.toJar.Point k.c d q) : q ∈ (H.film.window k.c k.word).S :=
  H.valid.seats he h.entry (H.read he h).ne g

theorem bench (q) :
    (Anchor.plate o.toJar k.c).bench (H.film.scene k.c k.word) q = benchAt o k q := by
  have r := H.read he h
  have rc : receipt k.code = k.page := by
    rw [receipt, ite_eq_left r.single, r.point, r.phrase]; rfl
  have m : (H.film.scene k.c k.word).k q = pitch o k q := by
    change Anchor.momentum _ _ k.code q = _
    rw [Anchor.momentum, Anchor.freq, ite_eq_left r.single, rc]
  rw [Pane.Plate.bench, m]; rfl

variable [Pane.Factory]

theorem frame (t) :
    ((px o d k.word).emit t).IsSymm ∧
    (px o d k.word).label ((px o d k.word).emit t) = t := by
  obtain ⟨q, g⟩ := H.point h
  have p := H.picture (H.anchor he h) (H.read he h).single (H.seats he h g) g.screen t
  exact ⟨p.1, p.2.1⟩

theorem portrait {q} (g : o.toJar.Point k.c d q) :
    Portrait o.a k.c ((o.a.lensAt k.c).port q) (plates o k q) (px o d k.word) := by
  let w := H.film.window k.c k.word
  have sec : k.word.1.Single := (H.read he h).single
  have s := H.secular k.c sec
  have v : px o d k.word = w.pixel q := by
    rw [px, ← g.screen]
    exact (H.valid.proper (H.anchor he h)).view sec (H.seats he h g)
  have jac : w.jac q = J o.a k.c ((o.a.lensAt k.c).port q) := by
    rw [J, Atlas.paneJac, (H.r.lit k.c).left g.stalls.1]
    exact (H.ticket (l := k.word) (H.anchor he h)).jac q
  rw [v]
  refine ⟨jac, ?_, ?_, ?_, rfl, ?_, rfl, inv_one⟩
  · change (w.jac q)⁻¹ = _
    rw [jac, Ji, KC.cmat_inv]
  · simp only [Window.pixel, w, ReelBox.window, Pane.Plate.window, ite_eq_left s, H.bench he h]
    rfl
  · simp only [Window.pixel, w, ReelBox.window, Pane.Plate.window, ite_eq_left s, H.bench he h]
    rfl
  · change (scale _ _)⁻¹ = _
    simp [scale, iscale]

end

section
variable (he : e.Valid b) {d : PixelSite} (h : (screen o e).Speaks d k)
include he h

variable [Pane.Factory]

theorem frostTools :
    (∀ v, (px o d (-k.word)).emit (star v) = frost ((px o d k.word).emit v)) ∧
    ∀ s v, capture (px o d (-k.word)) s (frost v) = star (capture (px o d k.word) s v) := by
  obtain ⟨q, g⟩ := H.point h
  apply (H.portrait (H.toRig.sound he) h g).flip
  rw [← Rig.word_flip, ← flip]
  exact H.portrait (H.toRig.sound he) (Rig.flip_speaks h) g

theorem flyTools {a φ} (x : Dance b d.1 a φ) :
    (∀ v, (px o (partner a φ d) k.word).emit v = φ.mat ((px o d k.word).emit v)) ∧
    ∀ s v, capture (px o (partner a φ d) k.word) s (φ.mat v) = capture (px o d k.word) s v := by
  obtain ⟨q, g⟩ := H.point h
  obtain ⟨s, B, rfl, shift⟩ := move x
  have a' := H.toRig.also_shift he h.active.lit shift
  obtain ⟨u, z, eq⟩ := H.geo.atlas.translate k.c (τ b s) (ζ b s)
  have win := H.toRig.port (c := k.c) g.stalls.1
  have g' : o.toJar.Point k.c (partner a (Sky.turn s) d) (slide u z q) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa only [Glass.patch, Set.mem_ofPred_eq, slide_two, slide_three] using g.stalls.1
    · rw [eq]
      exact shutter_eq (slide_two ..) (slide_three ..) g.stalls.2
    · rw [Atlas.screen, eq]
      exact (H.toRig.fly_chart win s).trans ((congrArg _ g.screen).trans shift.pos)
  have p := H.portrait (H.toRig.sound he) (a'.speaks.mp h) g'
  rw [H.travel g.stalls.1, eq] at p
  exact (H.portrait (H.toRig.sound he) h g).push p _ (H.toRig.fly_jac win s)

theorem flash : Flash o d k.word := by
  have g := face (H.toRig.sound he) h
  have u := H.valid.visible.entries
  have c := Picture.cost (p := px o d k.word) H.nn
    (fun i j => (u.jac i j).2 _ g) (fun i j => (u.ijac i j).2 _ g)
    (u.scale.2 _ g) (u.iscale.2 _ g)
    (fun i j => (u.u i j).2 _ g) (fun i j t => (u.h i j t).2 _ g)
    (u.amp.2 _ g) (u.iamp.2 _ g)
  exact
    { symm := fun t => (H.frame (H.toRig.sound he) h t).1
      label := fun t => (H.frame (H.toRig.sound he) h t).2
      emit := fun x => c.1 x
      grab := c.2
      frost_emit := (H.frostTools he h).1
      frost_grab := (H.frostTools he h).2
      turn_emit := fun x => (H.flyTools he h x).1
      turn_grab := fun x => (H.flyTools he h x).2 }

end

variable [Pane.Factory]

/-- The density multiplier involves absolute value of det.
For analyticity we use tracking and the pane determinant law. -/
theorem arc_weight (he : e.Valid b) {d} (hd : zoom o e d)
    (h : (screen o e).Speaks (d 0) k) :
    Arc (fun i => Picture.weight (px o (d i) k.word)) := by
  obtain ⟨q₀, h₀⟩ := H.point h
  obtain ⟨q, t, -⟩ := H.toRig.track he hd zero_mem_delta h.active h₀
  have s := (t.point zero_mem_delta).stalls
  have a := H.pane.here (H.toRig.port (c := k.c) s.1)
  have p := a.hol_det t.probe.arc (H.toRig.pane_width he t.probe s.2)
  apply p.ofK.congr
  intro i hi
  have e := (H.admission (H.toRig.sound he)).sturdy.pose hd zero_mem_delta hi h.active.lit
  exact (H.portrait (H.toRig.sound he) (e.speaks.mp h) (t.point hi)).weight.symm

omit H [Request] [Design] [Forecast] [E.Size] [FrameTheory] [Socket] [Pane.Factory] in
theorem lift_det {A R : Type} [Reps A R] {U : Set A} {M : A → KM} (h : LiftsOn M U) :
    LiftsOn (fun t => (M t).det) U := by
  simp only [Matrix.det_apply', Fin.prod_univ_succ, Fin.prod_univ_zero]
  exact .sum fun _ _ => (.mul (.const _) ((h.entry _ _).mul ((h.entry _ _).mul
    ((h.entry _ _).mul ((h.entry _ _).mul (.const _))))))

theorem prism (he : e.Valid b) (late : e.stage = .late) : Prism o e where
  ray g := by
    obtain ⟨k, h, rfl⟩ := H.toRig.glint_stem he late g
    exact H.flash he h
  compatible {l} {d} has _ g _ hw := by
    obtain ⟨k, h, eq⟩ := H.toRig.glint_stem he late g
    have e : eh l = k.code := congrArg Prod.fst eq
    have r := H.read (H.toRig.sound he) h
    obtain ⟨c, j, a, rfl⟩ := H.windows has (e.symm ▸ r.ne) hw
    intro z hz x t
    exact (H.picture a (e.symm ▸ r.single) hz x t).2.2
  arc hd hi g := by
    obtain ⟨k, h, rfl⟩ := H.toRig.glint_stem he late g
    have s := H.toRig.sound he
    have t := ((H.admission s).sturdy.pose hd hi zero_mem_delta h.active.lit).speaks.mp h
    have u := H.valid.visible.arc s hd t
    exact Picture.arc u.jac u.ijac u.scale u.iscale u.u u.h u.amp u.iamp (H.arc_weight he hd t)
  lift {_ _} _ {d l U} hd hl g := by
    have f := hd.snd.snd.pair hl.fst
    have m : ∀ t ∈ U, ((d t).2.2, (l t).1) ∈ Vignette.faces o.toJar := by
      intro t ht
      obtain ⟨k, h, eq⟩ := H.toRig.glint_stem he late (g t ht)
      rw [eq]
      exact face (H.toRig.sound he) h
    have u := H.valid.visible.entries
    have j : LiftsOn (fun t => (px o (d t) (l t)).jac) U :=
      .matrix fun i j => (u.jac i j).1.comp f m
    exact Picture.lift j (.matrix fun i j => (u.ijac i j).1.comp f m)
      (u.scale.1.comp f m) (u.iscale.1.comp f m)
      (.matrix fun i j => (u.u i j).1.comp f m)
      (.pi fun i => .matrix fun j k => (u.h i j k).1.comp f m)
      (u.amp.1.comp f m) (u.iamp.1.comp f m) (lift_det j).re.abs.ofK

end BoothCamera

omit [Socket] in
theorem Rig.bless (H : Rig o) {e : Age} (he : e.Valid b) : (screen o e).Valid :=
  ⟨H.sound he, e, he, rfl, rfl, rfl, fun h => h⟩

variable [Pane.Factory] [PaneTheory]
open Elastic Elastic.Symbol G.Head
variable [Touch.Battery] [Flute] [Boards] [Quill] [Wicket] [Ingot]
variable {i : G.Issue} {z : Slip}

theorem insure {o : Office (.openSet i.y i.h)}
    (g : Guide i z o.oracle o.toJar) (hot : o.Hot) (tour : o.Tour)
    (a : Authentic o.toJar o.vignette o.seed o.ehDock)
    (w : ∀ k, eh k ≠ 0 → o.plan.windows k = o.ehDock.plan.windows k) :
    Nonempty (Insurance o) := by
  let b : Book := .openSet i.y i.h
  obtain ⟨sprite, -, r⟩ := g.sprite
  have h : ∃ s : Sprite b o.g, o.a.Record s (testPack b) Touch.Battery.tests := by
    rw [g.roll]
    exact ⟨_, r.toRecord⟩
  obtain ⟨s, r'⟩ := h
  have pos : 0 < b.d := by eprice [r'.tariff.f]
  have wide : b.d ≤ o.wide := by
    rw [g.width, Campaign.width]
    change b.d ≤ b.d * c 13.55
    exact le_mul_of_one_le_right pos.le (by eprice [])
  let t : BoothCamera o :=
    { sprite := s
      assay := testPack b
      tests := Touch.Battery.tests
      r := r'
      geo := a.lens.geometry
      admission := fun h => a.admission h
      coinage := a.valid.visible.toCoinage
      pane := PaneTheory.pane r'
      wide := wide
      film := a.camera
      valid := a.valid
      nn := pos.le.trans wide
      windows := fun _ _ _ n hw => (a.calibrated.windows _ _).mp ((w _ n) ▸ hw) }
  exact ⟨{
    toRig := t.toRig
    sound := hot.sound
    width := g.legacy.width.trans g.width.symm
    place := fun he => hot.place (τ := .warm) (t.toRig.bless he) trivial (fun eq => by cases eq)
    polar := tour.polar
    prism := t.prism
    label_px := fun he _ _ spoken t' => (t.frame he spoken t').2
    pane_px {p} hp r x title d ξ k visit := by
      have spoken := t.toRig.speaks hp title ⟨_, _, visit⟩
      have m := (t.portrait (t.toRig.sound (valid hp)) spoken
        (t.toRig.ticket_point hp (u := (d, ξ, k)) visit)).jac
      exact m.trans (congrArg (J o.a p.c) (t.toRig.right visit.win))
    widen := fun he hl he' ew _ hf => by
      refine ⟨(a.fanfare.widens he he' ew).canvas hf.1 (fun n => (n hl).elim), fun he => ?_⟩
      cases hl.symm.trans (ew.idle he)
  }⟩

end ClaspDesk
end

/-!
# Reading stamped slips (ore descent)

For taking wage receipts from verified profiles at a pose.
Moving from slot experiments to actual booth-spot answers needs
several between-profile identifications: densities use the same
grading as the wave, including on missing-leg charges. We work through
literal rows, which include the phase, label and axial frequency together
with the momentum. Because label need not be in a retained channel for
an arbitrary row, it's convenient to use the grading rules instead of
retained-packet rules to move the reading.

For a retained payment there's a second reading convention, which
brings the answer to a Wager IOU or stress packet. Here we must
check we aren't reading a term erased by retention or discarded
as a matched axial tone; handle at a *particular* site.
-/

section
namespace Ore.Wager

open ZoomCalc Place Aurora Trade Elastic Elastic.Taylor Elastic.Taylor.Oven Finset
open scoped Matrix ZoomCalc.Tablet ArrayFast
attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {o : Office b} {n : Node b.page}

variable (w : Wager o n)

structure Patron [FrameTheory] extends ClaspDesk.Rig o where
  clasp : Clasp o
  awning : Awning o
  ad : Admitted o.toJar n w.s
  license : Fuse.License o n w.s
  oar : w.Oar
  verified : w.Verified

abbrev place := w.pose.space
abbrev field := w.room.toPatch

section
omit [Socket]

abbrev Here := w.pose.S

theorem apr_top (x) : w.apr (Forge.top x) = x := by
  change ![x 0 - w.room.ν * 0, x 1, x 2] = x
  rw [mul_zero, sub_zero]
  funext i; fin_cases i <;> rfl

theorem test (x) : w.pod.test (x, w.tv) =
    (w.pose.d (Forge.top x), w.pose.ξ (Forge.top x), w.pose.p (Forge.top x)) := by
  have : o.a.qs (x, w.tv) 0 = Forge.top x := by simp [Atlas.qs, Forge.top]
  unfold Pod.test
  rw [this]
  rfl

open T.Glide in
theorem fly (q) : b.fly (w.pose.d q).1 (w.pose.p q) = w.pose.p q := by
  change slide (0/_/_) (0*_/_) _ = _
  rw [zero_mul, zero_div, zero_div]
  simp [slide]
  funext i; fin_cases i <;> rfl

end

namespace Patron
variable {w} [FrameTheory] (h : Patron w)
include h

theorem stage : w.Stage := h.verified.stage

theorem up {x} (hx : x ∈ w.field.area) : Forge.top x ∈ w.Here := h.stage.axial.up x hx

theorem read_top {A : Type} {y : K4 → A} {z}
    (e : w.place.Printed w.field y z) {x} (hx : x ∈ w.field.area) : y (Forge.top x) = z x :=
  (e (h.up hx)).trans (congrArg _ (w.apr_top x))

theorem patch {q} (hq : q ∈ w.Here) : q ∈ Glass.patch :=
  h.toRig.patch h.license.right (z := (w.apr q, w.tv)) hq

theorem table {q} (hq : q ∈ w.Here) :
    w.pod.atBooth (w.pose.d q).1 (w.pose.ξ q) (w.pose.p q) = (w.apr q, w.tv) := by
  have m := h.r.meter.write w.s.cell n.job (w.tv 0) (h.patch hq)
  rw [Pod.atBooth, w.fly]
  change o.a.booth w.s.cell n.job (o.a.mark w.s.cell n.job q)
    (o.a.send w.s.cell (w.tv 0) q) (w.tv 1) = _
  rw [Atlas.booth_eq_bench, m.unroll, m.time]
  refine Prod.ext ?_ ?_
  · rfl
  · funext i; fin_cases i <;> rfl

theorem visit {q} (hq : q ∈ w.Here) :
    w.pod.Reach (w.pose.d q) (w.pose.ξ q) (w.pose.p q) :=
  ((h.clasp.pin h.license.right).reach_iff
    (h.r.meter.write _ n.job (w.tv 0) (h.patch hq)).pocket).mpr (by
      change w.pod.Wax (w.pod.atBooth (w.pose.d q).1 (w.pose.ξ q) (w.pose.p q))
      rw [h.table hq]
      exact hq)

/-! ## Central charges -/

omit h [FrameTheory] in
theorem test_base {x} (hx : x ∈ w.field.area) (k f) :
    w.atTV (read o w.pod k f) x = w.pose.take k w.rent f (Forge.top x) := by
  rw [atTV, read, Envelope.pull, ite_eq_left (show w.pod.Wax (x, w.tv) from hx), w.test]
  change k.toGlass o.a w.s.cell _ (KC.phase (-w.pod.phase _ (b.fly (w.pose.d _).1 _)) • _) = _
  rw [w.fly, (linear_toGlass ..).map_smul]
  rfl

theorem printed_base {f} (g : Packs o w.pod 0 f) (k : Form) :
    w.place.Printed w.field (w.pose.take k w.rent f) (w.atTV (read o w.pod k f)) := by
  intro q hq
  have e := (h.clasp.box h.license.right k).reach g (h.visit hq)
  rw [h.table hq, w.fly] at e
  rw [Pose.take]
  exact (congrArg (_ • ·) e).trans (by
    rw [KC.phase_neg]
    exact inv_smul_smul₀ (KC.phase_ne_zero _) _)

theorem press [Forge.Smith] : w.place.Press w.field := Forge.Smith.press h.stage.axial

theorem hc [Forge.Smith] : w.HC where
  div g d x hx :=
    (h.read_top (h.press.div h.stage.rent
      ⟨h.printed_base g _, h.verified.central.dens g⟩) hx).symm.trans
      (h.verified.central.div g d _ (h.up hx))
  linear g x hx := by
    rw [test_base hx]
    exact (h.verified.central.linear g (h.up hx)).symm.trans
      (h.read_top (h.press.lin h.stage.rent
        ⟨h.printed_base g _, h.verified.central.metro g⟩) hx)

end Patron

/-! ## Mobile rows -/

/-- Through axial changes, a row's phase transforms using its coin. -/
def Mobile (r : Pose.Row b.page) : Prop :=
  ∀ ⦃u v t⦄, StepAt o w.pod
      (w.pose.d u) (w.pose.ξ u) (w.pose.p u) (w.pose.d v) (w.pose.ξ v) (w.pose.p v) t →
    KC.phase (r.phi v) = KC.phase (r.coin*t + r.phi u)

variable {w}

theorem Mobile.zero : w.Mobile 0 := by
  intro u v t _
  change _ = KC.phase (0*t + _)
  rw [zero_mul, zero_add]
  rfl

theorem Mobile.add {r s} (a : w.Mobile r) (b : w.Mobile s) : w.Mobile (r + s) := by
  intro u v t h
  change KC.phase (r.phi v + s.phi v) =
    KC.phase ((r.coin + s.coin)*t + (r.phi u + s.phi u))
  rw [KC.phase_add, a h, b h, ← KC.phase_add, add_mul, add_add_add_comm]

theorem Mobile.sum {σ : Type} (I : Finset σ) {r : σ → Pose.Row b.page}
    (a : ∀ i : σ, w.Mobile (r i)) :
    w.Mobile (∑ i ∈ I, r i) := by
  classical
  induction I using Finset.induction with
  | empty => rw [sum_empty]; exact .zero
  | @insert i I h ih => rw [sum_insert h]; exact (a i).add ih

theorem Mobile.neg {r} (a : w.Mobile r) : w.Mobile (-r) := by
  intro u v t h
  change KC.phase (-r.phi v) = KC.phase (-r.coin*t + -r.phi u)
  rw [KC.phase_neg, a h, ← KC.phase_neg, neg_mul, neg_add]

variable (w) in
theorem mobile_rent : w.Mobile w.rent := by
  intro u v t s
  have e := s.bar
  rw [w.fly, w.fly] at e
  rw [KC.phase_add]
  exact e

/-- Grading on just one row. -/
structure Tuned (w : Wager o n) (r : Pose.Row b.page) (f : Packet b.page) : Prop where
  cabin : Cabin o w.day f
  sing (d t) : f.seats (north d t) r.key = KC.phase (r.coin*t) • f.seats d r.key

namespace Patron
variable [FrameTheory] (h : Patron w)
include h

theorem mobile_leg (i) : w.Mobile (w.leg i) := by
  intro u v t s
  have e := s.ray (h.license.positive w.t i)
  rw [w.fly, w.fly] at e
  rw [KC.phase_add]
  exact e

theorem mobile_back (i) : w.Mobile (w.rent - w.leg i) := by
  rw [sub_eq_add_neg]
  exact w.mobile_rent.add (h.mobile_leg i).neg

theorem printed {r} (a : w.Mobile r) {f} (g : w.Tuned r f) (k) :
    w.place.Printed w.field (w.pose.take k r f) (w.pose.take k r f ∘ Forge.top) := by
  intro v hv
  let u := Forge.top (w.apr v)
  have hu : u ∈ w.Here := h.up hv
  have eq : (w.apr u, w.tv) = (w.apr v, w.tv) := Prod.ext (w.apr_top _) rfl
  obtain ⟨t, s⟩ := h.awning.step h.license.right (h.visit hu) (h.visit hv)
    ((h.table hu).trans (eq.trans (h.table hv).symm))
  let measure z := k.toGlass o.a w.s.cell (w.pose.p z) (f.seats (w.pose.d z) r.key)
  change KC.phase (-r.phi v) • measure v = KC.phase (-r.phi u) • measure u
  have : measure v = KC.phase (r.coin*t) • measure u := s.measure g.cabin _ _ g.sing k
  rw [this, smul_smul, KC.phase_neg, a s, ← KC.phase_neg, ← KC.phase_add,
    add_comm (r.coin*t), neg_add, add_assoc, neg_add_cancel, add_zero]

end Patron

/-! ## Retained readings -/

namespace Patron
variable [FrameTheory] (h : Patron w)
include h

theorem latch : Latch o w.day := h.clasp.latch (ClaspDesk.valid h.license.right) rfl

section
variable [FourierTheory]

/-- Integrating against the mismatched harmonic drops this seat. -/
private theorem mismatch (a : K) (X : KM) :
    fourierCoeffZ (fun t =>
      KC.phase ((w.s.cash*b.mz + a) * (2*K.pi/b.mz*t)) • X) (a / b.mz) = 0 := by
  have pos := h.ad.eligible.fits.pos
  have k : CartInt w.s.cash := cartInt_k.mpr h.license.right.int
  have c := fourierCoeffZ_const X k.neg
  rw [ite_eq_right (neg_ne_zero.mpr pos.ne')] at c
  refine Eq.trans ?_ c
  rw [fourierCoeffZ_apply, fourierCoeffZ_apply]
  refine congrArg (integralZ unitZ) (funext fun t => ?_)
  rw [smul_smul, waveZ, waveZ, pairZ_k, pairZ_k, KC.wave, KC.wave, ← KC.phase_add]
  refine congrArg (fun z => KC.phase z • X) ?_
  field_simp [h.r.ready.mz_pos.ne']
  ring

theorem paid_at {r f} (g : w.Tuned r f) (d) (cart : CartInt r.key)
    (ret : channel r.key.1 ∈ Kin.ret) {k : Kin b.page} (keep : channel r.key.1 ∈ k)
    (hc : r.coin = w.s.cash*b.mz + coin o d.2.2 r.key.1) :
    (due o k f).seats d r.key = fig o true d.2.2 r.key.1 (f.seats d r.key) := by
  have tono : (tone o 0 f).seats d r.key = 0 := by
    rw [h.latch.out_tone g.cabin .zero d cart, pitch, ite_eq_left ret]
    simp only [g.sing, hc, add_zero]
    exact h.mismatch _ _
  have e : (off o f).seats d r.key = f.seats d r.key := by
    rw [off, linear_seats.map_sub, Pi.sub_apply, Pi.sub_apply,
      h.latch.out_keep g.cabin _ d cart, ite_eq_left ret, tono, sub_zero]
  have a := h.latch.off_law.closed g.cabin
  rw [due, ← h.latch.pay_off g.cabin, h.latch.out_keep (h.latch.pay_law.closed a) _ d cart,
    ite_eq_left keep, h.latch.out_pay a d cart, e]

theorem soft_read {f} (g : w.Tuned w.rent f) {x} (hx : x ∈ w.field.area) :
    w.atTV (read o w.pod .density (due o (.host n.date.val) f)) x =
      w.pose.take .density w.rent f (Forge.top x) := by
  have hz : channel w.rent.key.1 = .base := ite_eq_left rfl
  rw [test_base hx]
  unfold Pose.take
  rw [h.paid_at g _ (show CartInt w.rent.key from CartInt.zero), fig, hz]
  · exact Or.inl hz
  · exact Or.inl hz
  · rw [coin, hz]
    exact (add_zero _).symm

end
end Patron

/-- The ingredients of the ray payment relevant for the codec. -/
structure Charge (w : Wager o n) (R : Pose.Row b.page)
    (r : Ray b.page) (x : Chit b.page K) : Prop where
  title : w.pod.Title r x
  key : R.key = (w.pod.stem r x).word
  phi (q) : R.phi q = w.pod.phaseTT r x (w.pose.ξ q) (w.pose.p q)
  coin : R.coin = w.s.cash*b.mz + o.a.coin w.s.cell r x

abbrev back (w : Wager o n) (i : Leg n.kind) := w.rent - w.leg i

namespace Patron
variable [FrameTheory] (h : Patron w)
include h

theorem parent_charge {r arm} (hr : n.prev? = some (r, arm)) :
    w.Charge (w.rent + w.pose.ray r w.s.parent) r w.s.parent where
  title := h.license.title_parent hr
  key := zero_add _
  phi _ := rfl
  coin := rfl

theorem back_charge (i) : w.Charge (w.back i) (n.ray i) (-(w.spoke i).x) where
  title := h.license.title w.t i
  key := (zero_sub _).trans (ClaspDesk.Rig.word_flip (o := o) (w.spoke i)).symm
  phi q := by
    rw [Pod.phaseTT, Atlas.note, neg_dotProduct]
    exact sub_eq_add_neg ..
  coin := by
    rw [Atlas.coin, neg_dotProduct]
    exact sub_eq_add_neg ..

theorem two (i) {d f} (hd : w.pod.Ready d) (hf : Tender b n.date.val f) :
    w.Two i d f := by
  have c := h.back_charge i
  have file := h.clasp.file h.license.right c.title
  apply h.verified.two i hd hf
  intro q hq
  have e := file.reach_pack (file.cover hd) (h.visit hq)
  rw [file.read_roll hd, Envelope.carry, h.table hq, w.fly] at e
  change KC.phase (-(w.back i).phi q) •
      (rollTT o w.pod (n.ray i) (-(w.spoke i).x) d).seats (w.pose.d q) (w.back i).key =
      (o.vignette.view _ (w.back i).key.1).emit _
  rw [c.key, c.phi, e, KC.phase_neg]
  exact inv_smul_smul₀ (KC.phase_ne_zero _) _

variable [FourierTheory]

theorem ray_read {R f r x} (g : w.Tuned R f) (c : w.Charge R r x)
    {k : Kin b.page} (keep : Channel.ray r ∈ k) {z} (hz : z ∈ w.field.area)
    {bench} (test : w.Reads (Forge.top z) (w.view r x (Forge.top z)) bench) :
    w.atTV (readTT o w.pod r x (due o k f)) z =
      bench.test (w.pose.take .density R f (Forge.top z)) := by
  let q := Forge.top z
  let d := w.pose.d q
  let X := f.seats d R.key
  let p := w.view r x q
  let s := KC.phase (-R.phi q)
  have file := h.clasp.file h.license.right c.title
  have ch : channel R.key.1 = .ray r := by rw [c.key]; exact file.channel
  have paid : (due o k f).seats d (w.pod.stem r x).word = p.emit (assess p X) := by
    rw [← c.key, h.paid_at g d, fig, ch]
    · change (o.vignette.view d.2.2 R.key.1).emit (assess _ X) = _
      rw [c.key]; rfl
    · rw [c.key]; exact file.cart
    · exact Or.inr ⟨r, ch.symm⟩
    · exact ch.symm ▸ keep
    · have e := (h.awning.north_note h.license.right c.title (h.visit (h.up hz))).1
      rw [c.coin, c.key]
      exact congrArg _ e.symm
  rw [atTV, readTT, Envelope.pull, ite_eq_left (show w.pod.Wax (z, w.tv) from hz), w.test]
  change p.label (KC.phase (-w.pod.phaseTT r x (w.pose.ξ q)
      (b.fly (w.pose.d q).1 (w.pose.p q))) •
      (due o k f).seats d (w.pod.stem r x).word) =
    bench.test (s • Form.density.toGlass o.a w.s.cell (w.pose.p q) X)
  rw [w.fly, ← c.phi, paid, ← p.linear_emit.map_smul, ← (linear_assess p).map_smul,
    ← (linear_toGlass ..).map_smul]
  exact (test.roundtrip _).trans (test.test _)

theorem redeem_read {i f} (g : w.Tuned (w.back i) f)
    {x} (hx : x ∈ w.field.area) :
    w.atTV (redeem o n w.s w.t i f) x =
      (w.field.bench (w.freq i) x).test
        (w.pose.take .density (w.back i) f (Forge.top x)) := by
  have test := h.stage.view i _ (h.up hx)
  rw [incoming, w.apr_top] at test
  exact h.ray_read (k := .fresh n.date.val) g (h.back_charge i) ⟨_, rfl, le_refl _⟩ hx test

end Patron

/-! ## Lifting relevant readings -/

variable (w) in
structure Smooth (r : Pose.Row b.page) : Prop where
  cart : CartInt r.key
  phase : LiftsOn r.phi w.Here

namespace Patron
variable [FrameTheory] (h : Patron w)
include h

theorem lifts_p : LiftsOn w.pose.p w.Here :=
  h.r.view.send.comp ((LiftsOn.const w.s.cell).pair ((LiftsOn.const (w.tv 0)).pair .id))
    fun _ hi => ⟨trivial, trivial, h.patch hi⟩

theorem lifts_ξ : LiftsOn w.pose.ξ w.Here :=
  h.r.view.mark.comp ((LiftsOn.const w.s.cell).pair ((LiftsOn.const n.job).pair .id))
    fun _ hi => ⟨trivial, trivial, h.patch hi⟩

omit h [FrameTheory] [Socket] in
def site (w : Wager o n) (q : K4) : PixelSite :=
  (w.pose.sky, w.pose.ξ q - o.a.lamp.χ (b.fly w.pose.sky (w.pose.p q)), w.pose.X q)

theorem lifts_site : LiftsOn (site w) w.Here :=
  have v := LiftsOn.const (U := w.Here) w.pose.sky
  v.pair <| (h.lifts_ξ.sub (h.toRig.lifts_chi v h.lifts_p)).pair <|
    h.toRig.lifts_cart h.lifts_p fun _ hi => (h.visit hi).win

theorem smooth_leg (i) : w.Smooth (w.leg i) where
  cart := (h.clasp.file h.license.right (h.license.positive w.t i)).cart
  phase := h.r.view.note.comp
    ((LiftsOn.const w.s.cell).pair ((LiftsOn.const (n.ray i)).pair <|
      (LiftsOn.const (w.spoke i).x).pair (h.lifts_ξ.pair h.lifts_p)))
    fun _ hi => (h.visit hi).win

theorem freq_back (i) : w.place.Engraved w.field (w.back i).hz (w.opp i) :=
  ⟨fun _ hq => congrArg₂ (· - ·) (h.stage.rent.1 hq) ((h.stage.freq i).1 hq),
    fun _ hq => (h.stage.rent.2 _ hq).sub ((h.stage.freq i).2 _ hq)⟩

theorem smooth_back (i) : w.Smooth (w.back i) where
  cart := CartInt.zero.sub (h.smooth_leg i).cart
  phase :=
    have a := h.r.view.bar.comp
      ((LiftsOn.const w.s.cell).pair ((LiftsOn.const n.job).pair <|
        (LiftsOn.const (w.s.cash*b.mz)).pair (h.lifts_ξ.pair h.lifts_p)))
      fun _ hi => (h.visit hi).win
    a.sub (h.smooth_leg i).phase

theorem lifts_take [FourierTheory] {J R : Type} [Reps J R]
    {f : J → Packet b.page} (hf : LiftsPacket f) (g : ∀ j, Cabin o w.day (f j))
    {r} (a : w.Smooth r) (k : Form) :
    LiftsOn (fun z => w.pose.take k r (f z.1) (Forge.top z.2))
      {z : J × Pnt | z.2 ∈ w.field.area} := by
  let S := {z : J × Pnt | z.2 ∈ w.field.area}
  let q (z : J × Pnt) := Forge.top z.2
  have t : LiftsOn q S := by
    refine .pi ?_
    intro i
    fin_cases i
    · exact .const _
    · exact LiftsOn.id.snd.apply 0
    · exact LiftsOn.id.snd.apply 1
    · exact LiftsOn.id.snd.apply 2
  have u : Set.MapsTo q S w.Here := fun _ hz => h.up hz
  refine (a.phase.comp t u).neg.phase.smul ?_
  have seats' := LiftsOn.comp hf.slots
    (LiftsOn.id.fst.pair ((h.lifts_site.comp t u).pair (.const r.key)))
    fun _ _ => ⟨trivial, a.cart⟩
  have seats : LiftsOn (fun z => (f z.1).seats (w.pose.d (q z)) r.key) S := by
    refine seats'.congr ?_
    intro z hz
    have e := h.geo.seating.yaw w.pose.sky
      ((h.clasp.pin h.license.right).shutter (h.visit (u hz)))
    have m := (g z.1).berth.loop a.cart w.pose.sky (w.pose.X (q z))
      (w.pose.ξ (q z) - o.yaw w.pose.sky (b.ann.pocketChart (w.pose.p (q z)))) _ (cartInt_k.mpr e)
    rw [sub_add_sub_cancel] at m
    exact m
  exact (k.lift h.pane (.const w.s.cell) (h.lifts_p.comp t u)
    (fun _ hz => (h.visit (u hz)).win) seats).1

end Patron

/-! ## Descending all equations, uniformly in the two kinds of edge -/

section
omit [Request] [Design] [Forecast] [E.Size] [Socket]

private theorem six {p : Patch} {L} (h : Set.EqOn L 0 p.area) : p.Six L := by
  intro x hx
  rw [h hx]
  simp [SW.test, SW.symm]

private theorem linear_zero (s : Forge.Space) (p) : s.lin p 0 = 0 := by
  have der (i) : Forge.Space.der p i 0 = 0 := by
    funext q
    rw [Forge.Space.der, Pi.zero_apply, smul_zero, add_zero]
    exact difZ_const 0 _ _
  funext q
  simp only [Forge.Space.lin, der]
  exact (EE.linDensity_linear ..).zero

private theorem top_hol {f : MF} {x r} (h : Hol f (disc r (Forge.top x))) :
    Hol (f ∘ Forge.top) (disc r x) := by
  apply h.comp
  · apply hol_pi_iff.mpr
    intro i
    fin_cases i
    · exact .const _
    · exact Hol.id.apply 0
    · exact Hol.id.apply 1
    · exact Hol.id.apply 2
  · intro y hy
    obtain ⟨q, hq, h⟩ := hy
    refine ⟨q, hq, fun i => ?_⟩
    fin_cases i
    · change Price _ (0 - (0 : K))
      rw [sub_self]
      exact .zero
    · exact h 0
    · exact h 1
    · exact h 2
end

/-- One packet experiment. -/
structure Leaf (w : Wager o n) (σ : Type) where
  batch : Sample b.page σ
  r : σ → Pose.Row b.page
  p : σ → Freq

namespace Leaf
variable {σ : Type} [Fintype σ] (a : Leaf w σ)

abbrev total (I : Finset σ) := ∑ i ∈ I, a.r i
abbrev bar := w.pose.bar a.batch a.r
abbrev grit := a.batch.grit o.rig
abbrev y (I) := a.bar.y I ∘ Forge.top
abbrev F (I) := a.bar.F I ∘ Forge.top

abbrev soft : Wave :=
  w.atTV (read o w.pod .density
    (due o (.host n.date.val) (a.grit univ).F))

abbrev Graded := Gemmed o w.day a.batch
  (fun i => (a.r i).key) (fun i => (a.r i).coin)

structure Closed [FrameTheory] (h : Patron w) : Prop where
  grades : a.Graded
  many : 2 ≤ Fintype.card σ
  rent : a.total univ = w.rent
  freq (i) : w.place.Engraved w.field (a.r i).hz (a.p i)
  mobile (i) : w.Mobile (a.r i)
  hot : a.bar.Hot w.room.w
  eqs : a.bar.Equations
  solves (I) : I.Nonempty → I.card + 2 ≤ Fintype.card σ → a.bar.Solves I

variable {I : Finset σ}

omit [Fintype σ] [Socket] in
theorem key : (a.total I).key = ∑ i ∈ I, (a.r i).key := Prod.fst_sum

theorem hz : a.bar.Hz I = (a.total I).hz := by
  simp only [Pose.Row.hz, total, Prod.snd_sum, Prod.fst_sum]
  rfl

omit [Fintype σ] in
theorem tune {f} (e : Gem o w.day (fun i => (a.r i).key) (fun i => (a.r i).coin) I f) :
    w.Tuned (a.total I) f where
  cabin := e.cabin
  sing d t := by
    have : (a.total I).coin = ∑ i ∈ I, (a.r i).coin := by
      simp only [Pose.Row.coin, total, Prod.snd_sum]
    rw [this, a.key]
    exact e.sing d t

variable {a}

theorem raw_y {R} (e : a.total I = R) :
    a.bar.y I = w.pose.take .metric R (a.grit I).y := by rw [← e]; rfl

theorem raw_F {R} (e : a.total I = R) :
    a.bar.F I = w.pose.take .density R (a.grit I).F := by rw [← e]; rfl

theorem tuned {R} (g : a.Graded) (hi : I.Nonempty) (e : a.total I = R) :
    w.Tuned R (a.grit I).F := e ▸ a.tune (g.cabF hi)

namespace Closed
variable [FrameTheory] {h : Patron w} (c : a.Closed h)
include c

theorem full_card : 2 ≤ (univ : Finset σ).card := c.many

theorem full : (univ : Finset σ).Nonempty :=
  card_pos.mp (Nat.lt_of_lt_of_le (by decide) c.full_card)

theorem y_zero : a.bar.y univ = 0 := by
  have z := c.grades.full univ c.full_card (by rw [← a.key, c.rent]; rfl)
  rw [raw_y c.rent]
  change w.pose.take _ _ (a.batch.grit _ _).y = _
  rw [z]
  funext q
  rw [Pose.take, seats_zero, Pi.zero_apply, Pi.zero_apply, (linear_toGlass ..).map_zero, smul_zero]
  rfl

theorem y_print (hi : I.Nonempty) : w.place.Engraved w.field (a.bar.y I) (a.y I) :=
  ⟨h.printed (Mobile.sum I c.mobile) (a.tune (c.grades.cabY hi)) _,
    fun _ hq => ⟨_, (c.hot.wave hi _ hq).1⟩⟩

theorem F_print (hi : I.Nonempty) : w.place.Engraved w.field (a.bar.F I) (a.F I) :=
  ⟨h.printed (Mobile.sum I c.mobile) (tuned c.grades hi rfl) _,
    fun _ hq => ⟨_, (c.hot.wave hi _ hq).2⟩⟩

theorem control (hi : I.Nonempty)
    (s : ∀ q ∈ w.Here, SW.Slice axis (a.bar.y I q)) :
    w.field.Control w.room.w (a.y I) where
  hol _ hx := top_hol (c.hot.wave hi _ (h.up hx)).1
  bound := by
    obtain ⟨q, b, _⟩ := c.hot.depth hi
    exact ⟨q, fun _ hx => b _ (h.up hx)⟩
  slice _ hx := s _ (h.up hx)

theorem soft_full [FourierTheory] {x} (hx : x ∈ w.field.area) :
    a.soft x = a.F univ x := by
  rw [F, raw_F c.rent]
  exact h.soft_read (tuned c.grades c.full c.rent) hx

variable [Forge.Smith] {x : Pnt}

omit c in
private theorem stamp (h : Patron w) (a : Leaf w σ) : a.bar.Impression w.field :=
  Forge.Smith.impression h.stage.axial

theorem fee (i : σ) (hx : x ∈ w.field.area) :
    a.F {i} x = w.field.lin (a.p i) (a.y {i}) x := by
  have m := (stamp h a).op {i} a.p _ c.freq (c.y_print (singleton_nonempty _))
  rw [sum_singleton] at m
  exact (c.eqs.single i (h.up hx)).trans (h.read_top m hx)

theorem pnl (hi : I.Nonempty) (hx : x ∈ w.field.area) :
    a.F I x = w.field.pnl a.p a.y I x := by
  have e := c.eqs.pre_eq hi (h.up hx)
  rw [Forge.Bar.pre, Pi.sub_apply] at e
  rw [Patch.pnl, Pi.add_apply, ← h.read_top ((stamp h a).op I a.p _ c.freq (c.y_print hi)) hx,
    ← h.read_top ((stamp h a).src I a.p a.y c.freq fun _ _ => c.y_print) hx]
  exact sub_eq_iff_eq_add'.mp e

variable [FourierTheory]

/-- Soft source. We may pick a convenient strict-subset description,
notably when using quad for a pair. -/
theorem soft_src (Y : Finset σ → Wave)
    (hy : ∀ J, J ⊂ univ → J.Nonempty → a.y J = Y J)
    (hx : x ∈ w.field.area) :
    a.soft x = w.field.src a.p Y univ x := by
  have m := (stamp h a).src univ a.p Y c.freq fun J hj hn =>
    hy J hj hn ▸ (c.y_print hn)
  rw [c.soft_full hx, ← h.read_top m hx, ← c.eqs.pre_eq c.full (h.up hx),
    Forge.Bar.pre, Forge.Bar.op, c.y_zero, linear_zero, sub_zero]
  rfl

/-- Soft Ward identity. -/
theorem soft_div [dσ : DecidableEq σ] (hx : x ∈ w.field.area) :
    w.field.div w.room.offset a.soft x +
      ∑ i, w.field.bendOn (a.p i) (a.y {i}) (a.F (univ.erase i) x) x = 0 := by
  obtain rfl : dσ = Classical.typeDecidableEq σ := Subsingleton.elim _ _
  have p := c.F_print c.full
  have m : w.place.Engraved w.field (a.bar.F univ) a.soft :=
    ⟨fun _ hq => (p.1 hq).trans (c.soft_full hq).symm, p.2⟩
  have d := h.press.div (by rw [a.hz, c.rent]; exact h.stage.rent) m
    (p := a.bar.Hz univ) (q := w.room.offset)
  rw [← h.read_top d hx]
  refine Eq.trans ?_ (c.eqs.ward c.full_card (fun J _ => c.solves J) _ (h.up hx))
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  exact (h.read_top (h.press.bend (c.freq i) (c.y_print (singleton_nonempty _)) _) hx).symm

/-- Peak at a complementary row. -/
theorem peak (hi : I.Nonempty) (lt : I.card < Fintype.card σ)
    (i) (charge : a.total I = w.back i)
    (four : ∀ q ∈ w.Here, (w.incoming i q).rest (a.bar.F I q) = 0) :
    w.Peak i (redeem o n w.s w.t i (a.grit I).F) (a.F I) where
  hol _ hx := top_hol (c.hot.wave hi _ (h.up hx)).2
  symm _ hx := c.hot.symm hi _ (h.up hx)
  four x hx := by
    have := four _ (h.up hx)
    rw [incoming, w.apr_top] at this
    exact this
  div x hx :=
    have m : w.place.Engraved w.field (a.bar.Hz I) (w.opp i) := by
      rw [a.hz, charge]
      exact h.freq_back i
    (h.read_top (h.press.div m (c.F_print hi)) hx).symm.trans
      (c.eqs.div hi (fun J hj hn =>
        c.solves J hn (lt_of_le_of_lt (card_lt_card hj) lt)) _ (h.up hx))
  formula x hx := by
    rw [F, raw_F charge]
    exact h.redeem_read (tuned c.grades hi charge) hx

end Closed
end Leaf

/-! ## Both packets -/

section
variable (w)

def pairLeaf (i : Leg n.kind) (d : IOU) (f : Spark) : Leaf w Bool where
  batch := w.pairPack i d f
  r j := if j then w.back i else w.leg i
  p j := if j then w.opp i else w.freq i

def edgeLeaf (e : Edge n.kind) (f : Part → Spark) : Leaf w Part where
  batch := w.edgePack e f
  r := w.leg ∘ dims.hit e
  p := w.freq ∘ dims.hit e

def receipt : Chest w where
  pill i f := (w.pairLeaf i 0 f).y {false}
  fane i d := (w.pairLeaf i d 0).y {true}
  weave e f := (w.edgeLeaf e f).y
  peakD i d := (w.pairLeaf i d 0).F {true}
  peakW e f h := (w.edgeLeaf e f).F (univ.erase h)

end

omit [Size] [Socket] in
private theorem blank {j} : Tender b j 0 := ⟨.const _, .zero⟩

namespace Patron
variable [FrameTheory] (h : Patron w)
include h

theorem pair (i) {d f} (hd : w.pod.Ready d) (hf : Tender b n.date.val f) :
    (w.pairLeaf i d f).Closed h where
  grades := by
    let r := (w.pairLeaf i d f).r
    have key : (fun j => (r j).key) = (fun j => bif j then -w.stamp i else w.stamp i) := by
      funext j
      cases j
      · rfl
      · exact zero_sub _
    have coin : (fun j => (r j).coin) =
        (fun j => bif j then w.s.cash*b.mz - w.hz i else w.hz i) := by
      funext j
      cases j <;> rfl
    change Gemmed _ _ _ (fun j => (r j).key) (fun j => (r j).coin)
    rw [key, coin]
    exact (h.oar.pair i hd hf).gemmed
  many := by simp
  rent := by
    rw [Leaf.total, Fintype.sum_bool]
    exact sub_add_cancel _ _
  freq
    | false => h.stage.freq i
    | true => h.freq_back i
  mobile
    | false => h.mobile_leg i
    | true => h.mobile_back i
  hot := (h.two i hd hf).hot
  eqs := (h.two i hd hf).equations
  solves I hn h := by
    rw [Fintype.card_bool] at h
    have := hn.card_pos
    omega

omit h [FrameTheory] [Socket] [Forecast] [Zoom] [Size] in
private theorem many : 2 ≤ Fintype.card Part := by
  change 2 ≤ Fintype.card (ZMod dims.order)
  rw [ZMod.card]
  exact (by decide : 2 ≤ 40000).trans dims.big

theorem edge {e f} (he : ¬ dims.Feature e) (hf : ∀ i, Tender b n.date.val (f i)) :
    (w.edgeLeaf e f).Closed h where
  grades := (h.oar.edge e hf).gemmed
  many := many
  rent := h.stage.sum e he
  freq _ := h.stage.freq _
  mobile _ := h.mobile_leg _
  hot := (h.verified.new he hf).hot
  eqs := (h.verified.new he hf).equations
  solves := (h.verified.new he hf).solves

end Patron

/-! ### Identifications -/

section
variable (w)
section
variable (i : Leg n.kind) (d : IOU) (f : Spark)

theorem forward : (w.pairLeaf i d f).total {false} = w.leg i :=
  sum_singleton _ _

theorem return_row : (w.pairLeaf i d f).total {true} = w.back i :=
  sum_singleton _ _

theorem forward_y : (w.pairLeaf i d f).y {false} = w.receipt.pill i f := by
  have e : (w.pairLeaf i d f).grit {false} = (w.pairLeaf i 0 f).grit {false} :=
    w.up i d f
  change _ = (w.pairLeaf i 0 f).y _
  rw [Leaf.y, Leaf.y, Leaf.raw_y (forward ..), Leaf.raw_y (forward ..), e]

theorem return_pair : (w.pairLeaf i d f).y {true} = w.receipt.fane i d ∧
    (w.pairLeaf i d f).F {true} = w.receipt.peakD i d := by
  have e : (w.pairLeaf i d f).grit {true} = (w.pairLeaf i d 0).grit {true} :=
    w.down i d f
  change _ = (w.pairLeaf i d 0).y _ ∧ _ = (w.pairLeaf i d 0).F _
  rw [Leaf.y, Leaf.y, Leaf.F, Leaf.F, Leaf.raw_y (return_row ..), Leaf.raw_y (return_row ..),
    Leaf.raw_F (return_row ..), Leaf.raw_F (return_row ..), e]
  exact ⟨rfl, rfl⟩

end

theorem single_edge (e f i) :
    (w.edgeLeaf e f).y {i} = w.receipt.pill (dims.hit e i) (f i) := by
  have charge : (w.edgeLeaf e f).total {i} = w.leg (dims.hit e i) := sum_singleton _ _
  have v : (w.edgeLeaf e f).grit {i} =
      (w.pairLeaf (dims.hit e i) 0 (f i)).grit {false} := w.clone e f i
  change _ = (w.pairLeaf _ 0 (f i)).y _
  rw [Leaf.y, Leaf.y, Leaf.raw_y charge, Leaf.raw_y (forward ..), v]
end

namespace Patron
variable [FrameTheory] (h : Patron w)
include h

theorem hole {e} (f) (he : ¬ dims.Feature e) (i) :
    (w.edgeLeaf e f).total (univ.erase i) = w.back (dims.hit e i) :=
  (eq_sub_iff_add_eq.mpr <|
    (sum_erase_add _ (w.edgeLeaf e f).r (mem_univ i)).trans (h.stage.sum e he))

variable [FourierTheory]

/-! ### Joint receipts -/

section
variable {J R : Type} [Reps J R]

theorem lifts_pill (i) (f : J → Spark) (good : ∀ j, Tender b n.date.val (f j))
    (lifts : LiftsPacket (fun j => ((w.pairLeaf i 0 (f j)).grit {false}).y)) :
    LiftsOn (fun z => w.receipt.pill i (f z.1) z.2) {z : J × Pnt | z.2 ∈ w.field.area} := by
  have g (j) :=
    ((h.pair i Atlas.Ready.zero (good j)).grades.cabY (singleton_nonempty false)).cabin
  refine (h.lifts_take lifts g (h.smooth_leg i) .metric).congr fun z _ => ?_
  exact congrFun (Leaf.raw_y (forward ..)).symm (Forge.top z.2)

theorem lifts_peak {σ} [Fintype σ] (a : J → Leaf w σ) (grades : ∀ j, (a j).Graded)
    (i) {I : Finset σ} (hi : I.Nonempty) (price : ∀ j, (a j).total I = w.back i)
    (lifts : LiftsPacket (fun j => ((a j).grit I).F)) :
    LiftsOn (fun z => (a z.1).F I z.2) {z : J × Pnt | z.2 ∈ w.field.area} :=
  (h.lifts_take lifts (fun j => ((grades j).cabF hi).cabin) (h.smooth_back i) .density).congr
    fun z _ => congrFun (Leaf.raw_F (price z.1)).symm (Forge.top z.2)

omit h [FrameTheory] [Socket] [Forecast] [Zoom] [Size] [FourierTheory] in
private theorem missing (i : Part) : (univ.erase i).Nonempty := by
  rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ]
  exact Nat.sub_pos_of_lt many

theorem joint [Tabular J] : w.ChestJoint (J := J) w.receipt where
  lifts_pill i f g p l :=
    h.lifts_pill i f g
      (h.oar.tiller.pair i (fun _ => Atlas.Ready.zero) ⟨0, Price.zero⟩ (.const _)
        g p l _ (singleton_nonempty _)).1
  lifts_peakD i d g p l :=
    h.lifts_peak (fun j => w.pairLeaf i (d j) 0)
      (fun j => (h.pair i (g j) blank).grades) i (singleton_nonempty true)
      (fun _ => return_row ..)
      (h.oar.tiller.pair i g p l (fun _ => blank) ⟨0, Price.zero⟩ (.const _)
        _ (singleton_nonempty _)).2
  lifts_peakW {e} he f g p l i :=
    h.lifts_peak (fun j => w.edgeLeaf e (f j))
      (fun j => (h.edge he (g j)).grades) _ (missing i)
      (fun _ => h.hole _ he i)
      (h.oar.tiller.edge e g p l _ (missing i)).2

end

omit h [Request] [Design] [Forecast] [Size] [Socket] [FrameTheory] [FourierTheory] in
private theorem lifts_diag {F : Wave} {S : Set Pnt}
    (l : LiftsOn (fun z : K × Pnt => F z.2) {z | z.2 ∈ S}) : LiftsOn F S :=
  l.comp ((LiftsOn.const 0).pair .id) fun _ hx => hx

omit h [FrameTheory] [FourierTheory] in
private theorem lifts_const {e} {f} (c : Cabin o e f) : LiftsPacket (fun _ : K => f) :=
  LiftsOn.id.snd.post c.lifts

theorem lifts_one (i) {f} (hf : Tender b n.date.val f) :
    LiftsOn (w.receipt.pill i f) w.field.area :=
  have c := ((h.pair i Atlas.Ready.zero hf).grades.cabY (singleton_nonempty false)).cabin
  lifts_diag (h.lifts_pill i (fun _ : K => f) (fun _ => hf) (lifts_const c))

/-! ### Pair -/

variable [Forge.Smith]

theorem primary (i) {f} (hf : Tender b n.date.val f) :
    w.Primary i f (w.receipt.pill i f) := by
  have c := h.pair i Atlas.Ready.zero hf
  have t := h.two i Atlas.Ready.zero hf
  have s : Set.EqOn (w.field.lin (w.freq i) (w.receipt.pill i f)) 0 w.field.area :=
    fun _ hx => (c.fee false hx).symm.trans (t.primary (h.up hx))
  exact
    { primary := {
        toControl := c.control (singleton_nonempty false) (t.slice false)
        solves := six s
        lifts := h.stage.lab_lifts i (h.lifts_one i hf) }
      lab := t.lab
      solves := fun _ hx => s hx }

theorem reverse (i) {d} (hd : w.pod.Ready d) : w.receipt.Reverse i d := by
  have c := h.pair i hd blank
  have t := h.two i hd blank
  have peak := c.peak (singleton_nonempty true) (by simp) i (return_row ..) t.four
  have eq : Set.EqOn (w.receipt.peakD i d)
      (w.field.lin (w.opp i) (w.receipt.fane i d)) w.field.area :=
    fun _ hx => c.fee true hx
  have back : ((w.pairLeaf i d 0).grit {true}).F =
      force o.rig 0 (lay o n w.s w.t i d) := w.payback i d 0
  rw [back] at peak
  refine {
    debt := {
      toControl := c.control (singleton_nonempty true) (t.slice true)
      solves := ?_ }
    lab := ?_
    peak := peak
    peak_eq := fun _ hx => eq hx }
  · intro x hx
    exact (congrArg _ (eq hx).symm).trans (peak.four _ hx)
  · intro x hx
    have e := t.debt _ (h.up hx)
    rw [incoming, w.apr_top] at e
    exact e

omit h [Request] [Design] [Forecast] [Size] [Socket] [FrameTheory] [FourierTheory] [Forge.Smith] in
private theorem bend_zero (p : Patch) (r y x) : p.bendOn r y 0 x = 0 := by
  funext i; simp [Patch.bendOn]

theorem pairing (i) {d f} (hd : w.pod.Ready d) (hf : Tender b n.date.val f) :
    w.receipt.Pairing i d f where
  soft x hx := by
    let Y (I : Finset Bool) :=
      if false ∈ I then w.receipt.pill i f else w.receipt.fane i d
    refine (h.pair i hd hf).soft_src Y ?_ hx
    intro J hj hn
    have hi : J.card < 2 := card_lt_card hj
    obtain ⟨j, rfl⟩ := card_eq_one.mp (le_antisymm (Nat.le_of_lt_succ hi) hn.card_pos)
    cases j
    · exact forward_y ..
    · exact (return_pair ..).1
  div x hx := by
    have d' := (h.pair i hd hf).soft_div hx
    have s : (w.pairLeaf i d f).F {false} x = 0 :=
      (h.two i hd hf).primary (h.up hx)
    rw [Fintype.sum_bool, show univ.erase true = {false} from rfl,
      show univ.erase false = {true} from rfl,
      s, bend_zero, zero_add, forward_y, (return_pair ..).2] at d'
    exact d'

/-! ### Wedge -/

section
variable {e : Edge n.kind} {f : Part → Spark}
variable (he : ¬ dims.Feature e) (hf : ∀ i, Tender b n.date.val (f i))
include he hf

theorem peak_edge (i) :
    w.Peak (dims.hit e i) (WM o 0 n w.s w.t e f i) ((w.edgeLeaf e f).F (univ.erase i)) :=
  (h.edge he hf).peak (missing i) (card_lt_card (erase_ssubset (mem_univ _)))
    _ (h.hole f he i) ((h.verified.new he hf).four i)

theorem aperture (i) :
    w.field.Open w.room.w (w.edgeLeaf e f).p i (w.edgeLeaf e f).y where
  primary j _ := by
    rw [w.single_edge]
    exact (h.primary (dims.hit e j) (hf j)).primary
  control I hi hn :=
    have ne : I.Nonempty := card_pos.mp (by omega)
    have proper : I ≠ univ := by rintro rfl; exact hi (mem_univ _)
    (h.edge he hf).control ne ((h.verified.new he hf).slice I ne proper)
  virtual I hi hn := by
    have ne : I.Nonempty := card_pos.mp (by omega)
    have c := h.edge he hf
    apply six
    intro x hx
    exact (c.pnl ne hx).symm.trans
      (c.solves I ne (lt_of_le_of_lt (card_lt_card hi)
        (card_lt_card (erase_ssubset (mem_univ _)))) (h.up hx))
  missing x hx := by
    rw [← (h.edge he hf).pnl (missing i) hx]
    exact (h.peak_edge he hf i).four x hx
  lab x hx := by
    have := (h.verified.new he hf).lab i _ (h.up hx)
    rw [incoming, w.apr_top] at this
    exact this

theorem wedge : w.receipt.Wedge e f where
  single := w.single_edge e f
  aperture := h.aperture he hf
  peak := h.peak_edge he hf
  peak_eq i _ hx := (h.edge he hf).pnl (missing i) hx
  soft _ hx := (h.edge he hf).soft_src _ (fun _ _ _ => rfl) hx
  div x hx := by
    have := (h.edge he hf).soft_div hx
    simp only [w.single_edge] at this
    exact this

end

/-! ### Old ray payment and finish -/

omit [Forge.Smith] in
theorem old_ray {e r a} (he : dims.Feature e) (hr : n.prev? = some (r, a))
    {f} (hf : ∀ i, Tender b n.date.val (f i))
    {x} (hx : x ∈ w.field.area) :
    w.atTV (WRow o n w.s w.t r e f) x =
      (w.old r (Forge.top x)).test ((w.wBar e f).F univ (Forge.top x)) := by
  let L := w.edgeLeaf e f
  have g : L.Graded := (h.oar.edge e hf).gemmed
  have eq : L.total univ = _ := h.stage.sum_old he hr
  have full : (univ : Finset Part).Nonempty := card_pos.mp ((by decide : 0 < 2).trans_le many)
  change _ = (w.old r (Forge.top x)).test (L.bar.F _ _)
  rw [Leaf.raw_F eq]
  exact h.ray_read (k := .host n.date.val) (Leaf.tuned g full eq) (h.parent_charge hr)
    (Or.inr ⟨_, rfl, Node.prior_lt hr⟩) hx (h.stage.old hr _ (h.up hx))

theorem success : w.Success w.receipt where
  toHC := h.hc
  primary := h.primary
  reverse := h.reverse
  pairing := h.pairing
  wedge := h.wedge
  leading he hr f q hf hp x hx := by
    rw [h.old_ray he hr hf hx]
    exact h.verified.old he hr hf hp x hx
  joint := h.joint

end Patron
end Ore.Wager
end

/-! ## Providers -/

open ZoomCalc Place Elastic Elastic.Symbol G.Head

section
variable [Request] [Design] [Forecast] [E.Size] [Socket] [Charter]
variable [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
variable [Geo.Camera] [G.Bank] [Calder] [World] [TourTheory] [PaneTheory] [Pane.Factory]

theorem insured [Zoom] {i z o} (h : Office.Honest i z o) :
    Nonempty (ClaspDesk.Insurance o) :=
  ClaspDesk.insure h.package.guide h.hot h.tour h.package.authentic
    (fun _ e => (h.package.coupled.runsE e).windows)

variable [Axis.Theory] [Wire] [ElemTheory] [FourierTheory] [ArcTheory]
  [IntegrationTheory] [GenericTheory] [ClockTheory] [RawTheory]

public theorem provideClasp : ClaspTheory where
  clasp h := (insured h).elim fun H => H.clasp
  awning h := (insured h).elim fun H => H.awning

public theorem provideHive [Ore.Forge.Smith] : Ore.Hive where
  chest h _ _ he hl ho hv := (insured h).elim fun H =>
    ⟨_, Ore.Wager.Patron.success ⟨H.toRig, H.clasp, H.awning, he, hl, ho, hv⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Kiln.provideClasp
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Kiln.provideHive

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
