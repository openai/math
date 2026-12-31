module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Coat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.CompareDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Compare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Force
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Synthesizing canonical certificates

There are two types of session:
* stationary (nominal, for all colors),
* moving (a clean variation, early).

In either case use an arc of low inputs; we have the actual solves.
We use the publication channels of `Canon.Force` to build a second
density (same conormal geometry as in `Coat`, more outputs). This
has mesh certificates (`backs`) and matches sources for the actual
waves through variation (`tracks`). Thus we can use `Canon.post`.

Outputs: the constraint estimates of `Glaze`. For the sharp comparison
we are left with a cleanly posed conormal variation problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

public section
noncomputable section

open Ep (K printGain linLowLF lineScene calBurst liveBurst darkWindow liveWindow)
open Ep (PrintKit BurstKit ToneKit)
open ER Packet Canon
open scoped Accelerate

variable [Epoch] {c : Tint} {q : ℋ (Seat c)} {k : ℋ (X 3)} {b : ℋ Glyph}
variable {i : ℋ ℤ} {m : ℋ Pixel} {x : ℋ (X 4)}

/-! ## Sessions -/

@[expose] section

/-- Data for comparison at one spot, one emission epoch; validity
conditions in `Prepared`. Use an arc of actual data, plus the clean
background and bursts. We encode the burst variation by the base
variation `delta` with waves and force at every pixel (before bias
subtraction); with `window` we can publish for the canonical comparison. -/
structure Session where
  arc : ℝ → Low
  gain : ℝ
  window : Window
  delta : Base
  waves : Pixel → Finset Slot → CT
  source : Pixel → CT

namespace Session

def vel (d : Session) (m : Pixel) : Burst where
  b := d.delta
  wave := d.waves m
  force := d.source m

section
variable [Cur]

/-- Stationary; gain zero so all variations trivial. -/
def still (q : Seat c) : Session where
  arc _ := scene c
  gain := 0
  window := darkWindow q.loom
  delta := 0
  waves := 0
  source := 0

/-- Moving session; used with clean variations on early printers. -/
def live (q : Seat c) (i : ℤ) (l : LF) : Session where
  arc := lineScene l
  gain := printGain
  window := liveWindow i l q.loom
  delta := Ep.dPrint false i l
  waves m := (liveBurst i c m l).wave
  source m := (liveBurst i c m l).force

/-- The actual track uses mesh force for the source, to ease
tracking the Taylor coefficient. -/
def run (d : Session) (q : Seat c) (i : ℤ) (k : X 3) (b : Glyph) : Track where
  env t := air c (d.arc t) i
  u t := q.U k b (d.arc t) i
  source t := q.load k b (d.arc t) i
  gain := d.gain
  reset := 4 * d.window.reset

end

/-- The session meets the low and pixel hypotheses.
No mode dependence; publish from these (clean) differentiated
calculations before committing to synthesis at any given mode. -/
structure Prepared (d : ℋ Session) (q : ℋ (Seat c)) (i : ℋ ℤ) : Prop where
  enter [Cur] : d.arc 0 = scene c
  arc : LowArc d.arc
  gain : K.Bd 1000 d.gain
  sources [Cur] (m : Pixel) :
    d.source m = d.gain • K.pcoeff .arc (fun t => actual c (d.arc t) i m) 1
  change : Ev (∀ x,
    d.gain • K.pcoeff .arc (fun t => (air c (d.arc t) i).pack x) 1 = d.delta.pack x)
  lights {m : ℋ Pixel} (hm : Exhibit q m) :
    Lit c.x c.h m.polar (calBurst i c m) (d.vel m) d.window ∧
    Fits c.h m.polar (calBurst i c m) (d.vel m) d.window m.payload
  mute {m : ℋ Pixel} (hm : Exhibit q m) {x : ℋ (X 4)} (hx : Here x) (hh : ¬ Pixel.Hit m x) :
    ∃ j, Burst.Mute m.polar (calBurst i c m) j x ∧ Burst.Mute m.polar (d.vel m) j x
  path {s : PlotKind} {m : ℋ (ℝ → Pixel)}
      (hm : ∀ t : ℋ ℝ, K.PlotDom s t → Exhibit q (m t)) (hp : Pixel.Path s m) :
    Burst.Path s (fun t => (m t).polar) (fun t => d.vel (m t))

end Session
end

private theorem Exhibit.loom (hm : Exhibit q m) : Ev (m.base.loom = q.loom) := by
  evt [hm.base] with e
  rw [e]
  rfl

namespace Session

-- Replacing the base doesn't affect mute (uses singleton waves).
-- Generic helper to avoid an expensive defeq.

private theorem mute_rebase {p : ℋ Polar} {u : ℋ Burst} {j : Slot}
    (h : Burst.Mute p u j x) (n : ℋ Base) :
    Burst.Mute p ⟨n, u.wave, u.force⟩ j x := h

theorem still_prepared [BurstKit] (q : ℋ (Seat c)) (i : ℋ ℤ) : Prepared (still q) q i where
  enter := rfl
  arc := {
    good _ _ := scene_ok c
    plot := ⟨fun _ _ => Scale.Plot.zero, fun j hj i => .const ((scene_ok c).drive j hj i).pays⟩
  }
  gain := Scale.Bd.zero
  sources m := (zero_smul ℝ _).symm
  change := Ev.all fun _ => zero_smul ℝ _
  lights hm := BurstKit.cal i hm.valid hm.loom
  mute hm x hx hh := by
    obtain ⟨j, hj⟩ := BurstKit.mute i hm.valid (scene_ok c) hx hh
    refine ⟨j, (mute_rebase hj (Ep.nom c.sender) :), fun _ _ w => Scale.Negl.zero.congr (Ev.all ?_)⟩
    intro
    exact (pds_zero w).symm
  path _ _ := by
    refine ⟨fun _ _ => Ev.all (by intro; rfl),
      fun _ _ _ => Scale.Plot.zero.congr (fun _ _ => Ev.all ?_)⟩
    intro
    exact (smul_zero _).symm

theorem live_prepared [PrintKit] [BurstKit] (q : ℋ (Seat c)) (i : ℋ ℤ)
    (hc : c ≠ .act) {h : ℋ TenF} (hh : Ep.Clean h) :
    Prepared (live q i (linLowLF h)) q i where
  enter := line_scene_zero hc _
  arc := line_arc (PrintKit.clean_dir hh)
  gain := PrintKit.gain.1.mono (by norm_num)
  sources _ := rfl
  change := by
    simp only [live, air, early_sender hc]
    exact PrintKit.coeff.mono fun h => h false i _
  lights hm := BurstKit.live i hc hm.valid hm.loom hh
  mute hm _ hx no := BurstKit.live_mute i hc hm.valid (PrintKit.clean_dir hh) hx no
  path hm hp := BurstKit.live_path i hc (fun t ht => (hm t ht).valid) hp (PrintKit.clean_dir hh)

/-! ## Publication -/

/-- Canonical reports (per pixel: forces and certificates, through comparison). -/
def reports [Cur] (d : Session) (c : Tint) (i : ℤ) : Forces Ink :=
  fun m => publish c.x c.h m.polar (calBurst i c m) (d.vel m) d.window

@[expose] section
variable [Cur]

/-- Conormal density synthesizing the reports. -/
def record (d : Session) (q : Seat c) (i : ℤ) (k : X 3) (b : Glyph) : Plate :=
  q.density k b (d.reports c i)

/-- Canonical variation of the source. -/
def fresh (d : Session) (c : Tint) (i : ℤ) : Forces IdS :=
  fun m => newForce (d.reports c i m)

end

/-! ## Projection onto channels

Project by fixed row selection; density construction commutes with this
(including smoothing), so we can match at pixel level. -/

section Projection
variable (a : IdS → Ink)

private def read : (Ink → ℂ) →L[ℝ] (IdS → ℂ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (a j)

private def project (f : Forces Ink) : Forces IdS :=
  fun m x j => f m x (a j)

private theorem project_channel {f : ℋ (Forces Ink)} {p : ℝ}
    (h : Channel q p f) : Channel q p (project a f) where
  sym hm _ hx := ((h.sym hm hx).clm (read a) :)
  plot hm hp _ hx := ((h.plot hm hp hx).map (read a) :)
  mute hm _ hx no := fun r =>
    Scale.Bd.of_dom ((h.mute hm hx no r).dom.clm (read a))

variable [Cur] (q : Seat c) (k : X 3) (b : Glyph)

private theorem project_density (f : Forces Ink) :
    column (q.density k b f) a = q.density k b (project a f) := by
  funext y
  change read a (∑ σ, q.strip k b f σ y) = ∑ σ, q.strip k b (project a f) σ y
  rw [map_sum]
  exact Finset.sum_congr rfl (fun σ _ =>
    congrFun (K.recon_map (q.seed k b f σ) (read a)).symm y)

end Projection

section
variable [Cur] (d : Session) (q : Seat c) (i : ℤ) (k : X 3) (b : Glyph)

private theorem project_F :
    project Ink.F (d.reports c i) = actual c (scene c) i := by
  funext m x j
  exact (publish_F c.x c.h m.polar (calBurst i c m) (d.vel m) d.window x j :)

theorem record_F : column (d.record q i k b) Ink.F = q.paint k b (scene c) i := by
  rw [record, project_density, project_F]

theorem record_new :
    column (d.record q i k b) Ink.new = q.density k b (d.fresh c i) :=
  (project_density Ink.new q k b (d.reports c i) :)

private theorem project_dF (m : Pixel) :
    project Ink.dF (d.reports c i) m =
      d.source m - (4*d.window.reset) • actual c (scene c) i m := by
  funext x j
  exact (publish_dF c.x c.h m.polar (calBurst i c m) (d.vel m) d.window x j :)

end

/-! ## From pixels to channels -/

private theorem path_rebase {s : PlotKind} {p : ℋ (ℝ → Polar)} {u : ℋ (ℝ → Burst)}
    (h : Burst.Path s p u) (n : ℋ Base) :
    Burst.Path s p (fun t => ⟨n, (u t).wave, (u t).force⟩) :=
  ⟨fun _ _ => Ev.all (by intro; rfl), h.single⟩

variable {d : ℋ Session}

namespace Prepared
open scoped Price

variable (hd : Prepared d q i)
include hd

private theorem differentiate_mesh [Cur] (k : X 3) (b : Glyph) (x : X 4) :
    (d.run q i k b).dSource x = q.blend k b (project Ink.dF (d.reports c i)) x := by
  simp only [Track.dSource, run, Seat.load, Pi.sub_apply, Pi.smul_apply, Scale.pcoeff_apply,
    hd.enter, Seat.blend_sum, Scale.pcoeff_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [project_dF, hd.sources]
  simp only [Pi.sub_apply, Pi.smul_apply, Scale.pcoeff_apply, Scale.pcoeff_smul, smul_sub]
  rw [smul_comm d.gain, smul_comm (4*d.window.reset)]

variable [Ladder]

theorem channels [BurstKit] : Channel q 200000 (d.reports c i) where
  sym hm _ hx := hm.kernel_sym ((hd.lights hm).1.sym hx) (by price only [gaps c])
  plot hm hp _ hx := by
    have p := BurstKit.path i (fun t ht => (hm t ht).valid) hp (scene_ok c)
    apply kernel_plot hp
    exact (Lit.plot (fun t ht => (hd.lights (hm t ht)).1)
      hp.polar (path_rebase p (Ep.nom c.sender) :) (hd.path hm hp) hx :)
  mute hm _ hx no := by
    obtain ⟨_, a, b⟩ := hd.mute hm hx no
    exact hm.kernel_mute ((hd.lights hm).1.mute hx a b)

theorem fresh_channel [BurstKit] : Channel q 200000 (d.fresh c i) :=
  (project_channel Ink.new hd.channels :)

/-- How to read the published kernel in the canonical source channel. -/
theorem fresh_error (hm : Exhibit q m) (hx : Here x) {r : ℝ}
    (sz : DiscBound c.x c.h m.polar (calBurst i c m) (d.vel m) d.window x r) :
    let D : ℋ ℂ := incoming m.polar (calBurst i c m) (d.vel m) d.window x
    K.Bd r D ∧ K.Bd (r - 0.8*c.x)
      (kernel (d.fresh c i) m x - D • kernel (actual c (scene c) i) m x) := by
  intro D
  obtain ⟨a, b⟩ := hd.lights hm
  obtain ⟨e, f⟩ := a.discrepancy b hx sz
  refine ⟨e, f.congr (Ev.all ?_)⟩
  intro
  rw [smul_sub, smul_comm (m.polar.L ^ 2)]
  rfl

end Prepared

end Session

/-! ## Comparison -/

variable [Ladder] [ShortRoutes] [Ep.Photo] [Anchor] [Ep.TiltKit] [Ep.SightKit]
  [PrintKit]

namespace Session.Prepared
open scoped Dominance

variable {d : ℋ Session} (hd : Prepared d q i) (s : Shot q k b)
include hd s

private theorem settings :
    Clean (Ep.nom c.sender) d.delta d.window.chart ∧
    K.Bd 1000 (4*d.window.reset) := by
  -- Use any one pixel to read off window conditions.
  have w := (hd.lights (s.sample true mesh_zero)).1.window
  exact ⟨w.clean, by dominance only [w.reset]⟩

variable [BurstKit]

/-- Match actual sources through variation. -/
private theorem tracks : Tracks (q.front k) (d.record q i k b) (d.run q i k b) where
  source x hx := by
    refine (s.synthesis (scene_ok c) i hx.1).neg.congr (Ev.all ?_)
    intro
    simp only [neg_sub, record_F, run, hd.enter, Seat.paintLoad]
  dSource x hx := by
    refine ((project_channel Ink.dF hd.channels).synth s hx.1).neg.congr (Ev.all ?_)
    intro
    rw [neg_sub, hd.differentiate_mesh, record, project_density]

/-- The report density indeed has backing by the mesh certificates. -/
private theorem backs : Backs (Ep.nom c.sender) d.delta d.window.chart
    (q.front k) (d.record q i k b) dabs
    (fun j => (q.fee k j : ℂ)) (fun j => d.reports c i (q.touch k b j)) where
  card := dabs_card.mono (by norm_num)
  weight j _ := by dominance only [s.fee j]
  cert _ hj := ((hd.lights (s.touch hj)).1.cert :)
  synth x hx := by
    refine (hd.channels.synth s hx.1).neg.congr (Ev.all ?_)
    intro
    simp only [neg_sub, Complex.coe_smul, Seat.blend_sum, record]

variable [ToneKit]

private theorem ok : Track.Ok c.x (d.run q i k b) (Ep.nom c.sender) d.delta where
  regular _ ht := air_regular c (hd.arc.good _ ht) i
  close _ ht _ hx := (PrintKit.close c.sender i (hd.arc.good _ ht).lf hx).mono (by norm_num)
  arc _ hx := hd.arc.air_arc c i hx
  base x _ := by
    refine Scale.Negl.zero.congr ?_
    evt [PrintKit.zero] with z
    simp only [run, hd.enter]
    exact (sub_eq_zero.mpr (congrArg (fun b : Base => b.pack x) (z c.sender i))).symm
  base_var x _ := Scale.Negl.zero.congr
    (hd.change.mono fun h => (sub_eq_zero.mpr (h x)).symm)
  sol _ ht := s.loaded (hd.arc.good _ ht) i
  cost _ ht _ hx := (s.load_bd (hd.arc.good _ ht) i hx).mono (by norm_num)
  u_arc _ hx := s.U_arc hd.arc i hx
  gain := hd.gain
  reset := (hd.settings s).2

/-- Apply post-synthesis canonical comparison. -/
theorem synthesize : ∃ (w : ℋ CT) (V : ℋ (CF (Fin 4))),
    Compared c.x c.h (Ep.nom c.sender) d.delta d.window.chart
      (q.front k) (d.record q i k b) (d.run q i k b) w V :=
  Canon.post (hd.settings s).1 s.setup_nom (hd.channels.density s)
    (hd.backs s) (hd.ok s) (hd.tracks s)

end Session.Prepared

/-! ## Constraint bounds -/

open Session

namespace Shot
variable [BurstKit] [ToneKit] (s : Shot q k b)
include s

theorem constraint (i : ℋ ℤ) (hx : Ret.Out x) :
    K.Bd (-1.95*Ep.b) (q.bond k b (scene c) i x) := by
  obtain ⟨_, _, p⟩ := (still_prepared q i).synthesize s
  exact (p.constraint x hx :)

theorem dConstraint (hc : c ≠ .act) (i : ℋ ℤ)
    {h : ℋ TenF} (hh : Ep.Clean h) (hx : Ret.Out x) :
    K.Bd (-0.07*Ep.b) (printGain • K.pcoeff .arc
      (fun t => q.bond k b (lineScene (linLowLF h) t) i x) 1) := by
  obtain ⟨_, _, p⟩ := (live_prepared q i hc hh).synthesize s
  refine (p.dConstraint x hx).congr (Ev.all ?_)
  intro
  rw [Track.dConstraint, Pi.smul_apply, Scale.pcoeff_apply]
  rfl

end Shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
