module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Kit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Prelude

/-!
# Internal kernel liftability checks

Use the projector proofs on internal path pieces too; by reading at
rounded raw frequencies we can work on the full frequency lattice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Ultra ZoomCalc DSL Axis Head

variable [Zoom]

namespace Dock

/-! Reading dock ingredients suffices to check liftability. -/

private structure Raw where
  wing : Wing ℝ
  l : Launch ℝ
  pulse : ℝ → Pulse ℂ
  pos : ℝ → K4R
  atRoot : ℝ
  coef : ℂ

private structure Renders (d : Dock) (e : Hy Raw) (scale : Hy ℝ) : Prop where
  tracks : d.wing.TracksR d.l e.wing e.l scale
  pulse {t : K} {a : Hy ℝ} : Reads t a → (d.pulse t).Renders (e.pulse a)
  pos : Models d.pos e.pos
  root : Reads d.atRoot e.atRoot
  coef : Reads d.coef e.coef

private def Raw.point (e : Raw) (o : Use) (y : KMR) : KMR :=
  e.coef • (e.pulse e.atRoot).point o y

private def Raw.ink (e : Raw) (o : Use) (c t : ℝ) (y : KMR) : KMR :=
  e.coef • (e.pulse e.atRoot).emit ((c : ℂ) • (e.pulse t).send o y)

private theorem Renders.point {d : Dock} {e : Hy Raw} {scale : Hy ℝ}
    (h : d.Renders e scale) (o) : Models (d.point o) (e.point o) :=
  fun _ _ _ hy => h.coef.smul ((h.pulse h.root).point o trivial hy)

private theorem Renders.ink {d : Dock} {e : Hy Raw} {scale : Hy ℝ}
    (h : d.Renders e scale) (o) {c t : K} {a b : Hy ℝ} (hc : Reads c a) (ht : Reads t b) :
    Models (d.ink o c t) (e.ink o a b) :=
  fun _ _ _ hy => h.coef.smul ((h.pulse h.root).emit trivial
    (hc.ofK.smul ((h.pulse ht).send o trivial hy)))

private theorem sings {i : Type} [Finite i] {r : Clock i → K4 → Dock}
    (d : Hy (ClockR i → K4R → Raw)) {scale : Hy ℝ}
    (h : ∀ ⦃k⦄, CartInt k → ∀ ⦃t : Hy (ClockR i)⦄, Reads k t →
      ∀ ⦃x⦄ ⦃y : Hy K4R⦄, Reads x y → (r k x).Renders (d t y) scale) :
    Sings r where
  root := ⟨fun z => (d z.1 z.2).atRoot, fun _ hk _ hx => (h hk hx.fst hx.snd).root⟩
  low := ⟨fun z => (d z.1 z.2).wing.lowR (d z.1 z.2).l, fun _ hk _ hx =>
    (h hk hx.fst hx.snd).tracks.low⟩
  high := ⟨fun z => (d z.1 z.2).wing.highR (d z.1 z.2).l, fun _ hk _ hx =>
    (h hk hx.fst hx.snd).tracks.high⟩
  pos := ⟨fun z => (d z.1 z.2.1).pos z.2.2, fun _ hk _ hx =>
    (h hk hx.fst hx.snd.fst).pos trivial hx.snd.snd⟩
  point o := ⟨fun z => (d z.1 z.2.1).point o z.2.2, fun _ hk _ hx =>
    (h hk hx.fst hx.snd.fst).point o trivial hx.snd.snd⟩
  red := by
    refine ⟨fun z => let e := d z.1 z.2.1; let t := z.2.2.1
                     e.ink .C (-e.wing.tickR e.l scale t) t z.2.2.2, ?_⟩
    intro _ hk _ hx
    have s := h hk hx.fst hx.snd.fst
    have ht := hx.snd.snd.fst
    exact s.ink .C ((s.tracks.tick trivial ht).neg) ht trivial hx.snd.snd.snd
  blue := by
    refine ⟨fun z => let e := d z.1 z.2.1; let t := z.2.2.1
                     e.ink .T (e.wing.latchR e.l t) t z.2.2.2, ?_⟩
    intro _ hk _ hx
    have s := h hk hx.fst hx.snd.fst
    have ht := hx.snd.snd.fst
    exact s.ink .T (s.tracks.latch trivial ht) ht trivial hx.snd.snd.snd
  green := by
    refine ⟨fun z => let e := d z.1 z.2.1; let t := z.2.2.1
                     e.ink .T (1 - e.wing.latchR e.l t) t z.2.2.2, ?_⟩
    intro _ hk _ hx
    have s := h hk hx.fst hx.snd.fst
    have ht := hx.snd.snd.fst
    exact s.ink .T (Reads.one.sub (s.tracks.latch trivial ht)) ht trivial hx.snd.snd.snd

private theorem tracks_congr {f : Wing K} {l} {g g' : Hy (Wing ℝ)} {a scale}
    (h : f.TracksR l g a scale) (e : Ev (g = g')) :
    f.TracksR l g' a scale where
  low := h.low.congr (e.mono fun w => by rw [w])
  high := h.high.congr (e.mono fun w => by rw [w])
  latch _ _ _ ht := (h.latch trivial ht).congr (e.mono fun w => by beta_reduce; rw [w])
  tick _ _ _ ht := (h.tick trivial ht).congr (e.mono fun w => by beta_reduce; rw [w])

end Dock

variable [Request] [Design] [Forecast] {m : Menu} [E.Size]

namespace Kit

private def dockR (u : Kit m ℝ) (scale : ℝ) (j : Branch)
    (t : Mode m ℝ) (x : K4R) : Dock.Raw :=
  let s := score t
  let c := (u.wing s).chart
  let a := c.back j x
  { wing := u.wing s
    l := a.1
    pulse := fun b => u.pulseR scale s (whistle t) (a.1, b)
    pos := fun b => c.pos (a.1, b)
    atRoot := a.2
    coef := u.cut x * Stave.flareR 1 (c.pad x) * c.share j x * u.shadeR s a }

namespace Project

variable {k : Kit m K} {u : Hy (Kit m ℝ)} {scale : Hy ℝ}
  (p : k.Project u scale)
include p

private theorem renders_dock [Axis.RenderTheory] (j)
    {i : Mode m K} {n : Hy (Fin (dim m) → ℤ)} (hi : Clock.LatticeReads i n)
    {x : K4} {y : Hy K4R} (hx : Reads x y) :
    (k.dock j i x).Renders (u.dockR scale j (Clock.freqR n) y) scale := by
  obtain ⟨rk, ey⟩ := key hi
  obtain ⟨hp, hj⟩ := p.aperture rk hx
  obtain ⟨ha, hc⟩ := hj j
  have hw := p.roll.wing (score i).anchor
  obtain ⟨_, hs, w⟩ := p.speed
  refine ⟨Dock.tracks_congr (Axis.RenderTheory.tracksR hw hs (w _) ha.fst) ?_,
    fun ht => p.pulse rk (ha.fst.pair ht) ey, ?_, ha.snd,
    ((((p.cut trivial hx).ofK.mul (Stave.reads_flareR 1 hp)).mul hc.ofK).mul
      (p.shade rk ha).ofK)⟩
  · exact rk.anchor.mono fun e => by rw [e]; rfl
  · intro _ _ _ ht
    exact (hw.chart.pos trivial (ha.fst.pair ht)).congr
      (rk.anchor.mono fun e => by rw [e]; rfl)

theorem tune [Axis.RenderTheory] : k.Tune where
  sings j := Dock.sings
    (fun t y => u.dockR scale j (Clock.freqR (Clock.labelsR t)) y)
    (fun _ hi _ ht _ _ hx => p.renders_dock _ (Clock.latticeReads_labelsR hi ht) hx)
  buzz := by
    refine ⟨fun z => u.buzzR scale (Clock.freqR (Clock.labelsR z.1))
      (fun _ => z.2.2) z.2.1, ?_⟩
    intro a hi x hx
    have m : Models (fun _ : K4 => a.2.2) (fun _ => x.2.2) := fun _ _ _ _ => hx.snd.snd
    have e := p.buzz (Clock.latticeReads_labelsR hi hx.fst) m trivial hx.snd.fst
    rw [buzz_eq] at e
    exact e

end Project

/-- Projectable kit, not specifying its raw data. -/
@[expose] def Lace (k : Kit m K) : Prop :=
  ∃ u : Hy (Kit m ℝ), ∃ scale : Hy ℝ, k.Project u scale

namespace Lace

variable {k : Kit m K}

theorem tune [Axis.RenderTheory] (p : k.Lace) : k.Tune :=
  p.elim fun _ h => h.elim fun _ j => j.tune

theorem send (p : k.Lace) {i} (hi : CartInt i) (l o) {f : MF} (hf : Lifts f) :
    let g := k.segment (score i) (whistle i) l
    Lifts (fun t => (g.pulse t).send o (f (g.pos t))) := by
  obtain ⟨u, scale, p⟩ := p
  obtain ⟨y, hy⟩ := hf
  obtain ⟨a, ha⟩ := Reps.exists_reads l
  change Reads l a at ha
  obtain ⟨d, hd⟩ := Reps.exists_reads i
  let s : Hy (Mode m ℝ) := Clock.freqR (Clock.labelsR d)
  obtain ⟨rk, ey⟩ := Project.key (Clock.latticeReads_labelsR hi hd)
  let j := (score i).anchor
  refine ⟨fun t => (u.pulseR scale (score s) (whistle s) (a, t)).send o
    (y ((u.b.wing j).chart.pos (a, t))), ?_⟩
  intro _ _ _ ht
  exact (p.pulse rk (ha.pair ht) ey).send o trivial
    (hy trivial ((p.roll.wing j).chart.pos trivial (ha.pair ht)))

omit [E.Size] in
theorem badge (p : k.Lace) (h v j) : Lifts (k.badge h v j) := by
  obtain ⟨_, _, p⟩ := p
  obtain ⟨_, hv⟩ := Reps.exists_reads v
  exact ⟨_, p.badge h hv j⟩

end Lace

end Kit

namespace Skin

omit [E.Size] in section

theorem Setting.torque {s : Skin m} {a d} (g : s.Setting a d) (h x) :
    s.kit.torque h x = s.kit.torque h 0 := by
  cases e : s.wide with
  | false => rw [g.short e]; rfl
  | true =>
    obtain ⟨_, he⟩ := g.wide e
    rw [he.torque, he.torque]

theorem Setting.lace [TransferTheory] [FilterTheory]
    {s : Skin m} {a d} (g : s.Setting a d)
    {r : Hy (Roll m ℝ)} (c : s.b.Copy r)
    {w} (f : s.kit.Focus w) : s.kit.Lace := by
  obtain ⟨τ, hτ⟩ := Reps.exists_reads (fun h => s.kit.torque h 0)
  obtain ⟨u, hu⟩ := Reps.exists_reads s.kit.unit
  obtain ⟨t, ht⟩ := Reps.exists_reads s.kit.tiny
  obtain ⟨cut, hc⟩ := g.lifts
  refine ⟨⟨r, cut, (fun h _ => τ h), u, t⟩, stepR (max w 1),
    Kit.Feed.project ⟨c, hc, ?_, hu, ht, g.tiny_pos.ne'⟩ f
      ⟨_, lt_of_lt_of_le zero_lt_one (le_max_right w 1), le_max_left w 1, _,
        .mon _, .mon _⟩⟩
  intro h x _ _ _
  rw [g.torque h x]
  exact hτ h

end

end Skin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
