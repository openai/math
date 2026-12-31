module

import Mathlib.Geometry.Manifold.PartitionOfUnity
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.Spot.Player
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.Spot

/-!
# Interior play: waves and outer orders

Setup to play the matching games with the interior cell. We use edge
radar to arrange exact agreement of bill and edge readings; in
return we can fill in stages with wave transport and post-advance
matching. As well as game-playing we treat an independent mode:
a pinned phase correction with past vanishing on a single diamond.

Here we play the wave stages (B,C), and prepare through-forcing
and solve regular phase increments for stage A.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Reef _root_.Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Branching.Stab.Port SmoothBranching.Stab.Port
open Polar.Stream (Past darkWave darkPhase)
open Reef.Cove hiding diamond
open scoped Quick

attribute [local instance] staff

abbrev incident (c : Spot) (A : Hy DomeAmp) : Hy WaveFn := beamPair c.k c.i A

/-- Entering a stage. `A` is unscaled; gain is in `r`. -/
structure Start (c : Spot) (d : ℝ) (r : Role) (n : ℕ) (s : Stage)
    (A : Hy DomeAmp) (bg H : Hy Story) : Prop where
  run : c.pier.Run d r.kind n s (r.gain • A) r.force bg H
  built : r.kind ≠ .nonlinear → c.pier.Built d (n+1) (r.gain • A) bg

abbrev radarLog (c : Spot) (e : ℝ) (r : Role) (n : ℕ)
    (bg H : Hy Story) (ℓ : ℝ) : Hy View :=
  c.k.radar c.i e r n (c.border bg) (c.border H) ℓ

def Round (c : Spot) (e : ℝ) (r : Role) (n : ℕ) (s : Stage)
    (A : Hy DomeAmp) (bg H : Hy Story) (ρ : Receipt) :=
  Session
    (fun ℓ ↦ c.k.IGame c.i e n s r (c.incident A) ρ (c.radarLog e r n bg H ℓ))
    (fun _ u ↦ ∃ D : Hy Story,
      c.pier.Advance e r.kind n s (r.gain • A) r.force bg H D ∧
      c.k.Seen c.i e (c.border D) (logmix fun i ↦ u i))

def Win (c : Spot) (e : ℝ) (k : Kind) (n : ℕ) (s : Stage) (X : Hy Story)
    (R : Hy Res) (v : Hist View) :=
  ∃ D : Hy Story, c.pier.Ticket e k n s X R D ∧ c.k.Seen c.i e (c.border D) v

def Night (c : Spot) (e : ℝ) (r : Role) (n : ℕ) (s : Stage)
    (A : Hy DomeAmp) (bg H : Hy Story) (P : Hy (ℝ → Prop)) :=
  ∃ D : Hy Story,
    c.pier.Advance e r.kind n s (r.gain • A) r.force bg H D ∧ c.pier.Dark e P D

def DarkWin (c : Spot) (e : ℝ) (k : Kind) (n : ℕ) (s : Stage) (X : Hy Story)
    (R : Hy Res) (P : Hy (ℝ → Prop)) :=
  ∃ D : Hy Story, c.pier.Ticket e k n s X R D ∧ c.pier.Dark e P D

variable {c : Spot} {d e : ℝ} {r : Role} {k : Kind} {n : ℕ} {s : Stage}
  {A : Hy DomeAmp} {bg H X : Hy Story} {R : Hy Res} {S : Hy View}
  {ρ : Receipt} {P : Hy (ℝ → Prop)}

lemma Round.plays (h : c.Round e r n s A bg H ρ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : Y →L[ℝ] ℝ) :
    (c.cell A α).Plays c.k c.i (c.incident A) r ρ n s e bg H := by
  obtain ⟨m,w,p,f⟩ := h
  refine ⟨m,w,p,?_⟩
  intro i hi u hu
  obtain ⟨D,a,b⟩ := f i hi u hu
  refine ⟨H+D,fun _ ↦ a.run,fun hk ↦ ?_,?_⟩
  · simp only [add_sub_cancel_left]
    exact a.shift hk
  · simp only [Pi.add_apply,add_sub_cancel_left]
    exact b

namespace Start

abbrev slip [Spindle] (_ : c.Start d r n s A bg H) (ℓ : ℝ) : Hy Res :=
  c.pier.tab d r.kind n r.force bg H ℓ

variable [Spindle] [Loom] (h : c.Start d r n s A bg H)

lemma sample (g : c.Room d) (hs : s ≠ .c) (ℓ : ℝ) :
    c.pier.Quote d r.kind n s (r.gain • A) (h.slip ℓ) :=
  (Loom.report g.hall h.run hs).quote ℓ

lemma muted (g : c.Room d) (hs : s ≠ .c)
    (v : c.pier.Blackout d r.kind r.force P H) (ℓ : ℝ) :
    Ev (billMuted d P (h.slip ℓ)) :=
  ((Loom.report g.hall h.run hs).muted v).mono fun j ↦ j _

variable [Reduced.ReducedAPI]

lemma read (g : c.Tighten d e) (hs : s ≠ .c) (ℓ : ℝ) :
    Ev (c.Read e (h.slip ℓ) (c.radarLog e r n bg H ℓ)) :=
  radar g h.run.toTrial (Loom.report g.outer.hall h.run hs) _

lemma mix (g : c.Tighten d e) (hs : s ≠ .c) :
    ∃ m : ℕ, ∀ i ≥ m, ∀ D : Hy (Fin (i+1) → Story),
      (∀ j : Fin (i+1),
        c.pier.Ticket e r.kind n s (canvas r.kind bg H) (h.slip j.val) (D j)) →
      c.pier.Advance e r.kind n s (r.gain • A) r.force bg H (logmix D) := by
  have b := Loom.report g.outer.hall h.run hs
  obtain ⟨m,w⟩ := b.poly
  exact ⟨m,fun i hi _ ↦ Pier.advance g.inner.hall (h.run.mono g.lt.le) hs
    (w.mono fun j ↦ j.mono hi) (b.image.mono fun j ↦ j.mono g.lt.le)⟩

lemma games (g : c.Tighten d e) (hs : s ≠ .c)
    (v : ∀ ℓ, c.k.IGame c.i e n s r (c.incident A) ρ (c.radarLog e r n bg H ℓ)
      (c.Win e r.kind n s (canvas r.kind bg H) (h.slip ℓ))) :
    c.Round e r n s A bg H ρ := by
  obtain ⟨m,w⟩ := h.mix g hs
  refine ⟨m,_,v,?_⟩
  intro i hi u hu
  choose D t s using hu
  exact ⟨_,w i hi (fun j ↦ D j) t,Key.Seen.map_logmix c.project s⟩

lemma night (g : c.Tighten d e) (hs : s ≠ .c)
    (v : ∀ ℓ, c.DarkWin e r.kind n s (canvas r.kind bg H) (h.slip ℓ) P) :
    c.Night e r n s A bg H P := by
  obtain ⟨m,w⟩ := h.mix g hs
  choose D t s using fun j : Fin (m+1) ↦ v j.val
  exact ⟨_,w m le_rfl (fun j ↦ D j) t,Pier.dark_rule.log s⟩

end Start

lemma trivial_win [Reduced.ReducedAPI] (g : c.Tighten d e)
    (x : c.pier.Fit d 2 X) (q : c.pier.Quote d k n s A R)
    (a : (s = .a ∧ Odd n) ∨ (s = .b ∧ n = 2)) :
    c.Win e k n s X R 0 ∧ ∀ P : Hy (ℝ → Prop), c.DarkWin e k n s X R P := by
  have t : c.pier.Ticket e k n s X R 0 :=
    (Pier.Ticket.zero g.outer.hall x q.slip a).mono g.lt.le
  exact ⟨⟨0,t,Key.Seen.refl _⟩, fun _ ↦ ⟨0,t,Pier.Dark.zero⟩⟩

/-! ## Wave-only increments -/

def move (n : ℕ) (b : ℝ) : WaveFn →ₗ[ℝ] View where
  toFun f := waveMove n f b
  map_add' _ _ := Prod.ext (by exact (zero_add _).symm)
    (Prod.ext (by exact (zero_add _).symm) (smul_add ..))
  map_smul' _ _ := Prod.ext (by exact (smul_zero _).symm)
    (Prod.ext (by exact (smul_zero _).symm) (smul_comm ..))

def emit (c : Spot) := c.cove.waveE ∘ₗ c.cove.beam

lemma move_border (w : WaveFn) (b : ℝ) :
    c.project (b^n • song w) = move n b (c.cove.waveE w) :=
  Prod.ext (smul_zero (b^n) : _ = (0 : MeanFn))
    (Prod.ext (smul_zero (b^n) : _ = (0 : PhaseFn)) rfl)

lemma border_note (w : WaveFn) :
    c.border (note n (song w)) = waveMove n (c.cove.waveE w) :=
  funext fun b ↦ move_border w b

lemma border_replay (B : ℝ → Screen) (b : ℝ) :
    c.border (c.cove.replay n B) b = move n b (c.emit (B (Real.log b))) :=
  move_border _ _

lemma gained_edge (A : DomeAmp) (b : ℝ) :
    c.cove.waveE (c.cove.dawn (b • A)) = b • beamPair c.k c.i A := by
  rw [map_smul,map_smul]
  rfl

lemma kick [Spindle] [Loom] {δ w D} (s : c.Supply δ w D A)
    (hd : c.Range d) (hk : r.kind = .nonlinear) (l : r.gain ≲ 1) :
    ∃ H : Hy Story, c.Ready A r 2 .a d 0 H ∧ c.pier.Shift d 1 H ∧
      c.k.Seen c.i d (c.border H) (waveMove 1 (r.gain • c.incident A)) := by
  have g : c.Room d := ⟨s.core,hd⟩
  obtain ⟨_,z⟩ := g.widen
  obtain ⟨a,b,t⟩ := Loom.launch z.pier (s.gained z.outer.range l)
  refine ⟨_, fun _ ↦ ?_, b, (g.seen t).trans ?_⟩
  · rw [hk]
    exact a.run
  · apply Key.Seen.of_ev
    exact .of_forall fun b ↦ by
      rw [border_note]
      exact congrArg (fun w ↦ waveMove 1 w b) (gained_edge (c:=c) _ _)

variable {i : Half}

lemma Room.wave_W (g : c.Room d) {z} (hz : Polar.diamond d z) (l : c.Lane z i) (w θ) :
    c.k.W c.k.fleet.phase (c.cove.waveE w) (c.chart z,θ) = c.cove.waveOp i w z θ := by
  rw [Key.W,jCov_congr (g.fleet_lane hz l)]
  rfl

lemma free_wave [Transit] (g : c.Tighten d e) {B : Hy Screen}
    (h : c.pier.ScreenOK c.cost d n B) : c.k.WaveFree c.i e n (c.emit B) := by
  have w := Transit.homogeneous .out g.outer.hall.core g.outer.hall.range h
  refine ⟨WaveAPI.edge g.outer.core g.outer.range g.inner.range g.lt w.regular, ?_⟩
  filter_upwards [w.homogeneous] with j f
  rintro ⟨x,θ⟩ ⟨hx,l⟩
  obtain ⟨z,hz,y⟩ := at_verge hx
  change c.chart z = x at y
  subst x
  exact (g.inner.wave_W hz.1 l _ _).trans
    (f z ((g.inner.punct_lane hz.1 l).mono g.lt.le) _)

/-! ## Stage C -/

lemma replay_log {m : ℕ} {B : ℝ → Screen} (h : P1 m B) :
    c.border (c.cove.replay n B) =
      logmix (fun j : Fin (m+1) ↦ waveMove n (c.emit (B j.val))) := by
  funext b
  rw [border_replay]
  exact (pmix_eq ((h.map c.emit).map (move n b)) _).symm

lemma round_hem [Transit] (g : c.Tighten d e) {x : Hy Message}
    (h : c.pier.Hem d r.kind n (r.gain • A) r.force bg H x) :
    c.Round e r n .c A bg H ρ := by
  obtain ⟨m,p⟩ := h.shower.poly
  refine ⟨m,fun ℓ v ↦ c.k.Seen c.i e (waveMove n (c.emit (x.B ℓ))) v, ?_, ?_⟩
  · intro ℓ
    rw [Key.IGame]
    split
    · next hn =>
      apply Key.Seen.of_ev
      filter_upwards [h.low hn] with j b t
      change move n t (c.emit (x.B ℓ)) = 0
      rw [b,Pi.zero_apply,map_zero,map_zero]
    · exact ⟨_,free_wave g (h.shower.screen ℓ),Key.Seen.refl _⟩
  · intro i hi v w
    refine ⟨x.D, ⟨h.advance.run.mono g.lt.le,fun e ↦ (h.advance.shift e).mono g.lt.le⟩, ?_⟩
    refine (g.inner.seen (h.seen.mono g.lt.le)).trans
      ((Key.Seen.of_ev ?_).trans (Key.Seen.logmix w))
    exact p.mono fun j ↦ congrFun (replay_log (c:=c) (j.mono hi))

lemma Start.round_c [Transit] [Spindle] [Loom] (h : c.Start d r n .c A bg H)
    (g : c.Tighten d e) : c.Round e r n .c A bg H ρ := by
  obtain ⟨_,g,t⟩ := g.split
  exact round_hem t (Loom.finish g.pier h.run h.built).1

lemma Start.night_c [Spindle] [Loom] (h : c.Start d r n .c A bg H)
    (g : c.Tighten d e) (v : c.pier.Blackout d r.kind r.force P H) :
    c.Night e r n .c A bg H P := by
  obtain ⟨z,w⟩ := Loom.finish g.pier h.run h.built
  exact ⟨_,z.advance,w P v⟩

/-! ## Stage B -/

lemma minus_signal {f : Hy WaveFn} (h : c.pier.Signal i c.cost d n f) :
    c.pier.Signal i c.cost d n (-f) where
  musical := by
    obtain ⟨m,w⟩ := h.musical
    exact ⟨m,w.mono fun j z hz ↦ (j z hz).neg⟩
  axis θ := by
    simp only [Pi.neg_apply,smul_neg]
    exact (h.axis θ).neg
  support z hz k := (h.support z hz k).mono fun j θ ↦ by rw [Pi.neg_apply,j,neg_zero]

lemma dark_signal {J : ℝ → Prop} {R : Res} (h : billMuted d J R) :
    darkWave d J (-wobble i R) := by
  intro z hz j θ
  have w : charge R z = 0 := (circleMean_congr (h.2 z hz j)).trans circleMean_zero
  rw [Pi.neg_apply,wobble,h.2 z hz j,w,sub_zero,smul_zero,neg_zero]

/-- Two waves solving the outer drive. The incoming seam is prescribed.
The retarded condition applies in particular with zero seam. -/
structure Driven (c : Spot) (d : ℝ) (n : ℕ) (R : Hy Res) (B : Hy WaveFn)
    (w : Hy (Half → WaveFn)) : Prop where
  broadcast (i : Half) : c.pier.Broadcast i c.cost d n (w i)
  clears : Ev (c.cove.ClearsWave d R w)
  seam : Ev (∀ l ∈ c.k.fleet.labels, ∀ θ, c.cove.waveE (w .back) (c.k.seam c.i .back l,θ)
    = B (c.k.seam c.i .back l,θ))
  muted : Ev (∀ J, Past J → J (-2*c.k.fleet.L) → B = 0 → billMuted d J R →
    ∀ i, darkWave d J (w i))

variable {B : Hy WaveFn}

lemma driven [Transit] [Tram] (g : c.Tighten d e) (q : c.pier.Quote d k n .b A R)
    (h : c.k.WaveAt c.i e n c.cost .back B) :
    ∃ w : Hy (Half → WaveFn), c.Driven d n R B w := by
  obtain ⟨x,b,bf,bs,bp⟩ :=
    WaveAPI.incoming g.outer.core g.outer.range g.inner.range (minus_signal (q.signal _)) h
  obtain ⟨o,of',op⟩ := Transit.outgoing g.outer.hall.core g.outer.hall.range
    (minus_signal (q.signal _))
  let y : Hy WaveFn := c.cove.send d n (-wobble .out R)
  refine ⟨(fun | .back => x | .out => y),?_,?_,bs,?_⟩
  · rintro (_|_)
    · exact o
    · exact b
  · filter_upwards [bf,of'] with j h k i
    cases i
    · exact k
    · exact h
  · filter_upwards [bp,op] with j h k J p l z m i
    cases i
    · exact k J p (dark_signal m)
    · exact h J p l (dark_signal m) (by rw [z]; exact fun _ _ _ ↦ rfl)

namespace Driven

variable [Transit] (g : c.Tighten d e) (v : Ev (c.Read e R S)) {w : Hy (Half → WaveFn)}
    (p : c.Driven d n R B w)
include g v p

lemma edge (i) :
    c.k.WaveDriven c.i e n S i (c.cove.waveE (w i)) := by
  refine ⟨WaveAPI.edge g.outer.core g.outer.range g.inner.range g.lt (p.broadcast i), ?_⟩
  filter_upwards [p.clears,v] with j f v
  rintro ⟨x,θ⟩ ⟨hx,l⟩
  obtain ⟨z,hz,y⟩ := at_verge hx
  change c.chart z = x at y
  subst x
  rw [(v z hz).wave i l]
  exact (g.inner.wave_W hz.1 l _ _).trans
    (f i z ((g.inner.punct_lane hz.1 l).mono g.lt.le) _)

lemma matches_incoming (h : c.k.WaveDriven c.i e n S .back B) :
    Ev (Set.EqOn (c.cove.waveE (w .back)) B {z | z.1 ∈ c.k.overlap c.i e}) := by
  have b := p.edge g v .back
  refine g.inner.core.wave_unique g.inner.range b.reg h.reg ?_ ?_
  · exact (b.eqn.and h.eqn).mono fun j z hz ↦ (j.1 z hz).trans (j.2 z hz).symm
  · exact p.seam.mono fun j l hl ↦ j l (hl.trans (by norm_num))

lemma seen (h : c.k.WaveDriven c.i e n S .back B) :
    c.k.Seen c.i e (c.border (bothWaves n w))
      (waveMove n (B + c.cove.waveE (w .out))) := by
  filter_upwards [p.matches_incoming g v h] with j m b _
  rw [bothWaves,border_note,map_add]
  refine ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun z hz ↦ ?_⟩
  simp only [waveMove,Pi.smul_apply,Pi.add_apply,m hz]

end Driven

lemma wave_zero : c.k.WaveAt c.i d n c.cost .back 0 where
  regular := ⟨fun _ _ ↦ .zero,.of_forall fun _ _ ↦ contDiffAt_const,
    .of_forall fun _ ↦ ⟨0,fun _ _ ↦ jnorm_zero_fun.le⟩⟩
  musical := ⟨0,.of_forall fun _ _ ↦ .zero⟩
  support _ _ h := False.elim (ev_const.mp (h.mono fun j ↦ j rfl))

section

variable [Reduced.ReducedAPI] [Spindle] [Loom] [Transit] [Tram]

omit [Reduced.ReducedAPI] in
lemma drive_game (g : c.Tighten d e) (q : c.pier.Quote d k n .b A R)
    (x : c.pier.Fit d 2 X) (hn : 3 ≤ n) (v : Ev (c.Read e R S)) :
    c.k.IDrive c.i e n S (c.Win e k n .b X R) := by
  intro B b
  obtain ⟨w,p⟩ := driven g q b.reg
  obtain ⟨t,z,_⟩ := Loom.driven_ticket (k:=k) g.outer.hall x hn q.slip p.broadcast p.clears
  exact ⟨_,p.edge g v _,_, t.mono g.lt.le,
    (g.inner.seen (z.mono g.lt.le)).trans (p.seen g v b)⟩

lemma drive_dark (g : c.Tighten d e) (q : c.pier.Quote d k n .b A R)
    (x : c.pier.Fit d 2 X) (hn : 2 ≤ n) (v : Ev (billMuted d P R))
    (hp : Ev (Past P ∧ P (-2*c.k.fleet.L))) :
    c.DarkWin e k n .b X R P := by
  rcases hn.eq_or_lt with hn|hn
  · exact (trivial_win g x q (.inr ⟨rfl,hn.symm⟩)).2 P
  obtain ⟨w,p⟩ := driven g q wave_zero
  obtain ⟨t,_,z⟩ := Loom.driven_ticket (k:=k) g.outer.hall x hn q.slip p.broadcast p.clears
  refine ⟨_,t.mono g.lt.le,(z _ ?_).mono g.lt.le⟩
  filter_upwards [p.muted,v,hp] with j m v hp using m _ hp.1 hp.2 rfl v

lemma Start.round_b (h : c.Start d r n .b A bg H) (g : c.Tighten d e) :
    c.Round e r n .b A bg H ρ := by
  have hs : Stage.b ≠ .c := by simp
  refine h.games g hs (fun ℓ ↦ ?_)
  have q := h.sample g.outer hs ℓ
  have x := h.run.toTrial.canvas_fit
  rw [Key.IGame]
  split
  · next hn => exact (trivial_win g x q (.inr ⟨rfl,hn⟩)).1
  · next hn => exact drive_game g q x (lt_of_le_of_ne h.run.row (Ne.symm hn)) (h.read g hs ℓ)

lemma Start.night_b (h : c.Start d r n .b A bg H) (g : c.Tighten d e)
    (v : c.pier.Blackout d r.kind r.force P H) (t : Ev (P (-2*c.k.fleet.L))) :
    c.Night e r n .b A bg H P := by
  have hs : Stage.b ≠ .c := by simp
  exact h.night g hs fun ℓ ↦ drive_dark g (h.sample g.outer hs ℓ) h.run.toTrial.canvas_fit
    h.run.row (h.muted g.outer hs v ℓ) (v.past.and t)

end

/-! ## Through-source shim for stage A -/

abbrev zone (c : Spot) := c.k.fleet.diamond c.i
abbrev maxSize (c : Spot) := 15 * c.k.fleet.L

def bench (c : Spot) (d : ℝ) : Set (V 4) := c.chart '' diaClosed d

namespace Room

variable (g : c.Room d)
include g

lemma compact : IsCompact (c.bench d) :=
  (g.core.cove _).compact_image g.shell.top

lemma open_zone : IsOpen (c.zone d) :=
  g.core.geometry.diamond_open _ g.shell.top.le

lemma loc_in {x} (hx : x ∈ c.zone d) : Polar.diamond d (c.loc x) := by
  obtain ⟨z,hz,rfl⟩ := hx
  rwa [g.left hz]

end Room

lemma on_bench : c.zone d ⊆ c.bench d :=
  Set.image_mono (dia_subset_diaClosed _)

lemma Tighten.mask (g : c.Tighten d e) :
    ∃ χ : V 4 → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x ∈ c.zone e, χ x = 1) ∧
      ∀ x ∉ c.zone d, χ =ᶠ[𝓝 x] 0 := by
  have k : c.bench e ⊆ c.zone d := Set.image_mono (diaClosed_inside g.lt)
  obtain ⟨f,h,z,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n:=⊤)
    (modelWithCornersSelf ℝ (V 4)) g.outer.open_zone.isClosed_compl g.inner.compact.isClosed
    (Set.disjoint_left.mpr fun _ p q ↦ p (k q))
  exact ⟨f,contMDiff_iff_contDiff.mp f.contMDiff,
    fun _ hx ↦ (z.filter_mono (nhds_le_nhdsSet (on_bench hx))).self_of_nhds,
    fun _ hx ↦ h.filter_mono (nhds_le_nhdsSet hx)⟩

/-- The outer accounting desk for a log sample. The through-source F
is sent in Euler coordinates; v is the local polar remainder. -/
structure Desk (c : Spot) (d : ℝ) (n : ℕ) (R : Hy Res) (F v : Hy MeanFn) : Prop where
  room : c.Room d
  slip : Ev (OrderSlip d n .a R)
  phase (i : Half) : Axis c.cost d (R.1 i)
  halo : Halo c.cost d v
  regular : Control.Tame c.cost F
  slim : n = 2 → Control.Tame c.freq.slim F
  support : Ev (Function.support F ⊆ c.zone c.maxSize)
  add : Ev (∀ z, punct d z → c.cove.bar v z + F (c.chart z) = -charge R z)
  edge : Ev (∀ z, c.Verge d z → F (c.chart z) = -charge R z)

def cut (c : Spot) (τ t : ℝ) :=
  ∃ u, |u| < c.k.fleet.maxT ∧ t ≤ u ∧ c.k.fleet.clock c.i u ≤ τ

lemma cut_past (c : Spot) (τ) : Past (c.cut τ) :=
  fun _ _ h ⟨u,t,k,l⟩ ↦ ⟨u,t,h.trans k,l⟩

lemma Core.cut_iff (g : c.Core) {t τ} (ht : |t| < c.k.fleet.maxT) :
    c.cut τ t ↔ c.k.fleet.clock c.i t ≤ τ :=
  ⟨fun ⟨_,a,k,l⟩ ↦ ((g.geometry.clock_mono c.i).monotoneOn
      (abs_lt.mp ht) (abs_lt.mp a) k).trans l,
    fun l ↦ ⟨_,ht,le_rfl,l⟩⟩

lemma Room.cut_iff (g : c.Room d) {z τ} (hz : Polar.diamond d z) :
    c.cut τ (z 0) ↔ c.chart z 0 ≤ τ := by
  rw [g.core.cut_iff (Ray.dia_time (g.shell.dia hz)),chart,Fleet.chart_time]

structure Shut (c : Spot) (d : ℝ) (R : Hy Res) (F v : Hy MeanFn) (τ : Hy ℝ) : Prop where
  muted : Ev (billMuted d (c.cut τ) R)
  halo : Ev (darkMean d (c.cut τ) v)
  dark : Ev (∀ x : V 4, x 0 ≤ τ → F x = 0)

variable {β : Budget}

lemma extend_source (g : c.Tighten d e) {f : Hy MeanFn} (k : Clear β d f) :
    ∃ F : Hy MeanFn, Control.Tame β F ∧
      Ev ((Function.support F ⊆ c.zone c.maxSize) ∧
        (∀ z, Polar.diamond e z → F (c.chart z) = f z) ∧
        ∀ τ, darkMean d (c.cut τ) f → ∀ x : V 4, x 0 ≤ τ → F x = 0) := by
  obtain ⟨χ,h,y,n⟩ := g.mask
  let F : Hy MeanFn := fun x ↦ χ x • f (c.loc x)
  have max : c.zone d ⊆ c.zone c.maxSize := c.k.fleet.diamond_mono _ g.outer.range.2.le
  have j (x : Hy (V 4)) : TameAt β F x := by
    by_cases hx : Ev (x ∈ c.zone d)
    · have a : TameAt β χ x := .of_compact g.outer.compact
        (fun _ _ ↦ h.contDiffAt) (hx.mono fun h ↦ on_bench h)
      have b : TameAt β c.loc x :=
        (g.outer.hall.core.toChart (hx.mono fun h ↦ max h)).mono_budget β.base_le
      simpa using a.smul (b.comp_left (k _ (hx.mono g.outer.loc_in)))
    · refine JAt.zero.congr ((ev_not.mpr hx).mono fun i ↦ ?_)
      filter_upwards [n _ i] with z e
      dsimp only [F]
      rw [e,Pi.zero_apply,zero_smul]
  refine ⟨F,⟨?_,fun x ↦ (j x).jet⟩,?_⟩
  · simp only [contDiff_iff_contDiffAt]
    exact ev_forall.mpr fun x ↦ (j x).sm
  · apply Ev.of_forall
    intro
    have off (x) (hx : x ∉ c.zone d) : F x = 0 := by
      dsimp only [F]
      rw [(n _ hx).eq_of_nhds,Pi.zero_apply,zero_smul]
    refine ⟨fun x hx ↦ max (by_contra fun h ↦ hx (off x h)),?_,?_⟩
    · intro z hz
      dsimp only [F]
      rw [y _ ⟨_,hz,rfl⟩,one_smul,g.inner.left hz]
    · intro τ dark x hx
      by_cases r : x ∈ c.zone d
      · obtain ⟨z,hz,rfl⟩ := r
        have hτ : c.cut τ (z 0) := (g.outer.cut_iff hz).mpr hx
        dsimp only [F]
        rw [g.outer.left hz,dark _ hz hτ,smul_zero]
      · exact off x r

lemma halo_mono {v : Hy MeanFn} {β' : Budget} (h : Halo β d v) (k : β ≤ β') (l : e ≤ d) :
    Halo β' e v :=
  ⟨(h.axis.mono l).mono_budget k,fun z hz ↦ h.gone z (hz.mono fun j ↦ j.mono l)⟩

lemma muted_mono {J : ℝ → Prop} {R : Res} (h : billMuted d J R) (l : e ≤ d) :
    billMuted e J R :=
  ⟨fun i z hz ↦ h.1 i z (hz.mono l),fun z hz ↦ h.2 z (hz.mono l)⟩

lemma Start.desk [Spindle] [Loom] (h : c.Start d r n .a A bg H) (g : c.Tighten d e)
    (low : n = 2 → c.pier.Rune c.freq.slim d (r.gain • A)) (ℓ : ℝ) :
    ∃ F v : Hy MeanFn, c.Desk e n (h.slip ℓ) F v ∧
      ∀ τ : Hy ℝ, c.pier.Blackout d r.kind r.force (c.cut τ) H →
        c.Shut e (h.slip ℓ) F v τ := by
  obtain ⟨d',g',t⟩ := g.split
  let b := decide (n=2)
  have k : c.pier.fee b ≤ c.cost := by
    unfold Pier.fee
    split
    · exact c.freq.slim_le
    · exact le_rfl
  have hs : Stage.a ≠ .c := by simp
  have q := h.sample g.outer hs ℓ
  obtain ⟨w,v⟩ := Loom.through_source b ℓ g'.pier h.run
    (fun he ↦ ⟨of_decide_eq_true he,low (of_decide_eq_true he)⟩)
  obtain ⟨F,j,m⟩ := extend_source t w.clear
  refine ⟨F,_, {
    room := g.inner
    slip := q.slip.mono fun i ↦ i.mono g.lt.le
    phase := fun i ↦ (q.phase i).mono g.lt.le
    halo := halo_mono w.halo k t.lt.le
    regular := ⟨j.cd, fun x ↦ (j.jets x).mono_budget k⟩
    slim := ?_
    support := m.mono fun i ↦ i.1
    add := ?_
    edge := ?_
  },?_⟩
  · intro he
    simpa only [Pier.fee,b,ite_eq_left (decide_eq_true he)] using! j
  · filter_upwards [w.add,m] with j a i z hz
    rw [i.2.1 z hz.1]
    exact a z (hz.mono t.lt.le)
  · refine ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ ?_
    have a := w.away z (hz.mono fun h ↦ h.1.mono t.lt.le) (g.inner.verge_away hz)
    filter_upwards [m,a,hz] with j i a z using (i.2.1 _ z.1).trans a
  · intro τ p
    exact ⟨(h.muted g.outer hs p ℓ).mono fun i ↦ muted_mono i g.lt.le,
      (v _ p).mono fun j z hz ↦ j.2 z (hz.mono t.lt.le),
      (m.and (v _ p)).mono fun j ↦ j.1.2.2 _ j.2.1⟩

variable {F w p v : Hy MeanFn}

lemma Room.bounded (g : c.Room d) (j : Control.Tame β F) :
    BoundedOn β (c.zone d) F where
  jet x _ := j.jets x
  smooth := j.cd.mono fun i _ _ ↦ i.contDiffAt
  bounded := by
    filter_upwards [j.cd] with i h n
    obtain ⟨C,k⟩ := g.compact.exists_bound_of_continuousOn
      ((h.of_le (by exact_mod_cast (le_top (a:=(n:ℕ∞))) : (n : ℕ∞ω) ≤ ∞)).continuous_jnorm.continuousOn)
    exact ⟨C,fun x hx ↦ le_trans (le_abs_self _) (k _ (on_bench hx))⟩

lemma Desk.send (q : c.Desk d n R F v) (g : c.Tighten d e) (s : Ev (c.Read e R S)) :
    c.k.SendF c.i e n S F where
  regular := g.inner.bounded q.regular
  slim h := g.inner.bounded (q.slim h)
  edge := by
    filter_upwards [q.edge,s] with j k s x hx
    obtain ⟨z,hz,rfl⟩ := at_verge hx
    rw [(s z hz).mean]
    exact k z (hz.mono g.lt.le)

/-! ## Writing orders -/

def charted (c : Spot) (w : MeanFn) := w ∘ c.chart

/-- A through mean `w` and possible pole `p`, both in Euler coordinates. -/
structure Fields (c : Spot) (d : ℝ) (w p : Hy MeanFn) : Prop where
  clear : Clear c.cost d (c.charted w)
  pole : Halo c.cost d (c.charted p)

def entry (c : Spot) (v w p : MeanFn) (ψ : Phases) : OrderForm :=
  ⟨c.charted w, v + c.charted p, ψ⟩

structure Entry (c : Spot) (d : ℝ) (R : Hy Res) (v w p : Hy MeanFn)
    (y : Hy SkyFace) (ψ : Hy Phases) : Prop where
  valid : c.pier.InOrder d y (c.entry v w p ψ)
  phase : Ev (c.cove.ClearsPhase d R (c.entry v w p ψ))

def drive (c : Spot) (R : Res) (u : MeanFn) (i : Half) : PhaseFn :=
  fun z ↦ -R.1 i z - c.cove.h (c.cove.φ i) (u ∘ c.loc) (c.chart z)

def write (c : Spot) (d : ℝ) (R : Res) (v w p : MeanFn) : Phases :=
  fun i ↦ c.cove.follow i d (c.drive R (c.entry v w p 0).u i)

lemma halo_zero : Halo β d 0 := ⟨.zero,fun _ _ _ ↦ .of_forall rfl⟩

lemma halo_add (h : Halo β d v) (k : Halo β d w) : Halo β d (v+w) :=
  ⟨h.axis.add k.axis,fun z hz a ↦
    ((h.gone z hz a).and (k.gone z hz a)).mono fun i ↦ by
      rw [Pi.add_apply,i.1,i.2,zero_add]⟩

lemma Fields.zero : c.Fields d 0 0 := ⟨fun _ _ ↦ .zero,halo_zero⟩

lemma Room.clear (g : c.Room d) (h : BoundedOn c.cost (c.zone c.maxSize) w) :
    Clear c.cost d (c.charted w) :=
  fun _ hz ↦ ((g.hall.chart_jet hz).mono_budget c.cost.base_le).comp_left
    ⟨h.jet _ (g.hall.chart hz),fun _ ↦
      (h.smooth.and (g.hall.chart hz)).mono fun i ↦ i.1 _ i.2⟩

namespace Desk

variable (q : c.Desk d n R F v) (f : c.Fields d w p)
include q f

lemma drive (i : Half) : Axis c.cost d (c.drive R (c.entry v w p 0).u i) := by
  have a : Axis c.cost d (c.entry v w p 0).u :=
    (Axis.of_tame f.clear).add (q.halo.axis.add f.pole.axis)
  exact (q.phase i).neg.sub
    (q.room.hall.core.axis_h q.room.range i (v := (c.entry v w p 0).u ∘ c.loc)
      (a.congr (.of_forall fun z hz ↦ congrArg _ (q.room.left hz.1).symm)))

lemma write [Passages] : c.Entry d R v w p 0 (c.write d R v w p) := by
  have h (i) := Passages.solve i q.room.hall.core q.room.range (q.drive f i)
  refine ⟨⟨f.clear,halo_add q.halo f.pole,fun _ _ ↦ .zero,?_⟩,?_⟩
  · intro i
    simp only [Pi.zero_apply,sub_zero]
    exact (h i).1
  · refine eventually_all.mpr fun i ↦ (h i).2.1.mono fun j z hz ↦ ?_
    exact eq_sub_iff_add_eq.mp (j z hz)

end Desk

variable {y : Hy SkyFace} {ψ : Hy Phases}

namespace Entry

variable (h : c.Entry d R v w p y ψ)
include h

lemma restriction (le : e ≤ d) : c.Entry e R v w p y ψ :=
  ⟨⟨fun z hz ↦ h.valid.clear z (hz.mono fun i ↦ i.mono le),
    halo_mono h.valid.halo le_rfl le,
    fun z hz ↦ h.valid.face z (hz.mono fun i ↦ ⟨i.1.trans_le le,i.2⟩),
    fun i ↦ (h.valid.phase i).mono le⟩,
   h.phase.mono fun j i z hz ↦ j i z (hz.mono le)⟩

lemma verge (g : c.Room d) :
    Ev (∀ z, c.Verge d z → (c.entry v w p ψ).u z = w (c.chart z)) := by
  refine ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ ?_
  exact (h.valid.halo.gone z (hz.mono fun j ↦ j.1) (g.verge_away hz)).mono fun i ↦ by
    rw [OrderForm.u,Pi.add_apply,i,add_zero]; rfl

/-- Match both phase messages. For pinning we allow an incoming
Eulerian phase representative agreed only on the aperture. -/
lemma seen (g : c.Room d) (n : ℕ) {a : Hy PhaseFn}
    (k : Ev (Set.EqOn (c.cove.phaseE (ψ .back)) a
      (c.k.overlap c.i d ∩ c.k.lane c.i .back 10))) :
    c.k.Seen c.i d (c.border (outerMean n (c.entry v w p ψ)))
      (c.k.meanMove c.i n w a (c.cove.phaseE (ψ .out))) := by
  filter_upwards [h.verge g,k] with j m k b _
  refine ⟨?_,?_,fun _ _ ↦ smul_zero (b^n)⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := at_verge hx
    change b^n • (c.entry v w p ψ).u (c.loc _) = b^n • w _
    rw [g.left hz.1,m z hz]
  · intro x hx
    obtain ⟨h,i,l⟩ := hx
    change b^n • ψ (c.select x) (c.loc x) = b^n • c.k.combine c.i a _ x
    rw [g.select_lane l]
    congr 1
    cases i
    · exact (ite_eq_left l).symm
    · exact (k ⟨h,l⟩).trans
        (ite_eq_right (fun t ↦ Half.noConfusion (g.core.unique_side l t))).symm

lemma axis [Passages] (g : c.Room d) (i) : Axis c.cost d (ψ i) :=
  h.valid.axis g.hall i

lemma edge [Passages] (g : c.Tighten d e) (s : Ev (c.Read e R S)) (i) :
    c.k.PhaseAt c.i e S i w (c.cove.phaseE (ψ i)) where
  regular := PhaseAPI.phase_edge _ _ g.outer.core g.outer.range g.inner.range g.lt
    (h.axis g.outer _)
  eqn := by
    filter_upwards [h.phase,h.verge g.outer,s] with j k m s x hx
    obtain ⟨z,hz,rfl⟩ := at_verge hx.1
    have hφ := g.inner.fleet_lane hz.1 hx.2
    rw [Key.D,Key.h,grad_congr hφ,(s z hz).phase i hx.2,← m z (hz.mono g.lt.le)]
    have t := k i z ((g.inner.punct_lane hz.1 hx.2).mono g.lt.le)
    rw [eikOp,Cove.h,Function.comp_apply,g.inner.shell.left hz.1] at t
    exact t

end Entry

namespace Room

variable (g : c.Room d) {z} (hz : Polar.diamond d z)
include g hz

lemma pull_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}
    (h : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (f ∘ c.loc) (c.chart z) := by
  have h' : ContDiffAt ℝ ∞ f (c.loc (c.chart z)) := by rwa [g.left hz]
  exact h'.comp _ (g.shell.core.loc_cd (g.shell.dia hz))

lemma bar_add {u v : MeanFn} (h : ContDiffAt ℝ ∞ u z) (k : ContDiffAt ℝ ∞ v z) :
    c.cove.bar (u + v) z = c.cove.bar u z + c.cove.bar v z := by
  change (c.k.lc (c.chart z)).resid (j2 (u ∘ c.loc + v ∘ c.loc) (c.chart z)) = _
  rw [jet_add (g.pull_cd hz h) (g.pull_cd hz k),LC.resid_add]
  rfl

lemma bar_is (u) : c.cove.bar (c.charted u) z = c.k.L u (c.chart z) := by
  have j : c.charted u ∘ c.loc =ᶠ[𝓝 (c.chart z)] u :=
    (g.shell.core.right_germ (g.shell.dia hz)).mono fun _ ↦ congrArg u
  exact congrArg (c.k.lc (c.chart z)).resid (j2_congr j)

end Room

lemma Desk.invoice (q : c.Desk d n R F v) (f : c.Fields d w p) (ψ : Hy Phases) :
    Ev (∀ z, punct d z →
      c.cove.bar (c.entry v w p ψ).u z =
        -charge R z - F (c.chart z) + c.k.L (w + p) (c.chart z)) := by
  have a : Axis c.cost d (c.charted (w+p)) := (Axis.of_tame f.clear).add f.pole.axis
  filter_upwards [q.add,q.halo.axis.smooth,a.smooth] with i m h k z hz
  have y : (c.entry v w p ψ).u = v + c.charted (w+p) :=
    add_left_comm (c.charted w) v (c.charted p)
  rw [y,q.room.bar_add hz.1 (h z hz) (k z hz),q.room.bar_is hz.1,← m z hz,add_sub_cancel_right]

lemma free_game [Spindle] [Loom] [Passages] (g : c.Tighten d e) (q : c.Desk d n R F v)
    (s : Ev (c.Read e R S)) (x : c.pier.Fit e 2 X) (hn : 2 ≤ n) (even : Even n) :
    c.k.IFree c.i e n r S (c.Win e r.kind n .a X R) := by
  refine ⟨_,q.send g s,?_⟩
  intro w k
  have f : c.Fields d w 0 := ⟨q.room.clear k.regular,halo_zero⟩
  let ψ : Hy Phases := c.write d R v w 0
  have h : c.Entry d R v w 0 0 ψ := q.write f
  have u := h.restriction g.lt.le
  have mm : Ev (c.cove.ClearsMean e R (c.entry v w 0 ψ)) := by
    filter_upwards [q.invoice f ψ,k.eqn] with i b eq z hz
    rw [b z (hz.mono g.lt.le),add_zero,eq _ ⟨_,hz.1,rfl⟩,sub_add_cancel]
  obtain ⟨t,b,_⟩ := Loom.free_ticket (k := r.kind) g.inner.hall x hn even
    (q.slip.mono fun j ↦ j.mono g.lt.le) u.valid u.phase mm
  exact ⟨_,_,h.edge g s .back,h.edge g s .out,_,t,
    (g.inner.seen b).trans (u.seen g.inner _ (.of_forall fun _ ↦ rfl))⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.Spot
