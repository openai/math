module

public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketWriting.Programs
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Workspace
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Board.EstimatesAndOperations
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tariff
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tape
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketExpression.Compiler


open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-! ## Equipment

Placements, billing and the triggering calls at the two stations.
Separate yards: in particular ordinary release can work with a small
aperture that avoids interfering with spectator storage.
May know levels, not yet inscription or cue or weather.
-/

namespace StableCascade

open LocalizedVorticity LocalizedVorticity.SDK Book
open PacketExpression MemoryGeometry Set
open scoped FastVector

@[expose] public section
namespace PacketWriting

variable {d : Dim} (T : Studio d) (level : Station → ℝ)

abbrev pad := T.x.easel .spec

abbrev vestibule := T.mainCaps.cut T.x.Eo T.pocket

abbrev lockers := T.mainCaps.cut T.x.Eo (T.paint .ord)

abbrev shown := rack T level .spec

abbrev regRad (b : Station) := (T.mainCaps.cell (T.x.E b)).regRad

/-- Spectator daybreak. -/
abbrev Expose :=
  Terminal.Expose T.mainCaps T.x.Et (T.paint .spec) Prod.fst
    (fee T level .spec) (regRad T .spec)

/-- Ordinary daybreak alongside spectator store. -/
abbrev Paint :=
  Terminal.Paint T.mainCaps T.x.Eo (T.paint .ord) Prod.fst
    (fee T level .ord) (4 * regRad T .ord) ((shown T level).grow 2)

abbrev Grows :=
  Bridge.Grows T.mainCaps T.x.Eo T.x.Et T.pocket

end PacketWriting

end

namespace MemoryGeometry.Studio.Commission

open Analysis.AsymptoticField
open ResponseSwitch (Phase)
open PacketWriting Metric

section
open scoped LocalizedVorticity.Finance
variable (c : LocalizedVorticity.Caps) [c.Funds]

private theorem discount : c.Q⁻¹ ≤ c.V ^ (-2 : ℝ) := by finance

private theorem store_fee (E : ℝ) (h : c.Allows E) :
    c.fee E ≤ c.u 100 / c.Q := by
  unfold Caps.fee Cell.unit Cell.a
  finance [h]

end

variable {d : Dim} {T : Studio d} [T.x.Tuned] [T.x.Grain]
variable {level : Station → ℝ} (p : T.Commission) (hl : Levels T.x level)

local notation "c" => T.caps Phase.early
local notation "l" => T.reel Phase.early

include hl

omit [T.x.Grain] in
theorem tariff (b : Station) :
    fee T level b ∈ Icc ((c).V ^ (-10 : ℝ)) (Terminal.bill c (T.x.E b)) := by
  unfold fee Terminal.bill Terminal.cap
    Cell.unit Cell.a
  cases b
  · constructor <;> weave [hl.lo .ord, hl.hi .ord]
  · constructor <;> weave [hl.lo .spec, hl.hi .spec]

omit [T.x.Grain] in
theorem specTariff : fee T level .spec ≤ (c).V ^ (-0.7559 : ℝ) := by
  unfold fee Cell.unit Cell.a
  weave [hl.lo .spec, hl.spec]

include p

omit [T.x.Grain] [T.x.Tuned] in
theorem base_le_level (b : Station) : (c).Q⁻¹ ≤ level b := by
  have := p.funds .early
  exact (discount _).trans (hl.lo b)

theorem paintRate (b : Station) : Rate c (fee T level b) := by
  have := p.funds .early
  exact rate_of_amp (p.station b).allows ⟨p.base_le_level hl b, (hl.hi b).trans (by weave)⟩

theorem hardRack (b) : Solid c (T.x.easel b) (rack T level b) :=
  (p.paintRows b).solid (p.paintRate hl b) (show Radius c (radius T) from ⟨by weave, by weave⟩)

theorem doubled : Solid c (pad T) ((shown T level).grow 2) :=
  (p.paintRows .spec).solid (p.paintRate hl .spec)
    (show Radius c (2 * radius T) from ⟨by weave, by weave⟩)

theorem octuple : Solid c (pad T) (((shown T level).grow 2).grow 4) :=
  (p.paintRows .spec).solid (p.paintRate hl .spec)
    (show Radius c (4 * (2 * radius T)) from ⟨by weave, by weave⟩)

omit hl

/-! ### Large separation -/

section

omit [T.x.Grain]

theorem specFar (i) : T.x.c / 4 ≤ ‖T.paint .spec i‖ := by
  weave [p.paint_dist .spec i, T.x.spec_norm, norm_triangle (T.x.center .spec) (T.paint .spec i),
    dist_comm (T.x.center .spec) (T.paint .spec i)]

theorem specNear (i) : ‖T.paint .spec i‖ ≤ (c).outer - 1 := by
  rw [le_sub_iff_add_le]
  weave [p.paint_dist .spec i, T.x.spec_norm, norm_triangle (T.paint .spec i) (T.x.center .spec)]

theorem ordGap (i) {x} (hx : x ∈ pad T) : 4 ≤ dist (T.paint .ord i) x := by
  have h : dist (T.x.center .spec) x ≤ T.x.e 245 := by rw [dist_comm]; exact hx
  have f : T.x.c / 4 ≤ ‖x‖ := by
    weave [T.x.spec_norm, norm_triangle (T.x.center .spec) x, h]
  have ord : ‖T.paint .ord i‖ ≤ 32 * T.x.B := by
    rw [← dist_zero_right]
    exact p.paint_dist .ord i
  rw [dist_comm]
  weave [f, ord, norm_triangle x (T.paint .ord i)]

end

theorem store : (c).Shelf (pad T) (lockers T) := by
  have := p.funds .early
  exact ⟨(p.paintRows .ord).cut.ok, fun i _ => p.ordGap i,
    fun _ => store_fee c _ (p.station .ord).allows⟩

include hl

theorem storage :
    Terminal.Storage c l (T.x.center .ord) T.x.pad ((shown T level).grow 2) where
  ok := (p.doubled hl).ok
  apart := (p.octuple hl).apart
  fee _ := ⟨(tariff hl _).1, specTariff hl⟩
  rad _ := show 2 * radius T ∈ _ from ⟨by weave, by weave⟩
  center := p.specNear
  gap i := by
    rw [Root.center, norm_zero]
    unfold Reel.work
    rw [norm_zero]
    exact le_trans (by weave) (p.specFar i)

public theorem tower_ok : (tower T level).OK c := by
  have := p.funds .early
  exact (p.hardRack hl .ord).ok.sum (p.octuple hl).ok
    (p.hardRack hl .ord).apart (p.octuple hl).apart

public theorem tower_apart : (tower T level).Apart := by
  refine (p.hardRack hl .ord).apart.sum (p.octuple hl).apart fun i j => ?_
  have gap := p.ordGap i (x := T.paint .spec j)
    ((p.paint_dist .spec j).trans (by weave))
  apply lt_of_lt_of_le _ gap
  change 20 * radius T * T.x.h T.x.Eo + 20 * (4 * (2 * radius T)) * T.x.h T.x.Et < 4
  weave

omit hl

/-! ### Trigger calls -/

theorem canGrow : Bridge.CanGrow c l T.x.Eo T.x.Et T.pocket (pad T) where
  old := (p.station .ord).allows
  new := (p.station .spec).allows
  scale := dyad_finer
  station := p.grownRows.station

theorem orderedGrid (b) :
    ∃ s, Terminal.Grid ((c).cell (T.x.E b)) T.x.pad
      (localize (T.x.center b) (T.paint b)) s ∧ Terminal.Ordered s Prod.fst := by
  obtain ⟨s, g, h⟩ := (p.paintRows b).layout
  refine ⟨s, g, fun i j he => ?_⟩
  rw [h, h] at he
  exact Fin.ext (Nat.add_right_cancel he)

include hl

theorem release :
    ∃ D, Expose T level D ∧ Paid c (pad T) 0.169 last D.score := by
  have row := p.paintRows .spec
  obtain ⟨s, g, h⟩ := p.orderedGrid .spec
  have len : Length c (last - 0.169) := by
    rw [show last - 0.169 = 0.004 by unfold last; norm_num]
    exact ⟨by weave, by norm_num⟩
  have lo : (c).fee (T.x.E .spec) ≤ fee T level .spec :=
    mul_le_mul_of_nonneg_right (p.base_le_level hl _)
      (by unfold Cell.unit Cell.a; weave)
  have r : regRad T .spec ∈ Terminal.input c := by
    unfold regRad Cell.regRad
    exact ⟨by weave, by weave⟩
  obtain ⟨D, hD, hp⟩ := row.grants.terminal.expose row.allows row.fits len g h
    ⟨lo, (tariff hl .spec).2⟩ r
  rw [globalize] at hD
  exact ⟨D, hD, row.pay hp⟩

theorem reveal :
    ∃ D, Paint T level D ∧ Paid c (T.seat .early) last stop D.score := by
  have row := p.paintRows .ord
  obtain ⟨s, g, h⟩ := p.orderedGrid .ord
  have len : Length c (stop - last) := by
    rw [show stop - last = 0.007 by unfold stop last; norm_num]
    exact ⟨by weave, by norm_num⟩
  have r : 4 * regRad T .ord ∈ Terminal.input c := by
    unfold regRad Cell.regRad
    exact ⟨by weave, by weave⟩
  obtain ⟨D, hD, hp⟩ := row.grants.terminal.paint row.allows row.fits len g h (p.storage hl)
    (tariff hl .ord) r

  rw [globalize] at hD
  exact ⟨D, hD, (row.pay hp).seat (T.inside.easel .ord)⟩

end MemoryGeometry.Studio.Commission

/-! ## Installation -/

@[expose] public section

namespace PacketWriting

open scoped LocalizedVorticity.Finance

variable {d : Dim} {T : Studio d} {l : Station → ℝ}

local notation "c" => T.mainCaps
local notation "O" => T.x.Eo
local notation "F" => T.x.Et

abbrev waitPos (T : Studio d) := Sum.elim T.pocket (T.paint .ord)

variable (T l)

/-- Static installed apparatus. -/
structure Rig where
  money : Funded T
  inside : T.Inside
  register : (c).reg.Good (c).N
  entry : Solid c (pad T) (vestibule T)
  shelf : (c).Shelf (pad T) (lockers T)
  rack : Solid c (pad T) (shown T l)
  shown_cut : ((c).cut F (T.paint .spec)).OK c
  tariff : fee T l .spec ∈ Icc ((c).V ^ (-10 : ℝ)) (Terminal.bill c F)
  lib : (c).Library

  writer : Script d.Hand (Draft.Pair d) (Draft.ctx T) (Draft.output T).toFam
  wrote : Scripted c O T.hand (waitPos T) (Draft.tag T) (Draft.output T).slot
    (Draft.draft T) writer
  writers : Paid c (T.seat .early) start mid writer.score

  roof : Bridge.Solver (d.Pocket .spec)
  grows : Grows T roof
  growth : Paid c (pad T) mid 0.162 roof.score
  rinse : Restore (d.Pocket .spec) (Prism.ctx T)
  restores : Restored c F T.pocket (Prism.tag T) d.K rinse
  washes : Paid c (pad T) 0.162 0.165 rinse.score
  prism : Script (d.Pocket .spec) (d.Paint .spec) (Prism.ctx T) (Prism.output T).toFam
  scattering : Scripted c F T.pocket (T.paint .spec) (Prism.tag T) (Prism.output T).slot
    (Prism.prism T) prism
  enters : Paid c (pad T) 0.165 0.169 prism.score
  sun : Terminal.Day (d.Paint .spec) (d.Paint .spec)
  reveals : Expose T l sun
  rises : Paid c (pad T) 0.169 last sun.score

  day : Terminal.Day d.Tower d.Tower
  paints : Paint T l day
  closes : Paid c (T.seat .early) last stop day.score

variable {T l}

/-- Book every action of the Writer before job input. -/
theorem install [(c).Funds] [KernelTheory]
    [T.x.Tuned] [T.x.Grain] (s : T.Commission) (hl : Levels T.x l) :
    Nonempty (Rig T l) := by
  have a := s.grants .early
  have p := fund (T := T) s.pins s.console.slack a.terminal
  have lib : (c).Library := s.library .early
  have e := engine lib.proxy
  have time {x y} (h : 0.001 ≤ y - x) (g : y - x ≤ 1) : Duration c x y :=
    ⟨(show (c).N ^ (-5 : ℝ) ≤ 0.001 by pay [p.bank.1]).trans h, g⟩
  obtain ⟨_, _, gh, _, gh0, gh1⟩ := s.mainScript
  have t : Duration c start mid := by apply time <;> norm_num [mid, start]
  obtain ⟨_, g, g'⟩ := e.script (tin := Draft.tag T) (tout := (Draft.output T).slot)
    gh.1 t.beat gh0 gh1 (Draft.priced T s.quota gh.2)

  obtain ⟨_, _, ah, ah0, ah1⟩ := s.spectatorScript
  have place := Prism.placement T ah0
  have t : Duration c 0.162 0.165 := by apply time <;> norm_num
  obtain ⟨_, r, r'⟩ := e.restore (tag := Prism.tag T) ah.1 t place
    (Prism.budgeted T s.quota ah.2)
  have t : Duration c 0.165 0.169 := by apply time <;> norm_num
  obtain ⟨_, p₁, p'⟩ := e.script (tin := Prism.tag T) (tout := (Prism.output T).slot)
    ah.1 t.beat place ah1 (Prism.priced T s.quota ah.2)

  obtain ⟨_, j, j'⟩ := a.bridge.grow s.canGrow
  obtain ⟨_, n, n'⟩ := s.release hl
  obtain ⟨_, d₁, d'⟩ := s.reveal hl
  exact ⟨⟨p, T.inside, a.mag.toGood, s.pocketRows.cut, s.store, s.hardRack hl .spec,
    (s.paintRows .spec).cut.ok, Studio.Commission.tariff (T := T) hl .spec, lib,
    _, g, g', _, j, j', _, r, r', _, p₁, p', _, n, n', _, d₁, d'⟩⟩

namespace Rig

variable (R : Rig T l) (v : Job d)

/-! ## Defining the solver

### Act 1 -/

def write :=
  R.writer.run (v.e .draft) v.profile none (Draft.commands T v.w)

def bud := Draft.seed T (R.write v).data

def pigment := Draft.ink T (R.write v).data v.z

def vest := R.writer.profile (v.e .draft) ∘ Sum.inl

def store := R.writer.profile (v.e .draft) ∘ Sum.inr

def foyer := encode (R.vest v) (R.bud v)

def locked := encode (R.store v) (R.pigment v)

/-! ### Act 2 -/

def token i := R.roof.survey (v.e .sky) i (R.foyer v i)

def raw := Prism.strap T (R.token v)

def wash :=
  R.rinse.run (v.e .sky) (R.roof.profile (v.e .sky)) none (R.raw v)

def scatter :=
  R.prism.run (v.e .sky) (R.rinse.profile (v.e .sky)) none (R.wash v).data.bits

def gleam := Prism.light T (R.scatter v).data

def beam := encode (R.prism.profile (v.e .sky)) (R.gleam v)

def glitter := R.sun.out (v.e .sky) (R.beam v) 1

abbrev skyScore :=
  R.roof.score.seq (R.rinse.score.seq (R.prism.score.seq R.sun.score))

def sky :=
  LocalizedVorticity.splice R.roof.score.b 0 (LocalizedVorticity.splice R.rinse.score.b (R.wash v).J
    (LocalizedVorticity.splice R.prism.score.b (R.scatter v).J
      (R.sun.emission (v.e .sky) (R.beam v) 1)))

def kept := (lockers T).saved c R.skyScore (pad T) (v.e .sky) ((c).proxyOf (R.sky v)) (R.locked v)

def tray := Sum.elim (R.kept v) (R.glitter v)

/-! ### Act 3 and solver -/

def finish := R.day.emission (v.e .paint) (R.tray v) 1

def output := R.day.out (v.e .paint) (R.tray v) 1

def emissions :=
  LocalizedVorticity.splice R.writer.score.b (R.write v).J
    (LocalizedVorticity.splice R.skyScore.b (R.sky v) (R.finish v))

def solver : Solver d where
  score := R.writer.score.seq (R.skyScore.seq R.day.score)
  trust := trust T
  run v := ⟨R.emissions v, R.output v⟩

/-! ## Billing and embargo -/

theorem sky_paid : Paid c (pad T) mid last R.skyScore :=
  R.growth.seq (R.washes.seq (R.enters.seq R.rises))

theorem paid : Paid c (T.seat .early) start stop R.solver.score :=
  R.writers.seq ((R.sky_paid.seat (R.inside.easel _)).seq R.closes)

theorem draft_zone : EqOn (R.emissions v) (R.write v).J Act.draft.J :=
  fun _ ht => ite_eq_left (ht.2.trans_eq R.writers.2.1.symm)

theorem sky_zone : EqOn (R.emissions v) (R.sky v) Act.sky.J :=
  fun _ ht => (ite_eq_right (R.writers.2.1.trans_le ht.1).not_gt).trans
    (ite_eq_left (ht.2.trans_eq R.rises.2.1.symm))

variable {v} in
theorem embargo {u : Job d}
    (hf : v.profile = u.profile) (hw : v.w = u.w) (hd : v.e .draft = u.e .draft) :
    EqOn (R.emissions v) (R.emissions u) Act.draft.J ∧
    (v.e .sky = u.e .sky → EqOn (R.emissions v) (R.emissions u) Act.sky.J) := by
  have h : R.write v = R.write u := by unfold write; rw [hf, hw, hd]
  constructor
  · intro t ht
    rw [R.draft_zone v ht, R.draft_zone u ht, h]
  · intro hs t ht
    rw [R.sky_zone v ht, R.sky_zone u ht]
    unfold sky beam gleam scatter wash raw token foyer vest bud
    rw [h, hd, hs]

end Rig

end PacketWriting
end
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
