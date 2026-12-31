module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseInvarianceStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Studio
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Solver
public import OAI.Analysis.VectorCalculus.Dipole


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open LocalizedVorticity SDK Book
open MemoryGeometry
open scoped FastVector
open Set

abbrev MemoryGeometry.Studio.mainCaps {d : Dim} (T : Studio d) := T.caps .early

abbrev MemoryGeometry.Dim.Tower (d : Dim) := d.Paint .ord ⊕ d.Paint .spec

abbrev MemoryGeometry.Dim.lane {d : Dim} : {b : Station} → d.Paint b → d.Tower
  | .ord => Sum.inl
  | .spec => Sum.inr

namespace PacketWriting

/-- An output specification: programmable after scores are frozen.
Masks, samples, and cue coefficients are ordinary real data. -/
structure Spec (d : Dim) where
  live (b) : d.Raw b → Bool
  sample (b) : d.Raw b → R3
  cue : d.Raw .ord → d.Z → R3

variable {d : Dim}

abbrev Spec.eval (s : Spec d) (z : d.Z → ℂ) :
    (b : Station) → d.Raw b → V 3 ℂ
  | .ord, i => ofRealVec ℂ (s.sample _ i) + ∑ j, z j • ofRealVec ℂ (s.cue i j)
  | .spec, i => ofRealVec ℂ (s.sample _ i)

structure Spec.Ok (s : Spec d) (x : Root) : Prop where
  sample b i : ‖s.sample b i‖ ≤ x.Eo ^ (0.000001 : ℝ)
  cue i j : ‖s.cue i j‖ ≤ x.Eo ^ (0.000001 : ℝ)

/-! ## Invocation -/

abbrev start : ℝ := 0.153
abbrev mid : ℝ := 0.159
abbrev last : ℝ := 0.173
abbrev stop : ℝ := 0.180

/-- Ordinary computation, spectator release, ordinary release. -/
inductive Act
  | draft
  | sky
  | paint

abbrev Act.start : Act → ℝ
  | .draft => PacketWriting.start
  | .sky => mid
  | .paint => last

abbrev Act.stop : Act → ℝ
  | .draft => mid
  | .sky => last
  | .paint => PacketWriting.stop

abbrev Act.I (j : Act) := Icc j.start j.stop
abbrev Act.J (j : Act) := Ico j.start j.stop

abbrev Act.band : Act → Station
  | .draft | .paint => .ord
  | .sky => .spec

/-- Invocation inputs. Weather supplied separately for each act so
estimates may use the higher memory parameter during `sky` and so the
causal embargo on future weather can be stated literally. Clip before
invocation. -/
structure Job (d : Dim) where
  e : Act → Env
  profile : d.Hand → VF
  w : d.Wand → ℂ
  z : d.Z → ℂ

structure TestJob (m : Mode) (v : ℂ → Job d) : Prop where
  env j : TestEnv m j.I (fun z => (v z).e j)
  profile i : TestVF m (fun z => (v z).profile i)
  w i : Test m (fun z => (v z).w i)
  z i : Test m (fun z => (v z).z i)

abbrev Job.anchor (v : Job d) : d.Hand → VF :=
  encode v.profile (Sum.elim v.w v.z)

/-- Weather hypothesis for trajectory and shadow conclusions. -/
def Job.Agrees (v : Job d) (e : Env) : Prop :=
  ∀ j : Act, Env.Agrees j.J (v.e j) e

def Job.Paced (v : Job d) (k : ℕ) (A : ℝ) : Prop :=
  ∀ j : Act, Pace j.I k A (v.e j).w

structure Result (d : Dim) where
  J : ℝ → VF
  payload : d.Tower → VF

structure TestResult (m : Mode) (r : ℂ → Result d) : Prop where
  emissions : TestTape m univ (fun z => (r z).J)
  payload i : TestVF m (fun z => (r z).payload i)

/-- Solver. In particular, `run` is independent of `Spec`. -/
structure Solver (d : Dim) where
  score : MotionSchedule
  trust : Spec d → d.Pocket .ord ⊕ d.Pocket .spec → Bool
  run : Job d → Result d

abbrev Solver.data (S : Solver d) (s : Spec d) : d.Wand → Bool :=
  Sum.elim (fun _ => true) (S.trust s)

variable (T : Studio d)

/-- Acceptance condition for a job with a given specification. -/
structure Deed (S : Solver d) (s : Spec d) (v : Job d) : Prop where
  ok : s.Ok T.x
  mild (j : Act) : T.mainCaps.Mild (T.x.E j.band) j.I (v.e j)
  profiles : T.mainCaps.Profiles T.x.Eo v.profile
  wand i : ‖v.w i - (ResponseSwitch.sign (S.data s i) : ℝ)‖ ≤ T.x.Eo ^ (-0.0105 : ℝ)
  z i : ‖v.z i‖ ≤ 1e12

def Ready (S : Solver d) (v : Job d) : Prop := ∃ s, Deed T S s v

/-- Payload prices (dimensionless, in own cell coordinates). -/
structure Canvas (x : Root) (s : Spec d) (z : d.Z → ℂ) (f : d.Tower → VF) : Prop where
  sup {b} (i : d.Paint b) : SupLe (f (Dim.lane i)) (x.E b ^ (0.00001 : ℝ))
  dark {b} (i : d.Paint b) : s.live b i.2 = false →
    SupLe (f (Dim.lane i)) (Real.exp (-(x.e 290.5)))
  moment {b} (i : d.Raw b) : s.live b i = true →
    ‖(x.E b ^ (0.0001 : ℝ)) • (∑ j, dipole (f (Dim.lane (b := b) (j, i))))
      - s.eval z b i‖ ≤ x.E b ^ (-0.0047 : ℝ)

abbrev inlet := T.mainCaps.cut T.x.Eo T.hand

variable (level : Station → ℝ)

abbrev fee (b : Station) := level b * (T.mainCaps.cell (T.x.E b)).unit

/-- Cell radius upon first release. -/
abbrev radius := T.mainCaps.N ^ (0.18 : ℝ)

abbrev rack (b : Station) : Board (d.Paint b) :=
  (T.mainCaps.cell (T.x.E b)).board (T.paint b) (fee T level b) (radius T)

/-- Terminal board. Two storage growths on the spectator side. -/
abbrev tower : Board d.Tower :=
  (rack T level .ord).sum (((rack T level .spec).grow 2).grow 4)

/-! ## Guarantees -/

/-- SDK guarantees for the result, including seam bills and trajectory.
`E` is the ordinary memory level; `F` spectator. -/
structure Flows (c : Caps) (E F : ℝ) (S : MotionSchedule)
    (A : Board d.Hand) (B : Board d.Tower) (v : Job d) (r : Result d) : Prop where
  has : B.Has r.payload
  radiant {e} : v.Agrees e → Radiant c E S e r.J
  spectator t : t ∈ Act.sky.J → c.Light F (r.J t)
  start : SupLe (r.J S.a) (c.Q ^ (-0.45 : ℝ))
  finish : SupLe (r.J S.b - B.weight c r.payload) (c.Q ^ (-0.45 : ℝ))
  pace {k X} : k ∈ Icc 2 c.depth → X ∈ Icc 1 (c.high ^ (0.01 : ℝ)) →
    v.Paced k X →
    Pace S.I k ((c.tax k) ^ 10000 * X) r.J ∧
      ∀ i, Jets k ((c.tax k) ^ 10000 * X) (r.payload i)
  shadow {e} : v.Agrees e →
    Shadow c S A B e v.anchor r.payload r.J (c.u 3200) (c.u 96000)

structure Solves (S : Solver d) : Prop where
  paid : Paid T.mainCaps (T.seat .early) start stop S.score
  canvas {s v} : Deed T S s v → Canvas T.x s v.z (S.run v).payload
  flows {v} : Ready T S v →
    Flows T.mainCaps T.x.Eo T.x.Et S.score (inlet T) (tower T level) v (S.run v)
  test {m v} : TestJob m v → (∀ z ∈ disk, Ready T S (v z)) →
    TestResult m (S.run ∘ v)
  embargo {v u} : v.profile = u.profile → v.w = u.w → v.e .draft = u.e .draft →
    EqOn (S.run v).J (S.run u).J Act.draft.J ∧
      (v.e .sky = u.e .sky → EqOn (S.run v).J (S.run u).J Act.sky.J)

structure Levels (x : Root) (level : Station → ℝ) : Prop where
  lo b : x.V ^ (-2 : ℝ) ≤ level b
  hi b : level b ≤ 1
  spec : level .spec ≤ x.V ^ (-0.090 : ℝ)

structure Award : Prop where
  ok : (tower T level).OK T.mainCaps
  apart : (tower T level).Apart
  solver : ∃ S, Solves T level S

open Analysis.AsymptoticField

class Granted [Scale] [Params] [Width] [Rental] [Roster] [Fleet] : Prop where
  award : Ev i, ∀ level, Levels (Root.system i) level → Award (Studio.current i) level

end PacketWriting
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
