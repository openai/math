module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Field

/-!
# Readout for endpoint and tightness assays

SR §§26,34.

* `Poster`: an edit with private meters for all pods of a harvest.
  No public leg. Each private slot uses the same reading and meter kit.
* A `Mic` gives a reading. We care about integrating its value and
  computing its flat response (gradient) on a render.
* We use microphones on ordinary readings, on the core of a slot for
  leg contact (pulled responses), and on tilt targets at the assay ray.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

abbrev Screen.Rep (T : Screen B S) (a : T.R) := ∀ i, T.W i a

/-- A reading of a render, sampled according to μ. Typically
`weight * J x (temperature z) z`. -/
structure Mic (r : Render a) {Ω : T.I → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) where
  read (i : T.I) (x : State (T.E i).X (r.full i).lab) (z : Ω i) : ℝ

namespace Mic

variable {r : Render a} {Ω : T.I → Type} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)}
  (c : Mic r μ)

def total (i : T.I) (x : State (T.E i).X (r.full i).lab) : ℝ :=
  ∫ z, c.read i x z ∂μ i

def flat (u : T.Rep a) (i : T.I) (x : r.V) : ℝ :=
  c.total i (r.ins i (u i) x.ofLp)

def grad (u : T.Rep a) : r.V := Classical.epsilon <| Assay.Deriv T.U (c.flat u)

/-- Integrable reading with uniform Lipschitz total, has
the given (`Mic.grad`) flat derivative. -/
structure Audible (u : T.Rep a) : Prop where
  integrable (i x) : Integrable (c.read i x) (μ i)
  lip : ∃ L, ∀ i x y, |c.total i y - c.total i x| ≤ L * dist x y
  grad : Assay.Deriv T.U (c.flat u) (c.grad u)

end Mic

namespace Render

open Analysis.Langlands

variable (r : Render a)

/-- Phase-arm reading, measure normalized to probability. -/
def chord (b : Bool) (k : r.A.s.Ticket r.N) : Mic r r.A.axisLaw where
  read i x z := ((r.E i).axis b r.A.p).J x (r.axis i b k (T.mark i z)) z

/-- Relative reading of *one* private slot. -/
def stem (j : r.q.Id) (i : T.I) (x : State (T.E i).X (r.full i).lab)
    (z : TimeGroup (T.Gr i)) : ℝ :=
  (r.E i).rel.J x (r.q.ages j (T.blur i z) • r.leg i (some j) (T.record i z)) z

/-- Ordinary leg. -/
def pitch (b : Bool) (j : r.q.Id) : Mic r (fun i => TimeGroup.kappa (T.Gr i)) where
  read i x z := (if b then Age.u z else 1) * r.stem j i x z

/-- Spectral leg (base test kernel). -/
def song (f : Age B.C.base.G) (j : r.q.Id) : Mic r (fun i => TimeGroup.kappa (T.Gr i)) where
  read i x z := Age.rt z * r.stem j i x z * T.music.M.K f (T.blur i z)

/-- Leg with contact. On a pitch band, total units. -/
def echoLeg (R : Ribbon T.music) (s : ℝ) (j : r.q.Id) :
    Mic r (fun i => (r.A.light i).clockSlot R) where
  read i x z := min 1 (s * Age.u z) * r.stem j i x z

/-- Temperatures on phase pairs. -/
abbrev Ray := ∀ i : T.I, r.A.Face i → Tone (r.full i).lab

/-- Target response on a ribbon (total units with pitch measure). -/
def shout (R : Ribbon T.music) (s : ℝ) (t : r.Ray) : Mic r (r.A.film R) where
  read i x z := ((r.E i).ray r.A.p s).J x (t i z) z

structure Loud (R : Ribbon T.music) (s : ℝ) (t : r.Ray) (u : T.Rep a) : Prop where
  audible : (r.shout R s t).Audible u
  meas i : Measurable (t i)
  bdd i : ∃ C, ∀ z x y, |t i z x y| ≤ C

end Render

variable {v : Bool} {t : ℝ}

/-- A program for assays of one ray, parametric in the number N of stake copies.
We only use uniform private readings. -/
structure Poster (A : Arena T) (o : Bool) (a : T.R) (h : Harvest T.music v t) where
  fill : unitInterval
  axis : Brush T (T.reg · a)
  meter : Meter T.top
  leg : Brush T (T.plus · a)
  extra : Padding T.top

abbrev Harvest.core (h : Harvest T.music v t) (j : h.I) := (h.pod j).core

namespace Poster

variable {A : Arena T} {o : Bool} {h : Harvest T.music v t}
  (P : Poster A o a h)

/-- Unchanged across N. -/
abbrev edit : Edit T a where
  fill := P.fill
  axis := P.axis
  age := 0
  rel := 0
  Id := h.I
  meter _ := P.meter
  ages j := (h.pod j).f
  priv _ := P.leg
  speed _ := 1

/-- The render. -/
abbrev run (N : ℕ+) : Render a := A.render o P.edit N P.extra

abbrev echoLeg (N : ℕ+) (s : ℝ) (j : h.I) := (P.run N).echoLeg (h.core j) s j

/-- Ordinary derivative table for one-point-ray assays.
The eye is supplied at representative u of point x.
Family used on all assay posters.
We state the axis gradient coordinate-wise to specify the single meter
spike; likewise leg contact and spectral. -/
structure Plays (N : ℕ+) (s : ℝ) (x : A.g.X a) (u : T.Rep a) : Prop where
  chord (b k) : ((P.run N).chord b k).Audible u
  pitch (b j) : ((P.run N).pitch b j).Audible u
  echoLeg (j) : (P.echoLeg N s j).Audible u

  song (f j) : ((P.run N).song f j).Audible u
  vacancy (b q) : ((P.run N).chord b (.inr q)).grad u = 0
  active (b j tag) :
    ((P.run N).chord b (.inl j)).grad u tag =
    if tag = (P.run N).stake b j then A.s.d * (1 - A.leak (o ^^ b) x (5 * j.1.val))
    else 0
  echoLeg_cross j {tag} : tag ≠ (P.run N).priv j →
    (P.echoLeg N s j).grad u tag = 0
  song_cross f j {tag} : tag ≠ (P.run N).priv j →
    ((P.run N).song f j).grad u tag = 0

end Poster

end OAI.NumberTheory.Langlands.BlochKato.SR
