module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Sweep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight
public import OAI.NumberTheory.Langlands.Fair

public import OAI.NumberTheory.Langlands.Similarity

/-! # Unrestricted limits and motion at a Lie level -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith
open scoped Ac

open ED Filter Topology

variable {I : Type} {U : UFrame I}

abbrev Power (U : UFrame I) (R T : Arith) :=
  Wide U (fun _ => R) T

def chordUnit {R : I → Arith} {T : Arith} (p : Passage U R T)
    (s : ∀ i, Scalar (R i)) : Scalar T :=
  fun a => p.unit.mor p.unit (fun i => s i a)

abbrev chime {R T : Arith} (u : Power U R T) (s : Scalar R) : Scalar T :=
  chordUnit u.pass (fun _ => s)

section

variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G} {close : Bool} {s : Scalar R}
variable {T S : Arith}
variable {u : Power U (m.horiz close).R T} {v : Power U R S}

variable (m close) in
abbrev tone (s : Scalar R) (u : Power U (m.horiz close).R T) :=
  chime u (m.scalar s close)

/-- Realize horizontally at the original level. -/
abbrev send (m : PrimeMotion P G) (close : Bool) :=
  (m.horiz close).realize.toTMap

/-- Translate at the original level. -/
abbrev move (m : PrimeMotion P G) (close : Bool) (z : TimeGroup G) :=
  (m.D.translate close z).toTMap

variable (m close u v)

/-- Realization at the limit (termwise, strong). -/
abbrev Sends :=
  Sweep u.pass v.pass (fun _ => send m close) 1

/-- Translation at the limit, scaled according to `y`. -/
abbrev Swings (z : I → TimeGroup G) (y : TimeGroup G) :=
  Sweep u.pass u.pass (fun i => move m close (z i)) y.scale

variable (s)

/-- Realization and translation at these two unrestricted limits.
The Zoom assertions at source allow `SweepLaw` to apply here and
for iteration (even varying the input levels).
Uniqueness up to tensor iso by `Synchrony`. -/
structure Scene : Prop where
  left : Compatible T
  right : Compatible S
  zoom (z) : Zoom (move m close z) z.scale
  az : Zoom (send m close) 1
  realize : ∃ f, Sends m close u v f
  isometric {f} (r : Sends m close u v f) :
    (tone m close s u).Similarity (chime v s) f.bundleT 1
  translate {z y} (h : Tendsto z U.f (𝓝 y)) : ∃ f, Swings m close u z y f
  similarity {z y f} (r : Swings m close u z y f) :
    (tone m close s u).Similarity (tone m close s u) f.bundleT y.scale
  one {f} (r : Swings m close u 1 1 f) :
    Nonempty ((bus f).Link (.id _))
  seq {z y f z' y' g k}
      (r : Swings m close u z y f) (r' : Swings m close u z' y' g)
      (t : Swings m close u (z * z') (y * y') k) :
    Nonempty (((bus f).seq (bus g)).Link (bus k))

end

variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}

structure LimitMotion (U : UFrame I) (m : PrimeMotion P G) (close : Bool)
    (s : Scalar R) : Prop where
  horizontal : ∃ T, Nonempty (Power U (m.horiz close).R T)
  ambient : ∃ S, Nonempty (Power U R S)
  scene {T S} (u : Power U (m.horiz close).R T) (v : Power U R S) :
    Scene m close s u v

def LimitMotions : Prop :=
  ∀
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
    {L : ℝ} {I : Type} {U : UFrame I}
    {R : Arith} {P : PrimePlaces R} {t : Tape P L}
    [R.NeutralTensor]
    {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
    {close : Bool}
    [U.CI],
    Fair l m → s.Valid → (close = true → R.FormComplete) →
      LimitMotion U m close s

end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
