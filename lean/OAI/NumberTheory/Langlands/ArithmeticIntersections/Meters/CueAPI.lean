module

public import OAI.NumberTheory.Langlands.MarkingBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Fresco
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.MeterMotion

/-!
# Cues generating joint Jensen in the recovered systems
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Reel Node Filter BLine
open scoped Ac PF.PrimeCentral _root_.Topology

section

variable {rawFog : UFrame ℕ} [RawFree rawFog]

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

variable {p : Nat.Primes} {S : StudyOf p} {V : Region p}

namespace Press
variable (d : Press B)

/-- Local joint cue. -/
structure Cues (a : Archive B) (S : StudyOf p) (V : Region p)
    (n : ℕ) (i : d.c.Sky p) where
  gens : Rack.Gens (d.k n i).S (Ground p)
  joint : Jensen.On (d.k n i).S V gens
  renders (b) (f) (t) : ((d.w n i).fresco (d.k n i) b f t).Renders S V gens
  old (A : Row B.R.Bs) {y} (hy : (a p).Mark S V A.asB y) :
    (fun z => (d.c.harp i).spread (d.L n) (d.k n i) (y z).pt) ∈
      gens ((d.L n).inclR.row A)

end Press

end

/-- All local cues exist. -/
class CueAPI [VerticalSystem] : Prop where
  cues {rawFog : UFrame ℕ} [RawFree rawFog]
    {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    [Full B.R] [HaveSun]
    {d : Press B} (hd : d.Ready) {T a} (host : d.c.Hosts T a)
    {p : Nat.Primes} {S : StudyOf p} {V : Region p} (hv : S.Domain V) (n) (i) :
    Nonempty (d.Cues a S V n i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

