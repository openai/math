module

import OAI.NumberTheory.Langlands.Tilt.TiltClosed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.SlideProjection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirAtom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.CueAPI

/-!
# Digit packets and old strokes: projection among raw systems
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Reel Air BLine
open scoped Ac PF.PrimeCentral

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

namespace Press.Foyer

variable {d : Press B} (j : d.Foyer)
variable {p : Nat.Primes} (i : d.c.Sky p)

abbrev stage := (d.c.harp i).stand j.R

inductive Slide (a : Archive B) (S : StudyOf p) (V : Region p) :
    ∀ A, (Ground p → (j.k i).S A) → Prop where
  | packet {D : ALab finiteKit} [Digit.PPower p D] {r : Air.Range}
      {xs : List (Note p D (Ground p) r)} (P : Spool) (h : Moves xs S V) :
      Slide a S V _ (receive xs P (j.stage i) (j.k i))
  | literal (A : Row B.R.Bs) {y} (hy : (a p).Mark S V A.asB y) :
      Slide a S V (j.R.inclR.row A)
        (fun z => (d.c.harp i).spread j.R (j.k i) (y z).pt)

def slides (a : Archive B) (S : StudyOf p) (V : Region p) : Rack.Gens (j.k i).S (Ground p) := j.Slide i a S V

variable {a : Archive B} {S : StudyOf p} {V : Region p} {T : PlaceTower}

abbrev row (val : (a p).Valid) {r : Request p} (h : r.Good S V) :=
  ((a p).row r (val.rank_pos h)).asBs (val.neutral _ _).boundedSlopes

lemma frame (val : (a p).Valid) {r : Request p} (h : r.Good S V) :
    j.Slide i a S V (j.R.inclR.row (row val h))
      (fun z => (d.c.harp i).spread j.R (j.k i) ((a p).stroke r z).pt) :=
  .literal (row val h) (.of_request h _)

open Patchwork VerticalSystem

variable [TestableAPI] [AtomAPI] [PaintAPI] [Harp.HarpAtomAPI]
  [PacketAPI] [Digit.PeriodAPI] [Literal.Helpers] [ObserveAPI]

theorem joint (host : d.c.Hosts T a) (hv : S.Domain V) :
    Jensen.On (j.k i).S V (j.slides i a S V) := by
  let h := d.c.harp i
  choose cash compat using fun s => exists_compatible (h.r.c s)
  have ok := h.good_camera _ (fun s => (compat s).law) (j.lawful i) (j.res i)
  have jo := AtomAPI.joint ok (j.k i) hv.adm hv.isOpen hv.sub
  refine jo.of_le ?_
  intro A x hx
  cases hx with
  | packet P g =>
    exact atom _ ok compat (h.valid _) (j.scans i) hv.isOpen hv.sub g P
  | literal A hy =>
    simp only [Harp.spread_pt]
    have m : h.Mounted (a p) := fun s => host.install p s
    exact (Harp.HarpAtomAPI.mounted_atom ok (j.voice i).lens hv.isOpen m (host.valid p)
      (A := A) hy).mem hv.isOpen

theorem projection (host : d.c.Hosts T a) (hv : S.Domain V)
    {A B : Row j.R.cat} (h : A.Same B)
    {x : Ground p → (j.k i).S h.sum}
    (hx : Jensen.Expr _ (HarmOn V) (j.slides i a S V) x) :
    WPSHOn V (fun z => rk ((j.k i).S.proj h (x z))) :=
  SlideProjection.word h hv.isOpen (j.joint i host hv) hx

end Press.Foyer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
