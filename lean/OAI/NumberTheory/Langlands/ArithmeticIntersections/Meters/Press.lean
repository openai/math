module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor.FloorPull

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.Voice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lantern
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Raw

/-!
# A press and its raw output
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes}

open Node

/-- Data of raw samples above a sequence of stations. -/
structure Press (B : Base) [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    [Full B.R] where
  c : Conservatory B
  outer : BaseFrame
  U : UFrame ℕ
  L (n) : LabelCat B.R.Bs (Bank n)
  [law : ∀ n, (L n).Law]
  k (n) {p} (i : c.Sky p) : ((c.harp i).film (L n)).price.Recovery
  heat (n) {p} (i : c.Sky p) (M : ℝ) : (k n i).S.Section

variable [Full B.R] {E : Finset Nat.Primes}

namespace Press

attribute [instance] law

variable (d : Press B)

abbrev w (n) (i : d.c.Sky p) := (d.c.harp i).stand (d.L n)

@[instance_reducible] def lit (m n : ℕ) (i : d.c.Sky p) : Lantern p where
  m := m
  n := n
  ear := (d.c.harp i).ear
  C := B.R.Bs
  L := d.L n
  w := d.w n i
  k := d.k n i


variable [HaveSys]

@[instance_reducible] def raw (E : Finset Nat.Primes) : Raw E B.R.Bs where
  outer := d.outer
  U := d.U
  O p := Harp.GroundOld p B
  Ω p _ := d.c.Sky p
  μ p _ := d.c.mean p
  G := Bank
  K := d.L
  S _ n i := (d.k n i).S
  heat _ n i := d.heat n i
  spread _ n i := (d.c.harp i).spread _ (d.k n i)

/-- The single raw level common to all drawer systems. -/
structure Foyer where
  R : LabelCat B.R.Bs Floor
  [law : R.Law]
  lawful {p : Nat.Primes} (i : d.c.Sky p) : ((d.c.harp i).film R).Lawful
  res {p : Nat.Primes} (i : d.c.Sky p) : ((d.c.harp i).film R).Results
  k {p : Nat.Primes} (i : d.c.Sky p) : ((d.c.harp i).film R).price.Recovery
  scans {p : Nat.Primes} (i : d.c.Sky p) : ((d.c.harp i).stand R).Scans (k i)
  voice {p : Nat.Primes} (i : d.c.Sky p) : (d.c.harp i).Voice R (k i)
  draws (n) {p : Nat.Primes} (i : d.c.Sky p)
    (l : (d.w n i).film.Lawful) (r : (d.w n i).film.Results) :
    d.k n i = Floor.pull R l r (lawful i) (res i) (k i)

attribute [instance] Foyer.law

structure Ready : Prop where
  cal : d.c.Calibrated
  lawful (n) {p} (i : d.c.Sky p) : (d.w n i).film.Lawful
  results (n) {p} (i : d.c.Sky p) : (d.w n i).film.Results
  shines (m n) {p} (i : d.c.Sky p) : (d.lit m n i).Shines
  oven (n) {p} (i : d.c.Sky p) (M) (A) :
    d.heat n i M A = (d.w n i).point (d.k n i) A
      ((d.c.harp i).r.base (max M 0) A.lLab)
  voice (n) {p} (i : d.c.Sky p) : (d.c.harp i).Voice (d.L n) (d.k n i)
  ground : Nonempty d.Foyer

namespace Ready
variable {d : Press B} (h : d.Ready)
include h

lemma scans (n) (i : d.c.Sky p) : (d.w n i).Scans (d.k n i) :=
  (h.shines 0 n i).scans

lemma base (p : E) (s : (d.raw E).stack) (n) (i : d.c.Sky p) {M : ℝ} (hM : 0 ≤ M) :
    (d.raw E).base s p n i M =
      (d.w n i).mark (d.k n i) (s n) ((d.c.harp i).r.base M (s n)) := by
  simpa only [max_eq_left hM] using! h.oven n i M ((d.L n).sensorRow (s n))

end Ready
end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
