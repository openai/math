module

public import OAI.NumberTheory.Langlands.Mor.SatMono
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Calibration
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HNSection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar

/-!
# Old-row decks: interface to the measurement comparison

Paper 1 realization:F:comparison. We encode the old row $A$ with
different ports depending on side of the comparison (support vs measured)
and endpoint of the seam (low vs high). $A$ is bounded-slopes. The
prices of packets are put on arbitrary backgrounds $L$. This module
is interface only.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Arith Meters Measurements
open scoped Ac Measurements.PF.PrimeCentral

section
variable {R : Arith} {v : R.Place} [v.Central] {A : R.Bundle}

/-- Proof that the input port feeds strictly into a crate. -/
structure Feeds (u : Inlet (v.atL A.inB)) (c : Crate v A) : Prop where
  good : Bundle.BoundedSlopes u.port
  epic : ∃ f : Mor (v.ofL u.port).inB c.port.inB, (R.obj.map f).Epic ∧
    u.f = v.atL.map f ≫ₐ c.g.hom

/-- Proof that the output port reads strictly from a crate. -/
structure Reads (u : Outlet (v.atL A.inB)) (c : Crate v A) : Prop where
  good : Bundle.BoundedSlopes u.port
  sat : ∃ f : Mor c.port.inB (v.ofL u.port).inB, (R.obj.map f).SatMono ∧
    u.f = c.g.inv ≫ₐ v.atL.map f

def low (x : v.Lat A) : Inlet (v.atL A.inB) :=
  ⟨_, (Crate.canonical x).g.hom⟩
def high (x : v.Lat A) : Outlet (v.atL A.inB) :=
  ⟨_, (Crate.canonical x).g.inv⟩

end

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
  {N L : Type} {A : B.R.Bundle}

/-- A profile on an old row at all primes and scales.
`plain` for measured prices; `bass` for support prices. -/
structure Stereo (A : B.R.Bundle) where
  plain (p : Nat.Primes) (z : ℝ) : (B.prime p).Lat A
  bass (p : Nat.Primes) (z : ℝ) : (B.prime p).Lat A

section
variable [Full B.R] [B.R.BsClosed] [LMS.CompletionTheory.{0}]
  (σ : ∀ p, Specialization (B.prime p)) [∀ p, (σ p).Good]

def corrected {A : Row B.R.Bs} (R : ℝ) (f : B.R.generic A.asB) :=
  coneAdd (B.R.hnFlag A) (dilate R f)

structure Hits {A : Row B.R.Bs} (s : Stereo A.asB.bdl)
    (R ε : ℝ) (f : B.R.generic A.asB) : Prop where
  plain (p) {z} (hz : 0 ≤ z) :
    (s.plain p z).pt = (σ p).solar (dilate z f)
  bass (p) {z} (hz : 0 ≤ z) :
    let x := (σ p).solar (dilate (z/R) (corrected R f))
    (s.bass p z).pt ∈ Set.Icc (shift x (-(ε*z))) (shift x (ε*z))

end

structure Speakers (A : B.R.Bundle) where
  s : Stereo A
  t : Stereo A
  inlet (p : Nat.Primes) (z : ℝ) : Inlet ((B.prime p).atL A.inB)
  outlet (p : Nat.Primes) (z : ℝ) : Outlet ((B.prime p).atL A.inB)

variable [Finite L]

/-- Arrow probe with a connector `g`, as seen by each sample. Low endpoint at
time `-H`, high endpoint at 0. -/
def signal {X : PF.Roster B N} (S : PF.Station X)
    (g : L → Mor A.inB A.inB)
    (u : ∀ p, Inlet ((B.prime p).atL A.inB))
    (v : ∀ p, Outlet ((B.prime p).atL A.inB))
    (H : ℝ) : S.samples.Pack L :=
  fun p i =>
    (X.localD p i).arrow (.leaf (u p).port (-H) 0) (.leaf (v p).port 0 0)
      (fun l => (u p).f ≫ₐ (B.prime p).atL.map (g l) ≫ₐ (v p).f)

namespace Speakers

variable (d : Speakers A)
  {X : PF.Roster B N} (S : PF.Station X) (g : L → Mor A.inB A.inB)

def bass (H z : ℝ) :=
  signal S g (fun p => d.inlet p z) (fun p => d.outlet p z) (z*H)

def dual (H z y : ℝ) :=
  signal S g (fun p => low (d.s.plain p z)) (fun p => high (d.t.plain p y)) (z*H)

def plain (H z : ℝ) := d.dual S g H z z

def short (H κ : ℝ) := d.dual S g H κ 1

structure Sound [Full B.R] (R : ℝ) : Prop where
  feeds (p) {z} : 0 ≤ z → Feeds (d.inlet p z) (Crate.canonical (d.s.bass p z))
  reads (p) {z} : 0 ≤ z → Reads (d.outlet p z) (Crate.canonical (d.t.bass p z))

  compatible {N L : Type} [Finite L] [VerticalSystem] [Nontrivial N]
    {X : PF.Roster B N} (S : PF.Station X) (g : L → Mor A.inB A.inB)
    {M : PF.Market S.samples} [M.Law]
    (h : PF.HasPlayLaw S M)
    {r : ℝ} (hr : 0 < r) (cal : X.Q.Calibration r)
    {H : ℝ} (hH : 0 ≤ H) :
    M.Compatible R (d.bass S g H) (d.plain S g H)

end Speakers

/-- Main claim. Old split flags encoded simultaneously by support (bass) and
measured (plain) ports, matching the solar specializations, with HN correction
and mesh tolerance on bass. The support port may be strict (instead of the
lattice itself). `Sound.compatible` packages the key background trial law
between prices in any sensor market, supplied the usual heat calibration and
market play law. -/
class StereoAPI [LMS.CompletionTheory.{0}] : Prop where
  speakers {B : Base} [B.Regular] [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    [Full B.R] [B.R.BsClosed]
    (σ : ∀ p, Specialization (B.prime p)) [∀ p, (σ p).Good]
    {A : Row B.R.Bs}
    {f g : (B.R.generic.pull B.R.bs.inclR) A}
    (hf : (B.R.generic.pull B.R.bs.inclR).Split f)
    (hg : (B.R.generic.pull B.R.bs.inclR).Split g)
    {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ∃ d : Speakers A.asB.bdl, d.Sound R ∧ Hits σ d.s R ε f ∧ Hits σ d.t R ε g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks
