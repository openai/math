module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Reach
public import OAI.NumberTheory.Langlands.Slab
public import OAI.NumberTheory.Langlands.Score.ExtLevel
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Local conditioning principle

We will obtain conditioning (in the optimization criterion) from a more
local version, where the object being conditioned on is simply the current
spectator, with its current bundle structure. We construct an account for
each cut with the spectator; the total money available is

* degree of the cut minus pairing with spectator slopes.

Then we can go to spectator grades over any slab of slopes and cash out the
portion of the account due to that slab.

Here we specify this principle as the property `Zone.Cash`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith

variable {O : Arith} {I : O.B → Type}

namespace Hub

variable (h : Hub O) (P : h.R.Bundle) {A : O.B}

/-- Cylinder of a spectator slope prefix. -/
def high (A : O.B) (r : EReal) : h.Cut P.gen A :=
  (tRight (h.F A)).sub (P.hn.geE r)

/-- Mass of spectator slopes in a slab. -/
def mass (s : Slab) : ℝ :=
  s.diff fun r => rk (P.hn.geE r)

/-- Upper tail mass of a cut. -/
def tail (p : h.Cut P.gen A) (r : EReal) : ℝ :=
  rk (p ⊓ h.high P A r)

/-- Pairing with spectator slopes. -/
def pair (p : h.Cut P.gen A) : ℝ :=
  ∫ t : ℝ, h.tail P p t - if t < 0 then rk p else 0

/-- Cut's pixel allocation for a slab. -/
def cells (s : Slab) (p : h.Cut P.gen A) : ℝ :=
  s.diff (h.tail P p)

abbrev d (p : h.Cut P.gen A) := (h.obj P A).d p
abbrev Rat (p : h.Cut P.gen A) := h.d P p ≠ ⊥

/-- Hypotheses for local conditioning. The degree hypothesis implies in
particular that seed cuts are rational. -/
structure Bankable (x : Run I) (f : Tile.Sheet h.F I P.gen) : Prop where
  reach : Reach x h f
  fits (A : O.B) (r : EReal) : Tile.Fits h.F x.plan f (h.high P A r)
  pair_le {A : O.B} (i : I A) : ↑(h.pair P (f i)) ≤ h.d P (f i)

/-- Accounts covering degree minus pairing. -/
structure Account where
  reserve {A : O.B} : h.Cut P.gen A → EReal → ℝ
  total {A : O.B} (p : h.Cut P.gen A) (hp : h.Rat P p) :
    (h.d P p).toReal - h.pair P p ≤ Slab.whole.diff (reserve p)
  null (s : Slab) (hs : h.mass P s = 0) {A : O.B} (p : h.Cut P.gen A) (hp : h.Rat P p) :
    s.diff (reserve p) ≤ 0

variable {h P}

/-- Cashing a positive-mass slab. -/
structure Payment (c : h.Account P) (x : Run I) (f : Tile.Sheet h.F I P.gen)
    (s : Slab) (k : Hub O) (H : k.R.Spectator) where
  /-- Grading operation (really only used on rational cuts). -/
  grade {A : O.B} : h.Cut P.gen A → k.Cut H.obj.gen A
  reach : Reach x k (fun i => grade (f i))
  fits {A : O.B} (p : h.Cut P.gen A) (hp : h.Rat P p)
    (hf : Tile.Fits h.F x.plan f p) :
    Tile.Fits k.F x.plan (fun i => grade (f i)) (grade p)
  sends {A B : O.B} (g : Mor A B) {p : h.Cut P.gen A} {q : h.Cut P.gen B}
    (hp : h.Rat P p) (hq : h.Rat P q) (le : (h.plates P.gen).map g p ≤ q) :
    (k.plates H.obj.gen).map g (grade p) ≤ grade q
  cyl {A : O.B} (B : O.B) (p : h.Cut P.gen A)
    (hp : h.Rat P p) (hp' : h.Rat P ((h.ten P.gen).cyl B p)) :
    grade ((h.ten P.gen).cyl B p) = (k.ten H.obj.gen).cyl B (grade p)
  rank {A : O.B} (p : h.Cut P.gen A) (hp : h.Rat P p) :
    h.mass P s * rk (grade p) = h.cells P s p
  rat {A : O.B} (p : h.Cut P.gen A) (hp : h.Rat P p) : k.Rat H.obj (grade p)
  paid {A : O.B} (p : h.Cut P.gen A) (hp : h.Rat P p) :
    s.diff (c.reserve p) ≤ h.mass P s * (k.d H.obj (grade p)).toReal

end Hub

/-- Local conditioning in the zone. -/
def Zone.Cash (Z : Zone O) : Prop :=
  ∀ {I : O.B → Type} (x : Run I) (h : Hub O), Z h →
    ∀ (P : h.R.Bundle) (f : Tile.Sheet h.F I P.gen), h.Bankable P x f →
      ∃ c : h.Account P, ∀ s : Slab, 0 < h.mass P s →
        ∃ y : Run I, Z y.toHub ∧
          ∃ g : Hub.Payment c x f s y.toHub y.H, (∀ {A : O.B} (i : I A), g.grade (f i) = y.seed i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
