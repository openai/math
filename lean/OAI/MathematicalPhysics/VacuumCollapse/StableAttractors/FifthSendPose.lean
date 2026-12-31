module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFinal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Admissible printing programs

The spots of Send.2, with common radius exponent `Ep.r`.
Positions in centered aligned coordinates, labels in **physical**
(unscaled) units. Glyphs (profiles) are in the latter coordinates.
`Ep.illuminate` gives the two glyphs (bias and fast) to be sent on a beam
for a spot.

* `Loom`: incident pair, `false`/A and `true`/B
* `Loom.GoodDir`: admissibility of one beam's fast modulation direction
* `FlashAtom.Valid`: one modulated piece on the beam
* `Spot.Ready`: admissible spot of a color
* `Album.Valid`: admissible printing program (fixed, repeated every epoch)
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Ep

open Fifth

variable [Epoch]

/-- Label map of a printing beam, in centered coordinates. -/
def printY : ℋ (Fibre → X 4 → X 3) :=
  fun i x => (duct i.port 0).labels (fromPrint i.sender 0 x)

/-- Label at the center of a spot. -/
def spotY : ℋ (Spot → Bool → X 3) :=
  fun s b => printY (s.loom.beam b) s.center

/-- Carrier covector at the vertex. -/
def printCov : ℋ (Fibre → X 4) :=
  fun i => jac (printY i) 0 2

/-- Raised carrier covector at the vertex. -/
def printRay : ℋ (Fibre → X 4) :=
  fun i => (print0 i.sender 0).inv.mv (printCov i)

def spotMask : ContDiffBump (0 : X 3) := ⟨1/2, 1, by norm_num, by norm_num⟩

/-- Bias profile, centered on this spot's label. -/
def bias : ℋ (Spot → Bool → Glyph) :=
  fun s b Y => spotMask (K.val ^ r • (Y - spotY s b))

end Ep
end

section
namespace Fifth

open Ep

def Spot.glyph (s : Spot) (b : Bool) : Glyph :=
  ((s.atoms b).map FlashAtom.p).sum

variable [Epoch]

/-- Modulation phase of an atom as a function of the label. -/
def FlashAtom.phase [Cur] (a : FlashAtom) (c : Tint) (f : X 3) (Y : X 3) : ℝ :=
  K.val ^ c.x * a.ω * (f ⬝ᵥ Y)

def FlashAtom.amp [Cur] (a : FlashAtom) (c : Tint) (f : X 3) : Glyph :=
  fun Y => Complex.exp (Complex.I * ((-a.phase c f Y : ℝ) : ℂ)) * a.p Y

/-- One atom with label center and fast direction. After demodulation,
low cap on the amplitude. Support narrower than the bias radius. -/
structure FlashAtom.Valid (c : Tint) (f center : ℋ (X 3)) (a : ℋ FlashAtom) : Prop where
  mag : K.Mag 0 a.ω
  sym (Y : ℋ (X 3)) : K.Sym (c.x - c.rf) 1000 (a.amp c f) Y
  support (Y : ℋ (X 3)) : ¬ K.Bd (-1.5 * r) (Y - center) → K.Negl (a.p Y)

namespace Send

def gram (u v : X 4) : ℝ :=
  let g := mink 3
  g.bil u u * g.bil v v - g.bil u v ^ 2

def test [Cur] (f : X 3) : ℝ :=
  gram finalScreen (quartet.out.proj.tp.mv f)

end Send

/-- Screen and crossing tests for a fast modulation on one beam.
The first requires the modulation form pulled back to the final
quartet to span a spacelike plane with the screen normal. The second
requires the modulation form to be transverse, at print, to the
other beam. -/
structure Loom.GoodDir (l : ℋ Loom) (b : Bool) (f : ℋ (X 3)) : Prop where
  bd : K.Bd 0 f
  screen_pos : Ev (0 < Send.test f)
  screen_lo : K.Lo 0 (Send.test f)
  transverse : K.Lo 0
    ((jac (printY (l.beam b)) 0).tp.mv f ⬝ᵥ printRay (l.beam (!b)))

/-- Spot validity, with a fixed color. The center coordinates are in
the aligned chart at print vertex; `u` is scaled time. The spot uses
one modulation direction per beam, but may have many atoms. -/
structure Spot.Ready (c : Tint) (s : ℋ Spot) : Prop where
  tint : Ev (s.tint = c)
  loom : Ev (s.loom ∈ looms)
  time : Ev (c.ValidTime s.u ∧ s.center 0 = K.val ^ (-l) * s.u)
  space : K.Bd (-1.2 * l) (X.tail s.center)
  dir (b : Bool) : Loom.GoodDir s.loom b (s.fastDir b)
  card (b : Bool) : K.Bd 1000 (Nat.cast (R := ℝ) (s.atoms b).card)
  atom (b : Bool) (a : ℋ FlashAtom) (ha : Ev (a ∈ s.atoms b)) :
    FlashAtom.Valid c (s.fastDir b) (spotY s b) a

/-- Scheduling and late-dedication conditions between spots. -/
structure Spot.Apart (s t : ℋ Spot) : Prop where
  time : Ev (s.loom.sender = t.loom.sender) → K.Lo 0 (s.u - t.u)
  dedicated : Ev (s.loom.sender = true → s.loom ≠ t.loom)

/-- A program to be repeated every epoch: an admissible set of
spots with subpower count. -/
structure Album.Valid (a : ℋ Album) : Prop where
  card : K.Bd 0 (Nat.cast (R := ℝ) a.card)
  nodup : Ev a.Nodup
  spot (s : ℋ Spot) (hs : Ev (s ∈ a)) : ∃ c, Spot.Ready c s
  apart (s t : ℋ Spot) (hs : Ev (s ∈ a)) (ht : Ev (t ∈ a)) (h : Ev (s ≠ t)) :
    Spot.Apart s t

def Album.Apart (a b : ℋ Album) : Prop :=
  ∀ s t : ℋ Spot, Ev (s ∈ a) → Ev (t ∈ b) → Spot.Apart s t

end Fifth
end

namespace Ep

open Fifth

/-- Glyph on a beam of a spot (false: bias, true: fast in the last index). -/
def illuminate [Epoch] : ℋ (Spot → Bool → Bool → Glyph) :=
  fun s b fast => if fast then s.glyph b else bias s b

end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
