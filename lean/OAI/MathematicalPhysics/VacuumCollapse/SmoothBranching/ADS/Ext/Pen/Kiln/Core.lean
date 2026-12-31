module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkSnap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Pulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Theory

/-!
# Tile-harmonic inversion (ordinary pen): formulas

See ADS breact ("Replacing a congruence by optical patches") and, for the
symbol calculation, F A2. Here we program the tile axis. This comes after
the hard and mask axes in elimination order. The tile phases have spacelike
covectors, so inversion at a nonzero tile harmonic uses only the *virtual*
case of the general axis calculation. In particular, it is local in spacetime.

There is no need for a mast (or its unwrapped phases) in these formulas:
the pixel needs only the tile frequency one-form. For calibration we can
work with any local primitive. This also lets us define the whole plan
(area of validity, windows, etc.), not just the operator itself, in terms of
the immutable snapshot and the width hierarchy.

* `pixel`: symbol data, for harmonic one. For harmonic j we can then
  reuse the virtual pulse, just scaling its density response by j⁻².
* `horn`: multiplier, based on the pixel.
* `mu`: a frequency multiplier for optical inversion. After this division,
  pairing with a phase derivative just sees the tile covector.
* `plan`: calibration data, using unboosted windows wherever the sail
  is fully flagged and has a primitive.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Kiln

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Wing
open scoped Matrix

variable [Zoom] {s : Staff}

section Pixel

variable (p : Snap s K) (x : K4)

/-- Tile covector in pitch units. -/
def momentum : K4 := p.mill.τ • p.stave.sail.freq x

/-- Raised covector. -/
def raised : K4 := (p.nom x)⁻¹ *ᵥ momentum p x

/-- Lorentz square. -/
def q : K := dotProduct (momentum p x) (raised p x)

/-- Inverse Lorentz square, clipped. -/
def iq : K := clipInv p.mill.clip (q p x)

/-- Choice of field slice: annihilate this vector. -/
def v : K4 := iq p x • raised p x

/-- Pixel for spacelike inversion.

The formula need not be valid everywhere. The inputs of interest are
supported where it *is* valid, so no taper is needed; the clip is for
rendering and liftability. -/
def pixel : Axis.Pixel KC where
  jac := 1
  ijac := 1
  scale := 1
  iscale := 1
  m := (p.nom x).map KC.ofK
  u := ((p.nom x)⁻¹).map KC.ofK
  p i := momentum p x i
  v i := v p x i
  iq := iq p x
  h := 0
  amp := 0
  iamp := 0
  b := 0
  factor := ((Stave.volume (p.nom x))⁻¹ : K)
  n1 := 0
  n2 := ((p.mill.τ / (2 * K.pi)) ^ 2 : K)

end Pixel

/-- The tile oscillator. -/
def horn (p : Snap s K) : Axis.Horn (Fin 1) where
  C _ f x := (pixel p x).slice (f x)
  T k f x := ((k 0 : KC)⁻¹ ^ 2) • (pixel p x).invert (f x)

/-- Tile optical multiplier. For tiles there's no wing selection; we use
only the first channel. The zero harmonic gets zero (reciprocal convention). -/
def mu (e : Bool) (k : Clock (Fin 1)) : KC :=
  if e then 0 else (-KC.I / (4 * (K.pi : KC))) * (k 0 : KC)⁻¹

variable (a : Key) (p : Snap s K)

/-- A local primitive (in turns, including full tile frequency) in
a fully flagged region. -/
structure Patch (a : Key) (sail : Sail K) (x : K4) (φ : K4 → K) : Prop where
  flag : ∀ y ∈ disc (a.w 0) x, sail.flag y = 1
  hol : Hol φ (disc (a.w 0) x)
  dif : ∀ y ∈ disc (a.w 0) x, ∀ h, difZ φ y h = dotProduct (sail.freq y) h

/-- A window on such a patch.

If the harmonic `j` has price `r` (exactly), then the positive speed cost
is the tile pitch index minus `r`. The carrier frequency factor `n`
is signed and in radians. -/
def window (j : K) (x : K4) (φ : K4 → K) (r : ℝ) : Axis.Window where
  secular := false
  fee := a.w 1000
  rate := a.w 1000
  speed := a.w 20000 - r
  S := disc (a.w 0) x
  chart := id
  scale := 1
  e z := KC.wave (j * φ z)
  n := (2 * K.pi * j / p.mill.τ : K)
  k z := (pixel p z).p
  m z := (pixel p z).m
  u z := (pixel p z).u
  p z := (pixel p z).p
  v z := (pixel p z).v
  vol z := Stave.volume (p.nom z)

  h := 0
  amp := 0
  b := 0
  rail _ := none
  socket := 0
  taper := 1
  fine := 1
  fineTT := 1

/-- Tile plan and calibration data. -/
def plan : Axis.Plan (Fin 1) where
  Λ := {z | Price (-a.w 0) z}
  range := {k | k 0 ≠ 0 ∧ Price (-a.w 0) (k 0)}
  face _ := {x | ∃ φ, Patch a p.stave.sail x φ}
  windows k :=
    {w | ∃ x φ r, Patch a p.stave.sail x φ ∧ ExactPrice r (k 0) ∧ w = window a p (k 0) x φ r}
  extra _ := True

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Kiln
