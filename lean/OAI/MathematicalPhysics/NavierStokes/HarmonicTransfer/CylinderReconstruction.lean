module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Volume
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Goal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Back

/-!
# Reassembled cylinder

Paper II proof, exit from the cylinder inverse.

This file is the packet-level interface for passing the result of the
construction (including the outermost microscopic feedback) to geometric
reconstruction/verification. Fields are smooth on the layer strips in the
variables (t, z, y, q), with Fourier angle implicit. On each vacuum side we
give the input (wall height, flux potential) for the potential-flow maps;
pressures here, including traces, are **unreduced**. All this is for
standalone emission; the axial domain is the line, not a circle.

We have full Euler identities for times of interest. They need not hold
everywhere during the startup stage in the past, but we require them on the
equation-validation region `Book.trusted`, in particular near every
edge/interface in a cell. This allows for a startup cutoff on part of the
microcell pressure/height calculation.

The interface is mostly packet language; its `brake` refers instead to
played fields. Euler here means the layer system with
vacuum boundary conditions; see `Decode` for reading it physically. The
height, mass and velocity fields in those equations are real in
the sense `star f = f`; in the linear appearances of pressure, potential
etc. we needn't assert this (can take real part when reading).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

/-- Playing a packet-valued motion into a physical one. -/
def Lane.play (l : Lane) : Motion :=
  ((playQ l.u, playQ l.v), playQ l.w, playQ l.m)

/-- Packet layer and wall fields. See also `BookLaw` and header. -/
class Book where
  y : Side → Skt
  f : Side → Skt
  pr : Side → Skt
  /-- Potential on each wall at initial time (fields smoothly extended). -/
  ai : Side → Skt
  lane : Block → Strip → Lane
  height : Vol
  radial : Vol
  p : Vol
  /-- Initial potential and axial impulse in the strips. -/
  phi : Vol
  impulse : Vol

namespace Book

/-- Rough size/tail budget. -/
def limit : ℝ := 1e110

def far (z : 𝓡) : Prop := Real.exp limit < ‖z‖

abbrev StripCoord := (((𝓡 × 𝓡) × 𝓡) × 𝓡)

def trusted : Set StripCoord :=
  {x | x.2 ∈ qBand.rims ∨ far (Frame.z x) ∨ -2 < Frame.t x}

def initial : Set StripCoord :=
  trusted ∩ {x | Frame.t x = Time.start}

/-- Signed radial acceleration divided by radius, expressed through
logarithmic radial velocity. -/
def acc (l : Lane) (W : Qpkt) : Qpkt :=
  l.D W + W^2 - l.v^2

/-- The Euler and other properties on one layer strip. -/
structure StripOK (i : Strip) (l : Lane) (Y W p phi impulse : Qpkt) : Prop where
  real : star l = l
  real_Y : star Y = Y
  real_W : star W = W
  norm_u : ‖l.u‖ ≤ Real.exp limit
  norm_v : ‖l.v‖ ≤ Real.exp limit
  norm_w : ‖l.w‖ ≤ Real.exp limit
  norm_m : ‖l.m‖ ≤ Real.exp limit
  small : ‖2 * Y - 1‖ < 1
  norm_p : ‖p‖ ≤ Real.exp limit
  norm_phi : ‖phi‖ ≤ Real.exp limit

  /-- Strictly positive physical mass at startup (at any angle). -/
  pos : ∀ x ∈ qSlab.dom, Frame.t x = Time.start → ∀ a,
    0 < cre (eval x a l.m) ∧ ‖eta‖ ≤ ‖cre (eval x a l.m)‖
  w_zero : Agree {x | x.2 ∈ qBand.rims} l.w 0
  /-- Back-label frame with controlled inverse determinant.
  Used to get polynomial costs in material parametrization. -/
  brake : ∃ g : Motion.Back, g.Good l.play ∧ star g = g ∧ ‖g‖ ≤ Real.exp 1e31

  dq_Y : dq Y = ((eta : 𝓒) * i.sgn) • l.m
  flow : 2 * Y * W = l.D Y
  continuity :
    dt l.m + dz (l.m * l.u) + da (l.m * l.v) + dq (l.m * l.w) = 0
  axial : Agree trusted (l.D l.u + dz p + acc l W * dz Y) 0
  angular : Agree trusted (l.D (2 * Y * l.v) + da p + acc l W * da Y) 0
  radial : Agree trusted (dq p + acc l W * dq Y) 0

  dz_phi :
    Agree initial (dz phi + impulse) (l.u - (U : 𝓒) • (1 : Qpkt) + W * dz Y)
  da_phi : Agree initial (da phi) (2 * Y * l.v + W * da Y)
  dq_phi : Agree initial (dq phi) (W * dq Y)
  da_impulse : da impulse = 0
  far_impulse : Agree {x | far (Frame.z x)} impulse 0

/-- Exact matching of adjacent strips at endpoints and traces at
the two layer faces. -/
structure Stacked (v : Vol) (tr : Side → Skt) : Prop where
  seam : v.Seam
  first : StripGridPoint.first.dip StripGridPoint.first.strip.start v = tr .inner
  last : StripGridPoint.last.dip StripGridPoint.last.strip.stop v = tr .outer

abbrev mass [Book] : Vol := fun b i => (lane b i).m

end Book

open Book

/-- Reassembled solution. Each strip solves Euler; matching,
vacuum BC and initial compatibility. See header. -/
class BookLaw [Book] [Vacuum] : Prop where
  strip (b i) :
    StripOK i (lane b i) (height b i) (radial b i) (p b i) (phi b i) (impulse b i)
  side (s) : PhysicalExtension.Input s (y s) (f s) (pr s) (ai s)

  stack_height : Stacked height y
  stack_p : Stacked p pr
  stack_phi : Stacked phi ai
  seam_impulse : Seams (fun a q => a.dip q impulse) qBand.margin
  first_impulse {e} (he : ‖e‖ ≤ qBand.margin) :
    StripGridPoint.first.dip (StripGridPoint.first.start e) impulse = 0
  last_impulse {e} (he : ‖e‖ ≤ qBand.margin) :
    StripGridPoint.last.dip (StripGridPoint.last.stop e) impulse = 0
  seam_mass {a b : StripGridPoint} : a.Adj b → ∀ {e}, ‖e‖ ≤ qBand.margin →
    Agree {x | x.1 = Time.start} (a.dip (a.stop e) mass) (b.dip (b.start e) mass)

/-- Achieves target, as read on bore wall data by `readProbe`. -/
class BookProbe [Book] [Vacuum] [Meters] [Capacity] [Intent] : Prop where
  read (l : ObsKey degree) (t : 𝓡) (ht : t ∈ Set.Icc 0 emissionTimescale) :
    cre (readProbe l (ExteriorPotential.cvt .inner (y .inner) (f .inner)) t) +
      (if l.i = 2 ∧ l.k = 0 then U else 0) = Intent.target l t

namespace Book

lemma isOpen_far : IsOpen {z | far z} :=
  isOpen_Ioi.preimage continuous_norm

lemma isOpen_trusted : IsOpen trusted :=
  (qBand.open_rim.preimage continuous_snd).union
    ((isOpen_far.preimage Frame.z.continuous).union (isOpen_Ioi.preimage Frame.t.continuous))

end Book

lemma StripGridPoint.collar_start (p : StripGridPoint) {e} (he : ‖e‖ ≤ qBand.margin) :
    p.start e ∈ qBand.rims := by
  unfold StripGridPoint.start Strip.start Strip.sgn
  split
  · exact Or.inr (by simpa)
  · exact Or.inl (by simpa)

lemma StripGridPoint.collar_stop (p : StripGridPoint) {e} (he : ‖e‖ ≤ qBand.margin) :
    p.stop e ∈ qBand.rims := by
  unfold StripGridPoint.stop Strip.stop Strip.sgn
  split
  · exact Or.inl (by simpa)
  · exact Or.inr (by simpa)

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
