module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Press

/-!
# Optical prescription at one point in the gliding wave collar

A rank statement for the transaction controls.
Cf. ADS bchirp (Optical dictionary); F.C12 (linear control on
the collar), part 2.

* We buy one meridian-frame jet monomial, together with very small physical
  response.
* The pose and mask waveform are not chosen here. The input is a set of
  runs, already paid for on the pose. The contract gives combining weights,
  independent of the pose.
* Witnesses require only certain observations of the runs (including
  quantification over proper aperture slits). There is no coherence
  assumption on how they are obtained across nodes.
* There **is** coherence in the ink, which does not depend on stencil node.

Contract: `Ruby.Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Ruby

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Head E.Ark
open scoped Matrix

abbrev Word := Fin 24 → Fin 2

variable [Request] [Design] [Forecast] [Pen.Press] [Head.Flute]

section

variable [Zoom] {i : Issue}

/-- Fields in the two response channels, at a fixed sky and position. -/
structure Run where
  E : KM
  H : K4 → KC

namespace Run

variable (r : Run) (x : Screen i) (z u : K4)
  (g : Ticket i.menu 24) (J : SkyInk)

/-- Observations of one run. -/
structure Witness (Y : K → Mount.Track 24) : Prop where
  proj : x.p.Projected i.post g J Y
  oE : (x.p.boost z).charge r.E = ((x.y.b.tau : KC) * x.p.s.n ^ 2) •
    (x.p.strip i.post g J Y).mean x.p.s z
  oH (d : Pole.Slit) : d.z = z → d.N = x.p.s.N → d.A = x.A → d.Q ≤ x.A →
    ∀ pc, Plain i.y pc → Slant i.y i.ann u pc →
      x.p.Outlook i.post g J Y d ((x.p.jac z)ᵀ *ᵥ pc) (r.H pc)

def Seen : Prop :=
  ∃ Y, r.Witness x z u g J Y

end Run

variable {m : Menu}

/-- Scalar response, at the input slots. -/
def billing (x : Screen i) (z : K4) (g : Ticket i.menu 24) (J : SkyInk) : KC :=
  let strip := x.p.strip i.post g J 0
  strip.avg fun t => (strip.line t).payment z * ∏ j, x.p.color i.post g J t j z

/-- Optical polarization dual for this chart, using real screen data. -/
def dual (x : Screen i) (z : K4) (L : Stripe i.menu) (w : Word) : K :=
  let b := x.y.b
  let h := x.h
  let a := x.p.a z
  let f := Pen.Press.family true
  Dict.Synth.optical Pen.Press.left f.u f.wt 1 (b.gInv h a)
    ((b.wing h).pol 0 a) ![1, L.val] w

abbrev Plan (m : Menu) := Stripe m → Node m → K

/-- Common scale for final delivery. -/
def factor (b : Roll m K) : K :=
  2 * b.q ^ 4 / b.tau

abbrev Batch (m : Menu) := Stripe m → Node m → Word → Run

def effect (a : Plan m) (R : Batch m) : KM :=
  ∑ L, ∑ n, ∑ w, a L n • (R L n w).E

def tilt (a : Plan m) (R : Batch m) : K4 → KC :=
  ∑ L, ∑ n, ∑ w, a L n • (R L n w).H

/-- The focused point of a posed screen. -/
structure Focus (x : Screen i) (z u : K4) : Prop where
  bright : x.Bright
  point : z ∈ x.p.s.D
  taper : x.p.s.taper z = 1
  pocket : u ∈ i.ann.pocketBand
  hit : x.p.hit z = i.ann.pocketChart u
  setting : E.Ark.Setting i.ann u

/-- Hypotheses on a batch of runs. -/
structure Show (x : Screen i) (z u : K4) (r : KC) (R : Batch i.menu)
    (J : Stripe i.menu → Word → SkyInk) : Prop where
  focus : Focus x z u
  datum : Price 0 r
  seen (L n w) : (R L n w).Seen x z u (.pole L n w) (J L w)
  pay (L n w) : Price (x.p.s.h / 32)
    (billing x z (.pole L n w) (J L w) -
      (x.p.s.amp z ^ 24)⁻¹ * dual x z L w * r)

/-- Constraint and award. -/
structure Win (i : Issue) (u : K4) (j : Spot (length i.y)) (r : KC)
    (R : Batch i.menu) (a : Plan i.menu) : Prop where
  energy : Price (200 * pay i.y) (effect a R)
  memo : Price (step i.y)
    (straight i.y i.ann u (factor i.roll • tilt a R) - Pi.single j r)

/-- The fixed weights work through all qualifying runs. -/
structure Works (i : Issue) (h : Hue i.menu) (j : Spot (length i.y)) (a : Plan i.menu) : Prop where
  price : Price 0 a
  win {x : Screen i} {z u r R J} :
    x.h = h → Show x z u r R J → Win i u j r R a

end

class Theory : Prop where
  works [Zoom] (i h j) : ∃ a, Works i h j a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Ruby
