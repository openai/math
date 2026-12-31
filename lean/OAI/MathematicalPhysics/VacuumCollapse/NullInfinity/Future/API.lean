module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Canopy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTrims
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorOptic
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip.API
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Reference.Defs

/-!
# Exterior stability (II.B future): statement

`Stable`, with reference-leg assumption in `Reference.Future`. We also give two intermediate
interfaces at the end (`DeckAPI`, `Realization`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future

set_option autoImplicit false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching

open SmoothBranching.Glue Filter Set Topology MeasureTheory
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

/-!
## Data and gauge conventions for II.B future

Dyadic convention as in `Launch.WideNorm`, through **800** on both
entries; thus the hypothesis is *weaker* than smallness
through orders 1000, 999. Equivalently the fields in each ordinary
Sobolev norm for scale D are

* √D × metric at Dx
* D√D × second form at Dx,

Cartesian components in x, with any equivalent choice of norm (here
square sum over orders of the full-derivative operator norms of the
pair). Use annuli starting at scale 2 plus the core to radius 2.
Cost smallness needed only on the open exterior.
-/

def exterior (r : ℝ) : Set (V 3) := {z | r < rad z}

def Initial (r : ℝ) (d : Data) : Prop :=
  ∀ z ∈ exterior r, ContDiffAt ℝ ∞ d z ∧ d.VacAt z

def ringZone (i : ℕ) : Set (V 3) :=
  {z | rad z ∈ Set.Ioo (if i = 0 then 1/10 else 1/2) 2}

/-- Scaled fields in dyadic Sobolev norms. -/
def weighted (d : Data) (D : ℝ) : Data :=
  √D • d.zoom D

def cost (d : Data) (i : ℕ) : ℝ≥0∞ :=
  ∫⁻ z in ringZone i, WideNorm.energy 800 (weighted d (2 ^ i)) z

/-- Squared exterior norm through order 800. -/
def exteriorSq (d : Data) : ℝ≥0∞ :=
  ∑' i, cost d i

/-! ## Reference solution for the comparison estimates -/

/-- Comparison half-strip, up to the optical label of the edge. -/
def halfStrip (Y : ℝ) : Set (V 4) :=
  {x | sp x ≠ 0 ∧ x 0 ∈ Icc 0 Y ∧ Far.t x ≤ 0}

structure StripMap (L : Reference) (f : V 4 → ℝ) (h : V 4 → Mat 4 4)
    (Y : ℝ) (Δ : OpenPartialHomeomorph (V 4) (V 4)) (U : Set (V 4)) (w : V 4 → ℝ) :
    Prop where
  sub : U ⊆ L.K
  collar {p} : p ∈ L.face → U ∈ 𝓝[L.K] p
  source : U ⊆ Δ.source
  target : halfStrip Y ⊆ Δ.target
  maps : MapsTo Δ U (halfStrip Y)
  inv : MapsTo Δ.symm (halfStrip Y) U
  cd {p} : p ∈ U → ContDiffAt ℝ 500 Δ p
  cd_inv {x} : x ∈ halfStrip Y → ContDiffAt ℝ 500 Δ.symm x
  side {p} : p ∈ U → (f p = 0 ↔ Far.t (Δ p) = 0)
  weight {p} : p ∈ U → ContDiffAt ℝ 500 w p ∧ 0 < w p
  metric {p} : p ∈ U → L.c.g p = (w p)^2 • Coord.pullback Δ h p
  conformal {p} : p ∈ U → L.c.Ω p = w p * Far.y (Δ p)

/-- A far chart on the *given* reference leg, through the edge
label and with a margin for the estimates. -/
structure ReferenceStrip (L : Reference) (f : V 4 → ℝ)
    (h : V 4 → Mat 4 4) (Y T : ℝ) : Prop where
  small : Y ∈ Ioo 0 1
  last : 0 < T
  regular : Far.Ref 500 h Y T
  tail : ∃ r, ∀ x : V 4, r ≤ rad (sp x) → x 0 ∈ Icc 0 Y → h =ᶠ[𝓝 x] Static.h L.m
  chart : ∃ Δ U w, StripMap L f h Y Δ U w

/-!
## Two-chart solution properties for II.B future

First chart runs from the initial surface to the gate; second is
double-null. `Canopy.Ok` includes the transition, defined on an open
collar. Rotations or dilations to compare the solution with another
one are not needed.
-/

def middleFace (c : Canopy) : Set (V 4) :=
  {p | p 0 ∈ Icc 0 1 ∧ c.side p = 0}

structure Charts (r : ℝ) (d : Data) (c : Canopy) : Prop where
  ok : c.Ok 220
  length : c.len = 1
  margin : 0 < c.last
  domain : c.start ⊆ exterior r
  data : EqOn (Coord.sliceData c.m 0) d c.start
  -- The signed middle optical function launches from the edge, negative to exterior.
  start_le (z) : c.side (tx 0 z) ≤ 0 ↔ 1/10 ≤ rad z
  start_lt (z) : c.side (tx 0 z) < 0 ↔ 1/10 < rad z
  radial : Middle.Radial 1 (c.side ∘ tx 0) c.last
  compact : IsCompact (middleFace c)
  optical {p} : p ∈ middleFace c →
    ContDiffAt ℝ 2 c.side p ∧ ∀ᶠ q in 𝓝 p, Bichar.Optical c.m c.side q
  -- Overlap of cut labels at the gate (on a band containing the zero label).
  gate : ∃ δ > 0, ∀ p : V 4, p ∈ c.mid.exit →
    c.side p = Far.t (c.bridge p) ∨ (c.side p < -δ ∧ Far.t (c.bridge p) < -δ)
  strip : ∃ t, c.last < t ∧ Strip.Optical c.G t c.h

/-!
## The outgoing face through the cut (II.B future)
-/

/-- Far null face including cut. Generators fix spatial `ζ` at
`Far.t = 0` and run from gate height to zero; thus `(Y, ζ)`
itself gives product coordinates all the way to the cut. -/
def farFace (c : Canopy) : Set (V 4) :=
  {p | p 0 ∈ Icc 0 c.G ∧ rad (sp p) = 1}

/-- Additional face properties. Together with `Charts`, these
express that the outgoing null face reaches the cut:

* The middle and far face optical functions match as germs; on
  both sides there is positive width.
* Middle face is swept by its null generators: one can follow
  each generator back to the bottom slice and forward to the
  gate within the face. Its section at bottom is exactly the edge.
* The explicit far cylinder lies in the completed region with
  strict margin, is on the zero level, and extends from exactly
  the section reached at the gate. Its straight generators reach
  the cut. Here the coordinate statement about generator directions
  uses the continuous conformal metric (on the interior it's also
  a positive multiple of the physical one). -/
structure Reaches (c : Canopy) : Prop where
  generator {p} : p ∈ middleFace c → ∀ a ∈ Icc (0 : ℝ) 1,
    ∃ γ, Eikonal.Reach c.m c.side a p γ ∧ ∀ t ∈ uIcc a (p 0), γ t ∈ middleFace c
  section_eq : c.bridge '' {p | p ∈ middleFace c ∧ p 0 = 1} =
    {q | q ∈ farFace c ∧ q 0 = c.G}
  match_gate {p} : p ∈ middleFace c → p 0 = 1 →
    c.side =ᶠ[𝓝 p] Far.t ∘ c.bridge
  cylinder : farFace c = {q | q ∈ c.far.D ∧ Far.t q = 0}
  straight {p} : p ∈ farFace c →
    c.farTab.h.OpticAt Far.t p ∧
    ∃ a : ℝ, 0 < a ∧ c.farTab.h.optRay Far.t p = a • (-Pi.single 0 1 : V 4)

/-!
## Exterior stability: statement
-/

/-- Open surface of data actually used. This contains the whole
given closed exterior with an open margin. -/
def initial (c : Canopy) : Set (V 3) := {z | c.side (tx 0 z) < c.last}

/-- A solution from some open-edge cut.

* Smooth vacuum spacetime `P` (ambient model `Y.N`), physical metric
  `Y.g`, with a marked smooth Cauchy surface carrying the given data.
* Middle and far chart patches in the spacetime and its completion `D`;
  they include both sides of the outgoing face (thus genuine continuation).
  Transition across the gate as specified by the canopy.
* Optical labeling (face reaches a cut, parametrized by
  `middleFace` and `farFace`) and estimates of II.B; see
  `Reaches` and `Charts.strip`.
* Conformal completion, round Bondi frame and its bounds.
  `Y.h` with factor `Y.Ω`: these are the spacetime conformal fields.
  In the far patch near null infinity they are precisely the fields
  of the optical estimates.
-/
structure Solution (r : ℝ) (d : Data) (c : Canopy) (Y : Tab)
    (roof : Roof Y) (P D : Set Y.N) : Prop where
  charts : Charts r d c
  reaches : Reaches c
  placed : roof.Placed 220 c

  vacuum : Y.g.Vacuum ∞ P
  surface : IsOpen (initial c)
  smooth : CdOn (flat 3) Y.N ∞ roof.mark (initial c)
  embedding : IsEmbedding ((initial c).domRestrict roof.mark)
  spacelike : ∀ x ∈ initial c, (Y.g.first (flat 3) roof.mark x).PosDef
  marked : EqOn (Y.g.data roof.mark) d (initial c)
  cauchy : Y.g.Cauchy P (roof.mark '' initial c)

  coverage : (roof.inner c).P ∪ (roof.outer c).P ⊆ P
  completed : Far.Completed 220 c.h c.G c.last c.len Y roof.far P D
  frame : (Far.sky c.h c.last c.len Y.Ω roof.far).Frame Y.g Y.h P D

/-- Stability under smooth vacuum perturbations on the exterior
with margin. For any sufficiently small gate height and desired
closeness, get a neighborhood of the data and, for each perturbation
in the neighborhood, a solution including positive (not asserted uniform)
margin. -/
def Stable (L : Reference) (d : Data) (f : V 4 → ℝ) : Prop :=
  ∃ h W T, ReferenceStrip L f h W T ∧
    ∀ᶠ G in 𝓝[>] (0 : ℝ), G < W ∧ ∃ t ≤ T, ∀ δ > 0, ∃ ε : ℝ, 0 < ε ∧
      ∀ r < 1/10, ∀ e, Initial r e → exteriorSq (e - d) ≤ ENNReal.ofReal ε →
        ∃ (c : Canopy) (Y : Tab) (roof : Roof Y), ∃ P D, c.G = G ∧
          Solution r e c Y roof P D ∧ c.last < t ∧ Strip.Close G t h c.h δ

/-!
## Reference middle deck for II.B future

The same deck works for any sufficiently small sequence of exterior perturbations.
-/

open SmoothBranching.Middle SmoothBranching.World

/-- The edge is the radial inversion of this constant-radius section.
This convention matches the aperture notation of `Glue.Trims`. -/
def sectionRadius (_ : V 3) : ℝ := 5 / 32

theorem sectionRadius_bounds (θ) : sectionRadius θ ∈ Ioo rim stop :=
  by norm_num [sectionRadius, rim, stop]

structure DeckGood (B : Base) (m : ℝ) (d : Data) (r : ℝ) : Prop where
  ok : B.Ok 1 1600
  tail : B.StaticTail m
  data : EqOn (Coord.sliceData B.gm 0) d (B.region B.hi)
  domain : B.region B.hi ⊆ exterior r
  opt : B.Opt sectionRadius
  accepts : Strip.AcceptsOptical B

class DeckAPI : Prop where
  refDeck {L : Reference} {d f} (c : L.Future 3900 d f)
      (margin : ∀ x ∈ Reference.exterior, ∀ᶠ y in 𝓝 x, d.VacAt y)
      {r} (hr : r ∈ Ico 0 (1/10)) :
    ∃ h Y T, ReferenceStrip L f h Y T ∧
      ∀ᶠ G in 𝓝[>] (0 : ℝ), G < Y ∧
        ∃ B : Base, B.G = G ∧ DeckGood B L.m d r ∧ B.h = h ∧ B.hi ≤ T

class Realization : Prop where
  solution {r d c} : Charts r d c → Initial r d →
    ∃ (Y : Tab) (roof : Roof Y), ∃ P D, Solution r d c Y roof P D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Future
