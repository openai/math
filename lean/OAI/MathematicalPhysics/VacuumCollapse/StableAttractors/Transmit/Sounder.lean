module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Console
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneActual
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutNice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensMatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensLensPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitTarget

/-!
# Sounding the transmission of a trial wire

This file defines the readings used in simultaneous tuning.

A wire is broken into cells. A cell has actual and ideal aperture maps.
**Aperture variables** are deviations from prescribed section centers,
divided by the aperture length L.

* To sound a cell, measure the image of the phase sheet after propagation
  in aperture variables. Sample at the origin, through order J.
* In propagating aperture variables through one leg, take deviations at
  the output from the **actual output at the input center** (not
  from the next leg's prescribed input center).
  Keep track of the pose mismatch separately.
* Record one rotation reading per leg.

We will use this construction both in the uncut geometry (where
the readings feed the tuning problem), and with the low-passed metric
(after tuning).

For estimates, `Scan` works with abstract section cards and single-leg
assumptions, and just one cell. `TestDesk` verifies the assumptions and
assembles the two kinds of estimates we need:

* The readings are close to their ideal counterparts (shutter rate), so
  after accounting for the design these readings are fit for degree
  tuning.
* Stability in the sense of preserving negligible changes, also between
  the two metrics (uncut and low-passed).

For *successful* tuning there is more to say; see `BandChain` and `BandCell`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Ep
open scoped Cache

/-! ## Section labels -/

/-- Label card on a section, changing between ordinary poses and label poses.

Label poses centered at zero; third label phase φ. Label momentum
relative to carrier: p dx = dφ + v dy.
-/
structure Card where
  launch : Pose → Pose
  encode : Pose → Pose

namespace Card

variable (c : Card)

/-- Pose sheet in label coordinates. -/
def send (y : X 3) : Pose := c.launch (horizontal y)

def base : Pose := c.launch 0

/-- Cotangent lift of section coordinates. -/
def lift (labels pos : X 3 → X 3) : Card where
  launch w :=
    let x := pos w.1
    (x, jac labels x 2 + (jac labels x).tp.mv w.2)
  encode z :=
    let y := labels z.1
    (y, (jac pos y).tp.mv (z.2 - jac labels z.1 2))

abbrev LabelFn := X 3 → X 3

def sectionLift (f : LabelFn) (o : X 3) : Card :=
  lift f (Sill.nearestInv f o)

/-- New labels A(y-d). -/
def rebase (A : Mat 3) (d : X 3) : Card where
  launch w := c.launch (align A w + horizontal d)
  encode z := align A.inv (c.encode z - horizontal d)

/-- Quadratic section coordinates: linear part B, last coordinate
has Hessian P (for symmetric P). -/
def quadLabels (B P : Mat 3) (o : X 3) (x : X 3) : X 3 :=
  let u := x - o
  B.mv u + Pi.single 2 ((u ⬝ᵥ P.mv u) / 2)

/-- At an intermediate junction (seam between cells). -/
def atMark (G : Met) (e : Endpt) : Card :=
  sectionLift (quadLabels (e.label G).1 (e.label G).2 e.z.1) e.z.1

end Card

/-- Zoom a map at an input-output pair. -/
def magnify (f : Pose → Pose) (z : Pose) (L : ℝ) : Pose → Pose :=
  fun v => L⁻¹ • (f (z + L • v) - f z)

def Card.enter (c : Card) : ℝ → Pose → Pose := magnify c.launch 0

def Card.exit (c : Card) : ℝ → Pose → Pose := magnify c.encode c.base

/-! ## Aperture maps in a cell -/

/-- A panel of aperture maps through a cell, actual or ideal. -/
structure Panel (n : ℕ) where
  enter : Pose → Pose
  cross : Fin n → Pose → Pose
  exit : Pose → Pose
  A : Mat 3

variable {n : ℕ}

namespace Panel

variable (p : Panel n)

/-- The sheet at an internal cut. -/
def pass (j : Fin (n+1)) (y : X 3) : Pose :=
  route p.cross (p.enter (horizontal y)) j

/-- The sheet at the exit, undoing target matrix A. -/
def sheet (y : X 3) : Pose :=
  align p.A (p.exit (p.pass (Fin.last _) y))

end Panel

def Cell.panel {J : ℕ} (c : Cell J n) (G : Met) : Panel n where
  enter := c.left.enter G
  cross j := (c.leg G j).apOut G J
  exit := c.right.exit G
  A := c.A

/-! ## Scans and readings -/

/-- Data for the gaps and angles.
Two end poses; for each leg the starting mark, ending mark and transport. -/
abbrev Logbook (n : ℕ) :=
  (Pose × Pose) × (Fin n → Endpt × Endpt × Mat 4)

/-- Compare two frames after transporting the first. -/
def excess (X Y T : Mat 4) : Mat 4 :=
  Y.inv.mm (T.mm X)

/-- Transport expressed in the marked frames. -/
def Logbook.spin (b : Logbook n) (G : Met) (j : Fin n) : Mat 4 :=
  excess ((b.2 j).1.frame G) ((b.2 j).2.1.frame G) (b.2 j).2.2

def Logbook.read (b : Logbook n) (G : Met) : Gaps n × Angles n :=
  (gaps b.1.1 b.1.2 (fun j => (b.2 j).1.z) (fun j => (b.2 j).2.1.z),
    fun j => b.spin G j 2 1)

variable [Epoch]

/-- Observing a slot. -/
structure Scan (n : ℕ) where
  cell : Cell txJ n
  epoch : ℤ
  left : Card
  right : Card
  aperture : ℝ
  metric : Met

namespace Scan

variable (s : Scan n)

def leg [Cur] (j : Fin n) : Leg :=
  (s.cell.leg stationI j).shift (mark s.epoch)

def begin (j : Fin n) : Endpt :=
  (s.cell.block.cast j).begin

variable [Cur]

def output (j : Fin n) : Pose :=
  (s.leg j).realOut s.metric (s.leg j).z

/-- Marked endpoint with actual output, still in slot time. -/
def finish (j : Fin n) : Endpt :=
  ((s.cell.block.cast j).right, s.output j)

def par (j : Fin n) : Mat 4 :=
  (s.leg j).realPar s.metric (s.leg j).z

def log : Logbook n :=
  ((s.left.base, s.right.base), fun j => (s.begin j, s.finish j, s.par j))

def panel : Panel n where
  enter := s.left.enter s.aperture
  cross j := (s.leg j).realAp s.metric s.aperture
  exit := s.right.exit s.aperture
  A := s.cell.A

/-- Actual readings on a slot. -/
def read : Readout txJ n :=
  (s.log.read stationI, test txJ s.panel.sheet)

end Scan

/-! ## The reading rig -/

/-- Program together with actual transmission data through the whole wire. -/
structure Rig where
  q : Program
  seam : ℕ → Card
  aperture : ℝ
  metric : Met

def Rig.scan (r : Rig) (i : ℕ) (c : Cell txJ n) : Scan n where
  cell := c
  epoch := i
  left := r.seam i
  right := r.seam (i+1)
  aperture := r.aperture
  metric := r.metric

section

variable [Cur]

def gateCard (p : Port) (s : Sill) : Card :=
  Card.lift (s.labels (optic.label p) (optic.chirp p))
    (s.position (optic.label p) (optic.chirp p))

def startCard (k : Knob) (p : Port) : Card :=
  gateCard p (sillOn k p.gate)

def endCard (k : Knob) (p : Port) : Card :=
  (startCard k (board.dst p)).rebase (shade p) (txOffset p)

def book (k : Knob) (p : Port) (i : ℕ) : Card :=
  if i = 0 then startCard k p
  else if i = (nominal p).count then endCard k p
  else Card.atMark stationI ((nominal p).seam i)

def rig (k : Knob) (g : Met) (p : Port) : Rig where
  q := trial p k.1
  seam := book k p
  aperture := aperture (lensPrice p)
  metric := g

def samples (k : Knob) (g : Met) : Samples :=
  fun p i c => ((rig k g p).scan i c).read

def actual (k : Knob) : Met := ER.tensor (gUNiceOn k)

def measure (k : Knob) (g : Met) : TxKnob :=
  report k.1 (samples k g)

/-- Reading for simultaneous tuning. -/
def sound (k : Knob) : TxKnob :=
  measure k (actual k)

end

/-! ## Slot specifications -/

/-- Range for the aperture. -/
structure Zoom (L : ℋ ℝ) : Prop where
  pos : Ev (0 < L)
  small : H.Bd (-0.79) L
  large : H.Lo (-0.981) L

end

section

open Filter Topology Ep
open scoped Cache

namespace Card

/-- Contact law for actual labels at ordinary scale (centered momentum). -/
def contact (f : Pose → Pose) (z : Pose) : Prop :=
  ∀ v, z.2 ⬝ᵥ v.1 =
    (fderiv ℝ f z v).1 2 + (f z).2 ⬝ᵥ (fderiv ℝ f z v).1

/-- Local inverse contact charts with ordinary bounds on all derivatives.
`encode`: ordinary pose → label pose; `launch`: the reverse direction.
Third label is phase; vertical component *relative* to phase. -/
structure Ok (c : ℋ Card) : Prop where
  launch {w : ℋ Pose} : Cv w 0 → ordinary.Sym ⊤ c.launch w (fun _ => 1) 1
  encode {z : ℋ Pose} : Cv (z - c.base) 0 → ordinary.Sym ⊤ c.encode z (fun _ => 1) 1
  left {w : ℋ Pose} : Cv w 0 → Ev (c.encode (c.launch w) = w)
  right {z : ℋ Pose} : Cv (z - c.base) 0 → Ev (c.launch (c.encode z) = z)
  contact {z : ℋ Pose} : Cv (z - c.base) 0 → Ev (Card.contact c.encode z)

/-- Negligible chart differences. (Only one direction is needed as input.) -/
def Similar (c c' : ℋ Card) : Prop :=
  ∀ ⦃w : ℋ Pose⦄, Cv w 0 → K.Negl (c.launch w - c'.launch w)

/-- Card models an ideal marked section. -/
structure Pinned [Epoch] (c : ℋ Card) (e : ℋ Endpt) : Prop extends Ok c where
  base : H.Bd (-0.2) (c.base - e.z)
  derivative : H.Bd (-0.2) (fderiv ℝ c.encode c.base - e.exit stationI)

end Card

variable [Epoch] {n : ℕ}

namespace Scan

/-- Controlled scan. Contains both the ideal limit and the
single-leg realization bounds, but does not assume tuning. -/
structure Good (s : ℋ (Scan n)) (c₀ : Cell txJ n) : Prop where
  cv : Cv s.cell c₀
  limit : c₀.Ideal flatI district maxSpan
  anchored : Ev (Anchored s.cell.A)
  left : Card.Pinned s.left s.cell.left
  right : Card.Pinned s.right s.cell.right
  zoom : Zoom s.aperture
  mimic (j) : Leg.Mimic (s.leg j) s.metric stationI s.aperture

/-- Comparing two scans across small changes (also used at fixed knobs
when moving from uncut to low-pass metric). -/
structure Similar (s t : ℋ (Scan n)) : Prop where
  scale : Ev (s.aperture = t.aperture)
  brief : Ev (s.cell.1 = t.cell.1)
  close : K.Negl (s.cell - t.cell)
  left : Card.Similar s.left t.left
  right : Card.Similar s.right t.right
  moves (j : Fin n) : Leg.Indistinguishable (s.leg j) (t.leg j) s.metric t.metric s.aperture

/-- Successful tuning in a slot. -/
structure Tuned (s : ℋ (Scan n)) (c₀ : Cell txJ n) : Prop extends Good s c₀ where
  read : K.Negl s.read

end Scan

open Program

/-! ## The tuned wire -/

/-- Running on tuned scans. -/
structure Rig.Running (r : ℋ Rig) (p : ℋ Port) : Prop where
  safe : Safe r.q p
  zoom : Zoom r.aperture
  localize {i : ℋ ℕ} : Ev (i < r.q.count) →
    ∃ n : ℕ, ∃ c : ℋ (Cell txJ n), ∃ c₀ : Cell txJ n,
      View r.q i c c₀ ∧ Scan.Tuned (r.scan i c) c₀

end

/-! ## Phase rounding -/

open scoped Price

open Ep
variable [Epoch] [Cur]

theorem offset_phase (p : Port) :
    ∃ n : ℤ, K.val * txOffset p 2 = n * (2 * Real.pi) := by
  let y := H.val⁻¹ • (optic.tx p).d
  let r := 2 * Real.pi / K.val
  refine ⟨⌊y 2 / r⌋, ?_⟩
  change K.val * (r * (⌊y 2 / r⌋:ℝ)) = _
  have h : K.val * r = 2 * Real.pi := mul_div_cancel₀ _ K.pos.ne'
  rw [← mul_assoc, h, mul_comm]

theorem offset_error (p : Port) :
    ‖txOffset p - H.val⁻¹ • (optic.tx p).d‖ ≤ 2 * Real.pi / K.val := by
  let y := H.val⁻¹ • (optic.tx p).d
  let r := 2 * Real.pi / K.val
  have hr : 0 < r := div_pos (by positivity) K.pos
  refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases i
  · change |y 0 - y 0| ≤ r; simpa using hr.le
  · change |y 1 - y 1| ≤ r; simpa using hr.le
  · change |r * (⌊y 2 / r⌋:ℝ) - y 2| ≤ r
    price only [hr]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
