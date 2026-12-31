module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ride.DirectSolution
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Ride Packet
open scoped FastPack

variable [Scale]

/-! ## Locality through speed integrals -/

namespace Packet.Agree

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [Frame X] {a : Tile X} [CellCap a] {Z : Set 𝓡}

theorem liftQ {f g : a.Ypk} (h : Agree (Column Z) f g) :
    Agree (Column Z) (liftQ f) (liftQ g) := by
  intro i x hx hz
  rw [liftQ_apply _ _ hx, liftQ_apply _ _ hx]
  exact h i _ hx.1 hz

theorem intQ {f g : a.Qpkt} (h : Agree (Column Z) f g) :
    Agree (Column Z) (intQ f) (intQ g) := by
  intro i x hx hz
  rw [intQ_apply _ _ hx, intQ_apply _ _ hx]
  exact intervalIntegral_congr fun q hq => h i _ ⟨hx, a.qBand.uIcc_dom hq⟩ hz

end Packet.Agree

namespace ElasticDrive

/-!
## A simple population budget

The active lanes of the Engine are compactly supported in narrow
speed bands with two possible central speeds. Here we can afford to
track density perturbations just on the scale of the peak density
in each band (these scales are different).
-/

def majorant (b : Bank) (q : 𝓡) : ℝ :=
  if ‖q - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖ then
    Real.exp (-0.28)
  else if ‖q - 2‖ ≤ ‖D‖ ^ 2 / ‖K‖ ∧ b = .core then
    Real.exp (-0.287)
  else
    0

theorem majorant_nonneg (b q) : 0 ≤ majorant b q := by
  unfold majorant
  split_ifs <;> positivity

theorem majorant_max (b q) : majorant b q ≤ Real.exp (-0.28) := by
  unfold majorant
  split_ifs
  · exact le_rfl
  · exact Real.exp_le_exp.mpr (by norm_num)
  · exact (Real.exp_pos _).le

theorem majorant_le_one (b q) : majorant b q ≤ 1 :=
  (majorant_max b q).trans (Real.exp_le_one_iff.mpr (by norm_num))

/-! ## Drives -/

namespace EquippedProof

/-- An active kit built from a rest sheet, area and pressure deviations
and a population. We will input only freely-moving population data here.
See `Ride.Free` for the algebraic condition (no assertion of motion). -/
def plane (y a p : Ypk) (m : Qpkt) : Kit Qpkt :=
  ((0, 0, m),
   (liftQ y, 0, liftQ a),
   (-gz (liftQ p), -da (liftQ p), 0))

lemma plane_free (y a p m) : Free (plane y a p m) := ⟨rfl, rfl, rfl, rfl⟩

end EquippedProof

variable [Base] [GratingSpectrum]

/-- Input to a single active bank: grating, area and pressure (deviations). -/
abbrev Drive := Skt × Ypk × Ypk

namespace Drive

abbrev gr (x : Drive) := x.1
abbrev dY (x : Drive) := x.2.1
abbrev p (x : Drive) := x.2.2

def injection (x : Drive) (b : Bank) : Qpkt :=
  if b = .core then GratingSpectrum.feed x.gr else 0

/-- The incoming injection (not `State.feed`!) is a free grating, superimposed on a free background. -/
def kit (x : Drive) (b : Bank) : Kit Qpkt :=
  EquippedProof.plane (Base.Yref b) x.dY x.p (Base.m b + x.injection b)

theorem free (x : Drive) (b) : Ride.Free (x.kit b) := EquippedProof.plane_free _ _ _ _

end Drive

structure Drive.Equipped (μ : Bool) (w : Width) (d : Drive) : Prop where
  gr : Grating w d.gr
  gr_real : star d.gr = d.gr
  dY : Packet.Good w d.dY
  p : Packet.Good w d.p
  area : AreaBounds (liftQ d.dY)
  press : PressBounds μ (liftQ d.p)

end ElasticDrive

namespace FastPack
fast_stage ElasticDrive.Drive
end FastPack

namespace ElasticDrive

/-! ## One solve and readout -/

variable [Base] [GratingSpectrum]

abbrev IsReal (f : Qpkt) := star f = f

open Compact in
/-- Report from a bundle. Here we subtract just the free population
(`Base.m`), so the incoming grating is included in these moments. -/
def report (b : Bank) (m u rr : Qpkt) : Mom :=
  (intQ (m - Base.m b),
   intQ (m * u - Base.m b * speed),
   -red (intQ (m * rr)))

/-- A single bank's step. -/
structure Tick where
  μ : Bool
  w : Width
  b : Bank
  drive : Drive
  run : Run Qpkt

namespace Tick
variable (s : Tick)

def kit := s.drive.kit s.b
def u := s.kit.u s.run
def v := s.kit.v s.run
def m := s.kit.m s.run
def rr := s.kit.rr s.run
def raw := -intQ (s.m * s.rr)
def out := report s.b s.m s.u s.rr
def inj := s.drive.injection s.b

structure OK : Prop where
  direct : Direct s.μ s.w
  good : Ride.Good s.μ s.w (majorant s.b) s.kit s.run
  gr : Grating s.w s.drive.gr
  real_inj : star s.inj = s.inj
  kit_real : s.kit.All IsReal
  real : s.run.All IsReal
  free : Compact.travel (Base.m s.b) = 0

end Tick

variable [Solver]

def Drive.tick (d : Drive) (μ : Bool) (w : Width) (b : Bank) : Tick :=
  ⟨μ, w, b, d, solve μ (d.kit b)⟩

/-! ## At a trial state -/

variable [Vacuum]

def State.drive (s : State) (b : Bank) : Drive := (s.gr, s.dY b, s.p b)

def State.kit (s : State) (b : Bank) := (s.drive b).kit b

/-- Solution of a compact particle bundle (change in u, v, m
relative to free motion with possibly a grating). -/
def State.run (s : State) (μ : Bool) (b : Bank) := solve μ (s.kit b)

/-- Angular momentum at unit mass, for the unmasked (narrow) solver. -/
def State.spin (s : State) (b : Bank) := (s.kit b).s (s.run false b)

abbrev State.tick (s : State) (μ : Bool) (w : Width) (b : Bank) :=
  (s.drive b).tick μ w b

/-- New moments. -/
def State.output (s : State) (μ : Bool) : Rows := fun b =>
  let x := s.kit b
  let r := s.run μ b
  report b (x.m r) (x.u r) (x.rr r)

variable [Elastic]

class ActiveLaw : Prop where
  equipped {μ w} {s : State} (h : s.Trial μ w) (b : Bank) :
    (s.drive b).Equipped μ w
  valid {μ w} {d : Drive} (a : Direct μ w) (h : d.Equipped μ w) (b : Bank) :
    (d.tick μ w b).OK
  front {μ w μ' w'} {s s' : State} (h : s.Trial μ w) (h' : s'.Trial μ' w')
      (hm : s.Match HarmonicTransfer.front s') (hg : s.gr = s'.gr) (b : Bank) :
    Linked AtFront AtFront (s.kit b) (s'.kit b) (s.run μ b) (s'.run μ' b)
  pre {μ w μ' w'} {s s' : State} (h : s.Trial μ w) (h' : s'.Trial μ' w')
      (hm : s.Match precore s') (hg : s.gr.part Label.isD = s'.gr.part Label.isD) (b : Bank) :
    Linked Pre PreRest (s.kit b) (s'.kit b) (s.run μ b) (s'.run μ' b)

theorem State.Trial.tick [ActiveLaw] {μ w} {s : State} (h : s.Trial μ w) (b : Bank) :
    (s.tick μ w b).OK :=
  ActiveLaw.valid h.direct (ActiveLaw.equipped h b) b

section
variable [ActiveLaw] {μ : Bool} {w : Width} {s : State}

theorem ActiveLaw.good (h : s.Trial μ w) (b : Bank) :
    Ride.Good μ w (majorant b) (s.kit b) (s.run μ b) :=
  (h.tick b).good

theorem ActiveLaw.real (h : s.Trial μ w) (b : Bank) : (s.run μ b).All IsReal :=
  (h.tick b).real

theorem ActiveLaw.kit_real (h : s.Trial μ w) (b : Bank) : (s.kit b).All IsReal :=
  (h.tick b).kit_real

end

/-! ## Properties of the core solution -/

variable [DirectMap]

/-- For the pure engine with no feed, we have additional regularity
and vanishing outside the scale T. -/
structure State.Regular (s : State) (b : Bank) : Prop where
  dY_rate : (s.dY b).YRate
  p_rate : (s.p b).YRate
  kit_rate : (s.kit b).All Qpkt.YRate
  run_rate : (s.run false b).All Qpkt.YRate
  spin_rate : (s.spin b).YRate
  dY_short : Agree (Column {z | ‖emissionTimescale‖ < ‖z‖}) (s.dY b) 0
  p_short : Agree (Column {z | ‖emissionTimescale‖ < ‖z‖}) (s.p b) 0
  run_short : (s.run false b).All Short

open Filter Topology in
/-- To prove a moment invariant in a nominal solve, prove it at zero,
that it's closed under limits and preserved under one step. -/
def State.Induction (s : State) : Prop :=
  ∀ P : Mom → Prop, P 0 →
    (∀ {f : ℕ → Mom} {a}, Tendsto f atTop (𝓝 a) → (∀ n, P (f n)) → P a) →
    (∀ {x : State}, x.Trial false .narrow → x.feed = 0 →
      (∀ b, P (x.rows b)) → ∀ b, P (x.output false b)) →
    ∀ b, P (s.rows b)

class ActiveCore : Prop where
  output {μ w} {s : State} (h : s.Core μ w) : s.output μ = s.rows
  invariant {s : State} (h : s.Core false .narrow) (hf : s.feed = 0) : s.Induction
  regular {s : State} (h : s.Core false .narrow) (hf : s.feed = 0) (b : Bank) :
    s.Regular b

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
