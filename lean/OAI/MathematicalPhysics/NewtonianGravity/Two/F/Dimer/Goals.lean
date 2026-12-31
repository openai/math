module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene.Tack

/-!
# Compact return and tail goals

Two parts of the return proof, specified using the direct steps.

* `CompactSpec`: compact return, spatial, section moved to an epoch cut.
  Supplies the initial pieces for physical disk access.
* `TailSpec`: last phase law for completing such passages.
-/

@[expose] public section
noncomputable section

/-!
## Compact dimer implementation interface

Here the task is to arrange the spatial tube and actual return section on a cut in
the short wind, giving the token for §D. Inputs include formulas already established
for the dimer map on compacta, and the normal modulation service.

The output so far omits access to a crossing; however it gives the initial pieces of
the access passages (`funded`): from a token target to the dock after the wind, or
from the dock before the wind to a target.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

open Ul Triple Final Filter
open scoped Gauge Pair Topology
local notation "std" => Ul.std

/-- Fee direction: from token-side state to dock (after winding if the shore is past).
In reverse mode, the actual passage goes from the **reversed** dock to token state. -/
def Receipt (T : Setup) (u : ℝ) (r : Bool) (x : RPt 3)
    (a : Side) (y : Dock) (δ : Pair) : Prop :=
  if r then Fare T (moor T u a.flip (backDock y)) x δ else Fare T x (moor T u a y) δ

def rateC (low : ℕ) : ℚ := 100000 * (low + 1)

def rate (low : ℕ) : D.Rate := ⟨hRate, 40, rateC low, low⟩

structure Plate where
  w : D.Impl
  c : EpochCut

namespace Plate

abbrev t (p : Plate) := p.w.token

def target (b : Bool) (p : Plate) := pcUp ∘ p.t.target b

def here (T : Setup) (b : Bool) (u : ℝ) (p : Plate) (x : PC 2) :=
  p.c.station (T.param u, target b p x)

/-- A token and physical section realizing compact return (not yet crossing). -/
structure Valid (T : Setup) (q : D.Job) (low : ℕ) (K θ u : ℝ) (p : Plate) : Prop where
  witness : p.w.Witness q (rate low) K θ
  section_at : ∀ x ∈ p.t.cut, p.c.At (T.param u, x)
  step : FlowsAlong (𝓝ˢ p.t.src) (fun _ => T.m) (fun _ => T.h)
    (fun x => p.c.station (T.param u, x))
    (fun x => p.c.station (T.param u, p.t.step x))
  target_mem (b : Bool) : Set.MapsTo (target b p) q.model.box p.t.cut

end Plate

namespace Scene

variable [World] (S : Scene)

@[ultra] def receipts (b : Bool) (x : Ul (RPt 3)) (a : Side) (y : Ul Dock)
    (δ : Ul Pair) : Prop :=
  std (fun u x => Receipt S.T u b x a) S.t.u x y δ

def start (q : D.Job) (b : Bool) (x : PC 2) : State :=
  let y := S.e (q.model.target b x)
  if b then turn y else y

/-- Dock after winding, launching from a planar dimer state. -/
def castOff (q : Bool) (x : Ul State) : Ul Dock :=
  (S.launch q).f (pair x 0)

/-- Planar part of `tack`; `false` to start with the weak edge only. -/
def run (q : Bool) (x : Ul State) : Ul State :=
  ((S.tack q).f (pair x 0)).fst

/-- Compact-at-plane conclusions from the dimer computations. -/
structure OnBoard : Prop where
  runs {x} : un x ≼⟦⊥⟧ 1 → (S.tack true).Runs (pair x 0) (pair (S.run true x) 0)
  matrix {x} : un x ≼⟦⊥⟧ 1 → S.HasMatrix (pack (S.tack true).f) x
  estimate {x} : un x ≼⟦⊥⟧ 1 →
    un (S.run true x - std (weak S.m S.b ∘ strong) x) ≼⟦S.g⟧ S.s 0.01
  pier {x} : un x ≼⟦⊥⟧ 1 →
    un (S.gate true (pair x 0) - S.c.dst S.c.point) ≺⟦S.g⟧ 1

structure Funded (q : D.Job) (low : ℕ) (K : Ul ℝ) (p : Ul Plate) : Prop where
  valid : std (Plate.Valid S.T q low) K S.θ S.t.u p
  funded (b : Bool) : ∃ fee, ∀ x ∈ std q.model.box,
    S.receipts b (std (Plate.here S.T b) S.t.u p x) .past
      (S.castOff (!b) (std (S.start q b) x)) (fee x) ∧ Cts fee x

/-- Scene for a given job and scale in the normalized setup. -/
structure Prepared (q : D.Job) (K : Ul ℝ) : Prop extends S.Valid where
  ok : q.Ok
  m : q.model.m = S.m
  b : q.model.b = S.b
  height : S.s = Gauge.Scale.ofHeight K
  mass : S.T.m.total = 1
  energy : S.T.h = -1 / 2
  para : S.T.main.IsPara

end Scene

def CompactSpec : Prop :=
  EpochAPI → DeckSpec → CoatSpec →
    ∀ [World] (S : Scene) (q : D.Job) (K : Ul ℝ), S.Prepared q K → S.OnBoard →
      ∀ low, ∃ p, S.Funded q low K p

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

/-!
## Tail of the escape arc: interface

After reaching height on the last exponential scale, we leave dimer coordinates
and take the last three short edges, then restore the half-links and follow up
to the last long wind, whose phase varies largely.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

open Ul
open scoped Gauge Pair

/-- Final cone height scale [−4.31]. -/
abbrev peak : ℚ := 4.31

/-- Exponent of the final phase amplitude. -/
abbrev peakPhase : ℚ := -0.096375

namespace Scene

variable [World] (S : Scene)

def topRatio (z : Ul State) := S.s peak * (-8 * z.snd.fst)

/-- Inner box reached after final dimer step in the cone. -/
structure Summit (z : Ul State) : Prop where
  ratio : S.topRatio z ≍⟦S.g⟧ 1
  Z : z.fst.fst ≼⟦S.g⟧ S.s (-peak / 2)
  P : z.fst.snd ≼⟦S.g⟧ S.s (-peak)
  Q : z.snd.snd ≼⟦S.g⟧ S.s (-peak / 2)

/-- Destination pre-wind; zero normal, center tending to zero, phase sweeping. -/
structure Lookout (amp : Ul ℝ) (z : Ul State) (y : Ul Dock) : Prop where
  normal : y.fst.snd = 0
  small : un y.fst ≺⟦⊥⟧ 1
  fits : S.Fits S.long y.snd.fst
  sweep : ((S.gust S.long).f y).snd.snd - amp * S.topRatio z ^ (12:ℕ)
      ≼⟦S.g⟧ amp * S.s 0.001

def TailResult : Prop :=
  ∃ (amp : Ul ℝ) (a : Excursion) (c : ℚ),
    amp ≍⟦S.g⟧ S.s peakPhase ∧ S.Checked a c ∧
    ∀ z, S.Summit z → ∃ y, a.Runs ((S.launch true).f (pair z 0)) y ∧ S.Lookout amp z y

end Scene

def TailSpec : Prop :=
  ∀ [World] (S : Scene), S.Valid → S.TailResult

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
