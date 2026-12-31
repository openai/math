module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.CellData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CodeTune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.OnFiber

/-!
# Reel: setting for a bridge passage

The local geometry in a detuning with a given real slip. Basic vocabulary
for the Hb4 estimates and their use on arbitrary connector passages in
Ch–j and Vd. On the one hand, one has an itinerary through a small box
at every period, with the methods of Hb for the seam-to-seam return. On
the other, one may wish to describe the crossing using two visible cuts,
one for each end (as in Hb4.3). We call such a cut with its labeling a
sash; we require it have peelers, representing its phase exactly in terms
of a small wing on a seam.

Throughout we include the reference geometry. The detuning can go to
zero very slowly; what concerns many of the ray-estimate applications
is that we can identify reference rays of bounded length as limits on
a (fixed) tube, while working with sharp kicked estimates in the
detuned geometry.

We work at the YY level and one scale. In particular a datum changes
alongside other detuning data. "Bounded" means limited at YY. All times
and labels are absolute unless otherwise indicated. The reference
data are standard; for the detuned cell we ask for convergence
`TendsCellAt` without additional parameters (dummy parameter constant).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Hb Bichar Ultra Param
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "ly" => Budget.level YY

def tube (r : ℝ) : Set (V 4) := {x | rad (sp x) < r}

/-- Data for a detuned bridge. -/
structure Reel where
  P : ℝ
  rate : ℝ
  D : ℝ
  N : ℝ
  μ : ℝ
  offset : End → ℝ
  /-- Reference geometry. -/
  ref : Met
  base : Cell
  /-- Detuned geometry. -/
  g : Met
  cell : Cell
  /-- Global extension (agrees up to conformal factor on a disk). -/
  clamp : Met
  deriving Inhabited

namespace Reel
variable (r : Reel)

/-- Absolute label at seam `i` and scalar `a`. -/
def tag (s : End) (i : ℤ) (a : ℝ) : ℝ :=
  r.μ * (r.P * (r.cell.chart.clock s r.D a + i) + r.P * r.offset s)

/-- Label of an address on the indicated wing. -/
def label (s : End) (a : Address) : ℝ :=
  r.tag s a.i a.x.2.1

def event (s : End) (a : Address) : V 4 :=
  a.event r.cell r.P r.g s

def screen (s : End) (a : Address) : Spin.Pair :=
  a.screen r.cell r.P r.g s

/-- Put an address relative to its seam. -/
def reduced (a : Address) : ℝ × Wing :=
  (a.x.1 - a.i * r.P, a.x.2)

def seam (i : ℤ) := i * r.P

end Reel

structure Raw [Scale] (r : Hy Reel) : Prop where
  ok : Scale.Ok
  std_P : Std YY r.P
  pos : Ev (0 < r.P)
  std_rate : Std YY r.rate
  rate : Ev (Λ ≤ r.rate ∧ r.rate ≤ 2 * Λ)
  cost : Ev (1 + 0.1 / Λ ≤ t * r.rate ∧ t * r.rate ≤ 1 + 2 / Λ)
  speed_pos : Ev (0 < r.μ)
  speed : r.μ ≐[ly] 1

  medium (o : Hy ℝ) : Medium o r.clamp
  regular : Ev (∀ x ∈ tube 0.1327, Bichar.Regular r.g x)
  periodic : Ev (Function.Periodic r.g (tx r.P 0))
  conformal : Ev (∀ x ∈ tube 0.1327, ∃ c : ℝ, 0 < c ∧ r.clamp x = c • r.g x)
  same : Ev (∀ s e t', Through r.g (tube 0.1327) s e t' →
    ray r.clamp s e t' = ray r.g s e t')

  valid : Ev (r.cell.Valid r.P r.g)
  D : r.D ≺[ly] 1
  opening : Ev (0 < r.D ∧ r.D ≤ r.cell.win.bound)
  detune : Ev (r.cell.chart.d = -(r.D ^ 2))
  exponent : Ev (r.cell.chart.exponent = r.rate * r.P)
  pinch : Ev (Pinched r.rate (ι ^ 2) r.P r.cell.chart.blocks)
  slip : Ev (r.N = Real.pi / r.D + r.offset .unstable - r.offset .stable)
  duration : r.N * r.P - t * L ≲[ly] 1
  offset (s : End) : r.offset s ≲[ly] 1

  std_ref : Std YY r.ref
  std_base : Std YY r.base
  regular_ref : Ev (∀ x ∈ tube 0.1327, Bichar.Regular r.ref x)
  pinned : Ev (r.base.Pinned r.P r.ref)
  through : Ev (Through r.ref (tube 0.128) 0 (r.base.dir 0) r.P)
  pinch_base : Ev (Pinched r.rate (ι ^ 2) r.P r.base.chart.blocks)
  fixed : Ev (r.cell.win = r.base.win ∧ r.cell.face = r.base.face)
  metric : Ev (TendsCOn 12 (onFiber YY) (fun i => (@r i).g) r.ref (tube 0.1327))
  cell : Ev (TendsCellAt 8 (onFiber YY) (fun i (_ : ℝ) => (@r i).cell) (fun _ => r.base) 0)

/-- A face with absolute-label origin. -/
structure Sash where
  face : Face
  val : ℝ
  deriving Inhabited

/-- Desired label at source minus label at destination (local phases)
when absolute labels match through slip. -/
def Sash.delta (x y : Sash) (r : Reel) : ℝ :=
  y.val - x.val - r.μ * r.P * r.N

/-- Representing the sash via an interior wing point. -/
structure Peeler (r : Hy Reel) (s : End) (x : Hy Sash) (a : Hy Address) : Prop where
  sharp : SharpFace x.face
  beyond : Ev (0 < signed s (r.seam a.i - a.x.1))
  gap : r.seam a.i - a.x.1 ≐[ly] 1
  far : a.x.2.1 ≐[ly] 1
  visible : Ev (a.Visible r.cell r.P r.g s)
  center : Ev (r.event s a = x.face.center)
  within : Ev (a.within r.cell r.P r.g s (tube 0.1282))
  limit : ∃ x₀ : Hy (ℝ × Wing), Std YY x₀ ∧
    ‖r.reduced a - x₀‖ ≺[ly] 1 ∧
    Ev ((Address.mk 0 x₀).Visible r.base r.P r.ref s) ∧
    Ev ((Address.mk 0 x₀).within r.base r.P r.ref s (tube 0.1282)) ∧
    ‖x.face.center - tx (r.seam a.i) 0 - (Address.mk 0 x₀).event r.base r.P r.ref s‖ ≺[ly] 1
  reads : ∃ ρ : Hy ℝ, Std YY ρ ∧ Ev (0 < ρ) ∧
    Ev (∀ y, ‖y - a.x‖ ≤ ρ →
      let a' := Address.mk a.i y
      r.label s a' = x.val + x.face.phase (r.event s a') ∧
      sp (grad x.face.phase (r.event s a')) = r.μ • a'.momentum r.cell r.P r.g s r.D)
  optical : ∃ ρ : Hy ℝ, Std YY ρ ∧ Ev (0 < ρ) ∧
    Ev (∀ z, ‖z - x.face.center‖ ≤ ρ → Optical r.clamp x.face.phase z)

/-- Peelers with arbitrarily small wing points. -/
def Peels (r : Hy Reel) (s : End) (x : Hy Sash) : Prop :=
  ∀ ε : Hy ℝ, Std YY ε → Ev (0 < ε) →
    ∃ a : Hy Address, Peeler r s x a ∧ Ev (‖a.x.2‖ ≤ ε)

lemma Peels.sharp {r : Hy Reel} {s : End} {x : Hy Sash}
    (h : Peels r s x) : SharpFace x.face := by
  obtain ⟨_, ha, -⟩ := h 1 (.const _) (.of_forall zero_lt_one)
  exact ha.sharp

/-- A pair of sashes set for a full crossing. -/
structure Cross (r : Hy Reel) (x y : Hy Sash) : Prop where
  left : Peels r .stable x
  right : Peels r .unstable y
  delta : x.delta y r ≺[ly] 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
