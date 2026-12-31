module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Slot

/-!
# Weak placement: virtual seam and regular bands of returns

Input to the weak hinge recurrence (Nj–Nm). All the data here are in
actual chamber coordinates.

A virtual seam identifies rays at time 0 in a metric G with rays in a cut
at the hinge time τ in a *background* g; namely, we fly the rays between
these times using g. The virtual step thus sandwiches a full actual period
between two flights in the background. This is convenient for implementing
a single lens and computing its effect even at zero detuning.

We require legs on a band and a transverse positivity criterion expressed
as local Hessian inequalities. This interface does not require high
derivative control uniformly. We later supplement it with stronger
convergence away from the saddle, and high derivative control only
in *boosted increments* (at the kick scale).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Bichar Filter Set
open scoped ContDiff Topology

/-- Fixed virtual section description. -/
structure VSeam where
  cut : Cut
  τ : ℝ
  p : ℝ
  /-- Region for comparisons. -/
  U : Set (V 4)

namespace VSeam
variable (c : VSeam)

structure Good : Prop where
  op : IsOpen c.U
  echo : ∀ x, (x + tx c.p 0 ∈ c.U) ↔ x ∈ c.U
  cut : c.cut.Global
  coord : ContDiff ℝ ∞ c.cut.coord
  space : ContDiff ℝ ∞ c.cut.space
  pos : 0 < c.p

variable (g G : Met)

/-- Full data virtual to actual. -/
def bwd (e : Phase) : Phase := ray g c.τ e 0
/-- Full data actual to virtual. -/
def fwd (e : Phase) : Phase := ray g 0 e c.τ
def turn (e : Phase) : Phase := c.fwd g (ray G 0 (c.bwd g e) c.p)
def reverse (e : Phase) : Phase := c.fwd g (ray G c.p (c.bwd g e) 0)

/-- Projective turn at virtual seam, in cut coordinates. -/
def hop (d : Hb.Phase) : Hb.Phase := c.cut.chart (c.turn g G (c.cut.ofChart d))

/-- Normalized actual state corresponding to virtual direction. -/
def seam (d : Hb.Phase) : Phase := normed (c.bwd g (c.cut.ofChart d))

/-- Virtual direction corresponding to actual state. -/
def chart (e : Phase) : Hb.Phase := c.cut.chart (c.fwd g e)

structure Turns (e : Phase) : Prop where
  bwd : Through g c.U c.τ e 0
  step : Through G c.U 0 (c.bwd g e) c.p
  fwd : Through g c.U 0 (ray G 0 (c.bwd g e) c.p) c.τ

structure Reverses (e : Phase) : Prop where
  bwd : Through g c.U c.τ e 0
  step : Through G c.U c.p (c.bwd g e) 0
  fwd : Through g c.U 0 (ray G c.p (c.bwd g e) 0) c.τ

structure Hops (d : Hb.Phase) : Prop where
  turns : c.Turns g G (c.cut.ofChart d)
  valid : c.cut.Valid (c.turn g G (c.cut.ofChart d))

end VSeam

namespace Band

/-- Data for weak hinge recurrence. -/
structure Roll where
  g : Met
  /-- Actual metric. -/
  G : Met
  /-- Actual normalized state at time 0 of the bridge. -/
  e : Phase
  /-- Period leg. -/
  L : Hb.Ends → ℝ
  /-- Fixed seam position in cut coordinates. -/
  z : Cut.Pos

instance : Inhabited Roll := ⟨⟨0,0,0,0,0⟩⟩

def Roll.center (r : Roll) : Hb.Ends := (r.z, r.z.2)

def Roll.box (r : Roll) (ρ : ℝ) : Set Hb.Ends := Metric.ball r.center ρ

def Roll.pinned (c : VSeam) (r : Roll) (t : Hb.Cell) : Prop :=
  t.Pinned c.p r.G ∧ t.dir 0 = r.e

/-- The band conditions.

K (taken positive) controls local derivatives and the margin and constants
in the positivity inequality. Output will hold for small positive ρ
(depending on K). The angle tolerance δ can be taken any sufficiently
small positive number (depending on K), independently of ρ. -/
structure OK (K δ ρ : ℝ) (c : VSeam) (r : Roll) : Prop where
  pin : ∃ t, r.pinned c t
  seam : c.seam r.g (Hb.launch r.L r.center) = r.e
  fixed : Hb.land r.L r.center = Hb.launch r.L r.center
  lu : Hb.lu r.L r.center = 1
  angle : ‖(Hb.launch r.L r.center).2‖ ≤ δ
  leg : ∀ z ∈ r.box ρ, Hb.LegAt (c.hop r.g r.G) r.L z
  hops : ∀ z ∈ r.box ρ, c.Hops r.g r.G (Hb.launch r.L z)
  cd : ∀ z ∈ r.box ρ, ContDiffAt ℝ 2 r.L z
  hess : ∀ z ∈ r.box ρ, ‖fderiv ℝ (fderiv ℝ r.L) z‖ ≤ K
  along : ∀ z ∈ r.box ρ,
    fderiv ℝ (fderiv ℝ r.L) z Hb.along Hb.along ≤ -K⁻¹
  positive : ∃ S : V 2 → ℝ, (∀ x, |S x| ≤ K * ‖x‖ ^ 2) ∧
    ∀ z ∈ r.box ρ, ∀ x y : V 2,
      K⁻¹ * (‖x‖ ^ 2 + ‖y‖ ^ 2) + S x - S y ≤
        fderiv ℝ (fderiv ℝ r.L) z ((0,x),y) ((0,x),y)

variable {ι : Type}

structure Tends (l : Filter ι) (ρ : ℝ) (c : VSeam) (R : ι → Roll) (r : Roll) : Prop where
  bg : Lite l (fun i => (R i).g) r.g c.U
  lite : Lite l (fun i => (R i).G) r.G c.U
  leg : TendsCOn 1 l (fun i => (R i).L) r.L (r.box ρ)
  pos : Tendsto (fun i => (R i).z) l (𝓝 r.z)

/-- Stronger hypotheses for the far boost estimate. The bounds are on
derivatives of the Hessian in scaled variables, locally uniformly on
the open band. One can equivalently shrink the band to get global bounds. -/
structure Boost (J : ℕ) (l : Filter ι) (ε : ι → ℝ)
    (ρ : ℝ) (R : ι → Roll) (r : Roll) : Prop where
  pos : ∀ᶠ i in l, 0 < ε i
  small : Tendsto ε l (𝓝 0)
  far : TendsCOn 2 l (fun i => (R i).L) r.L ({z | z.1 ≠ r.z} ∩ r.box ρ)
  cd : ∀ z ∈ r.box ρ, ∀ᶠ x in l ×ˢ 𝓝 z, ContDiffAt ℝ (J + 1 : ℕ) (R x.1).L x.2
  bound : ∀ z ∈ r.box ρ, ∀ j : ℕ, j < J → ∃ C : ℝ, ∀ᶠ x in l ×ˢ 𝓝 z,
    ε x.1 ^ j * ‖iteratedFDeriv ℝ (j + 2) (R x.1).L x.2‖ ≤ C

end Band

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
