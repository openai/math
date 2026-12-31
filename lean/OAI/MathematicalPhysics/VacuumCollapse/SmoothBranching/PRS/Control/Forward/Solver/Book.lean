module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll.Channel

/-!
# Solver interface

We pay for the high-pass chamber forces using a coefficient table,
two spectral exclusion certificates and single-packet diffraction.

See [PRS] III.G2–4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Solver

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra WJ
open Stab Stab.Laser Stab.Laser.Focus Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open EAlg Roll

namespace Angular

variable {I : Type}

/-- Radar chart data. -/
structure Frame (c : Channel I) (χ κ : Hy (X → X)) (x : Hy X) : Prop where
  germ : Ev (χ (κ x) = x ∧ κ ∘ χ =ᶠ[𝓝 (κ x)] id ∧
    ContDiffAt ℝ 2 χ (κ x) ∧ ContDiffAt ℝ 1 κ x)
  size : rr c.W.K (κ x) ≐[c.W.sub] c.R x
  raw : ‖grad χ (κ x)‖ ≲[c.W.sub] 1
  back : ‖grad κ x‖ ≲[c.W.sub] 1
  second : ‖hess χ (κ x)‖ ≲[c.W.sub] 1 / c.R x

end Angular

abbrev Op := Hy (X → LC SymIx ℝ)
abbrev Sq := Square SymIx
abbrev Force := Hy (X → Ten ℝ)
abbrev Dual := Hy (X → Ten ℝ × Ten ℝ)

/-- The coefficient table for a fixed chamber, and metadata for diffraction. -/
structure Book where
  w : Theater
  b : Bool
  pattern : Hy Pattern
  radar : Hy (UnitID → Radar)
  rim : Hy ℝ
  P : Op
  Q : Op
  Q₀ : Op
  /-- Even table. -/
  E : Op
  /-- Odd table. -/
  H : Op
  bend : Hy (X → Fin 4 → Sq)
  song : Hy (X → Sq)
  /-- Packet-wise pieces of the odd potential. -/
  issue : Hy (UnitID → X → Sq)
  packets : Hy (Finset UnitID)

namespace Book
variable (B : Book)

abbrev c : Roll.Channel SymIx where
  W := B.w.scale
  T := B.w.site.period
  r := B.rim
  R := B.w.site.radius B.b
  P := B.P
  Q := B.Q
  Q₀ := B.Q₀

abbrev W := B.w.scale
abbrev a : Hy ℝ := B.W.a
abbrev K : Hy ℝ := B.W.K
abbrev p : Hy (X → ℝ) := fun x => (B.K * B.c.R x)⁻¹
abbrev Chamber (x : Hy X) := Ev (radius x ≤ B.rim)
abbrev G : Op := reference B.w.site B.b B.pattern

def tax : Hy (X → Sq) := fun x => (B.a * B.K) • (B.E x + B.H x).c
def toll : Hy (X → Sq) := B.tax - flux B.bend

/-- Coefficient estimates at one point in the chamber.
The two identities are modulo negligible errors; see `LC.resid` for sign convention.
(E.g. modulo negligible coefficients, applying (P-Q) to u gives minus the tax on u
minus the bend on its gradient.) -/
structure Point (x : Hy X) : Prop where
  smE : Ev (ContDiffAt ℝ ∞ B.E x)
  smH : Ev (ContDiffAt ℝ ∞ B.H x)
  smBend : Ev (ContDiffAt ℝ ∞ B.bend x)
  smSong : Ev (ContDiffAt ℝ ∞ B.song x)
  ref : Ev (B.Q₀ x = B.G x)
  principal : Ev ((B.P x).a = (B.Q x).a)
  first : ‖((B.P x).2 - (B.Q x).2) - (B.bend x, B.tax x)‖ ≺[B.W.poly] 1
  second : ‖scaleLC B.K⁻¹ (B.P x - B.G x) -
    (B.a / B.K) • (B.E x + B.H x)‖ ≺[B.W.poly] 1
  even : ‖B.E x‖ ≲[B.W.sub] B.a / B.c.R x
  potential : ‖(B.E x).c‖ ≲[B.W.sub] B.a * (B.p x + B.a^2) / B.c.R x
  odd : ‖B.H x‖ ≲[B.W.sub] 1 / B.c.R x
  bend : ‖B.bend x‖ ≲[B.W.sub] B.a / B.c.R x
  dc : ‖grad B.bend x‖ ≲[B.W.sub] B.a * B.K / B.c.R x
  song : ‖B.toll x - B.song x‖ ≲[B.W.sub] (B.a + B.p x) * (B.a * B.K / B.c.R x)
  sum : Ev (|x 0| ≤ 2 * B.c.T → (B.H x).c = ∑ i ∈ B.packets, B.issue i x)

/-- The even exclusion certificate. There is cancellation against tests after
replaying the source through the slow operator and modulating. -/
structure Echo (f : Force) : Prop where
  poly (x : Hy X) : SmoothJetAt B.W.poly 1 f x
  replay {u v : Force} {φ : Hy (X → ℝ)} {g : Force} {b : Hy (ℤ → ℝ)} : B.c.Replay f u v φ g b →
    B.c.Misses (fun x => B.song x *ᵥ (φ x • v x))

def interact (H : Op) (v : Force) : Force :=
  fun x => (B.a * B.K) • (H x).resid (scaleJ B.K⁻¹ (j2 v x))

def target (i : Hy UnitID) (w : Force) : Force :=
  fun x => (B.a * B.K) • (B.issue i x *ᵥ w x)

/-- Residual for class A: mismatch between packet source and compensation by G,
together with the even-table interaction. -/
def oddSource (i : Hy UnitID) (w v : Force) : Force :=
  B.target i w + wc B.G v + B.interact B.E v

/-! ### Single-packet diffraction -/

section
variable (i : Hy UnitID) (s : Hy ℝ)

/-- Mission of the diffraction theorem. -/
abbrev trip (coeff w : Force) : Travel.Mission where
  th := B.w
  b := B.b
  i := i
  P := B.pattern
  map := B.radar
  s := s
  rim := B.rim
  t0 := -(2 * B.c.T)
  H := B.H
  coeff := coeff
  w := w

-- For referring to geometry independently of source fields

abbrev template := B.trip i s 0 0

abbrev χ : Hy (X → X) := (B.template i 0).χ
abbrev κ : Hy (X → X) := (B.template i 0).κ

/-- Local radar coordinates on the inner patch. -/
structure Tile (x : Hy X) : Prop where
  small : ‖x‖ ≲[B.W.sub] 1
  rad : Ev (radius x ≤ 0.3)
  inner : Ev ((B.template i s).Box (B.κ i x) ∧ radius (B.κ i x) ≤ (B.template i s).seam / 2)
  radar : Angular.Frame B.c (B.χ i) (B.κ i) x

/-- Inner cutoff and exclusion certificates, after diffraction. -/
structure Seal (v : Force) (d : Hy (X → ℝ)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ d ∧ HasCompactSupport d)
  bound (x : Hy X) : d x ≲[B.W.sub] 1
  tile (x : Hy X) : Focus.Active d x → Tile B i s x
  round (x : Hy X) : Focus.Active d x → Ev (∀ j k, rot j k (d ∘ B.χ i) (B.κ i x) = 0)
  cover (x : Hy X) : Focus.Active v x → Ev ((B.template i s).Sheltered x) → Ev (d x = 1)
  past : Ev (d • B.interact B.H v ≠ 0) → Ev (∀ x ∈ tsupport d, -(5 * B.c.T) ≤ x 0)
  echo : Echo B (d • B.interact B.H v)

/-- Certificates for the residuals: odd, and sealed even.
Only needed for the actual fields returned from travel at one packet. -/
structure Proofread (w v : Force) : Prop where
  small (x : Hy X) : Focus.Active v x → ‖x‖ ≲[B.W.sub] 1
  odd : B.c.Misses (B.oddSource i w v)
  sealedWith : ∃ d : Hy (X → ℝ), Seal B i s v d

/-- With a choice of forcing coefficients we can use the diffraction theorem:
we meet its assumptions on the medium and the forcing is close to the desired
packet source; further we have the cancellation certificates at its outputs. -/
structure TravelPlan (coeff : Force) : Prop where
  ticket (w : Force) : (B.trip i s coeff w).Ticket
  play {w : Force} : B.c.Window w 2 → (B.trip i s coeff w).Input →
    (∀ x : Hy X, Chamber B x →
      ‖B.target i w x - (B.trip i s coeff w).forcing x‖ ≲[B.W.sub]
        ‖w x‖ * (B.a * B.K / B.c.R x) * (B.p x + B.a^2)) ∧
    (∀ v : Dual, (B.trip i s coeff w).Output v → Proofread B i s w (Travel.field v))

end

structure Ready : Prop where
  mild : B.c.Mild
  point (x : Hy X) : Chamber B x → Point B x
  few : ↑B.packets.card ≲[B.W.sub] 1
  smooth (i : Hy UnitID) : Ev (i ∈ B.packets) →
    ∀ x : Hy X, Chamber B x → Ev (ContDiffAt ℝ ∞ (B.issue i) x)
  travel (i : Hy UnitID) : Ev (i ∈ B.packets) →
    ∀ s : Hy ℝ, Travel.Fine B.W s → ∃ coeff : Force, TravelPlan B i s coeff

end Book

/-- Any chamber with these coefficient estimates and certificates passes
the rough solver criterion. -/
class API : Prop where
  solve (B : Book) : B.Ready → B.c.Criterion

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Solver
