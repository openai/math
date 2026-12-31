module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through.View
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Pattern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlStageFlame

/-!
# The local approximation as a window in a chamber

We use magnified coordinates (zoom units) in the through-focus packet,
at local phase scale `K⁻¹`. Here we report to the chamber as a
`Pattern`, using the fiber return map. Its independent variables are
in chamber coordinates, values `U`, `V`, `A`, trace in the exterior fiber;
the trace takes vertex time and outward spatial direction in vertex coordinates.

See `Forward.Pattern`. `Windows` is about a chamber pattern that agrees
with this window on a diamond.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Stab.Laser
open Stab.Laser.GlobalK hiding Slot Receipt Exchange Delivery Mediates
open Stab.Laser.Ray Stab.Laser.Polar Stab.Laser.Polar.Shop Stab.Laser.Polar.Reef Stab.Laser.Focus Forward
open EAlg WJ Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Taking two samples of the wave is enough. -/
lemma wavelet_music {ι : Type} [Fintype ι] {f : ℝ → ι → ℝ} (h : Musical 1 1 f) (θ : ℝ) :
    wavelet (f 0, f (Real.pi / 2)) θ = f θ := by
  have hc t : carrier 1 (harmon 1 f) t = f t := by
    simpa only [show Finset.Ioc (0 : ℤ) (1 : ℕ) = {1} from rfl, Finset.sum_singleton]
      using h.trig.sum_carrier h.mean t
  rw [← hc θ, ← hc 0, ← hc (Real.pi / 2)]
  ext i
  simp [wavelet, carrier, oscK, Complex.exp_re, Complex.exp_im]
  ring

namespace Ports

local notation "JTy" => X → Mat 10 10
local notation "Pixel" => Ten ℝ × Ten ℝ

def shots (J : Mat 10 10) (f : ℝ → Ten ℝ) : Pixel :=
  (J *ᵥ f 0, J *ᵥ f (Real.pi / 2))

def flip (p : SkyPt) : SkyPt :=
  (p.1, -p.2)

def spine (t : ℝ) : X := tx t 0

/-- Incoming leading coefficient on the vertex worldline; second argument
is the outward spatial direction. -/
def outline (q : Inlet) (l : Lamp) (d : Games.Gain) (J : JTy) (p : SkyPt) : Pixel :=
  shots (J (spine p.1)) (fun θ => film .back (l.flame q d) (flip p, θ))

def side (j : Bool) : Half := if j then .back else .out

def back (s : Site) (i : UnitID) (x : X) := (s.way.link i x)⁻¹

end Ports

open Ports

def window (s : Site) (d : Games.Gain) (i : UnitID) (u : State) : Pattern :=
  let X := s.way.zoom i
  let c := (s.inlet i).c
  let L := back s i
  let a := s.K ^ (-1 / 4 : ℝ)
  { U := fun p => L (X p.1) *ᵥ (c.cam a u p.2 (X p.1) - c.base (X p.1))
    V := fun y => L (X y) *ᵥ c.slow u (X y)
    Φ := fun y => c.phase a u (X y)
    A := fun y => shots (L (X y)) (fun θ => s.seed d i (X y, θ))
    φ := fun _ j y => c.branch a u (side j) (X y)
    trace := fun _ => outline (s.inlet i) (s.lamp i) d (L ∘ c.chart) }

/-- The pattern agrees in a diamond. Phase agreement only on apertures. -/
structure Agrees (s : Site) (d : Games.Gain) (i : UnitID) (u : State) (P : Pattern) : Prop where
  U : ∀ y ∈ s.way.diamond i (10 * Way.L), ∀ θ, P.U (y, θ) = (window s d i u).U (y, θ)
  V : ∀ y ∈ s.way.diamond i (10 * Way.L), P.V y = (window s d i u).V y
  A : ∀ y ∈ s.way.diamond i (10 * Way.L), P.A y = (window s d i u).A y
  φ : P.φ i = (window s d i u).φ i
  trace : P.trace i = (window s d i u).trace i
  Φ : ∀ y ∈ s.way.diamond i (10 * Way.L), Aperture s i.origin y →
    P.Φ y = (window s d i u).Φ y

/-!
## View through a window

Interior estimates for publication of a global chamber pattern.
Assume its agreement in the diamond with one through-focus patch,
and local estimates on the state there. Verify its profile
specifications (including the focusing estimates and exterior
requirements wherever applicable), throughout the diamond.
-/

local notation "D₀" => (10 * Way.L)

class Windows : Prop where
  good {w : Theater} (hw : w.Online) {i : Hy UnitID} {b : Bool}
      (hi : Ev (w.site.has i ∧ b = i.origin))
      {d : Hy Games.Gain} (hd : Limited d) {u : Hy State} :
    let p := (w.venue.harbor i).pier
    p.Stamp D₀ 2 u →
    p.Glint D₀ ((w.site.lamp i).castLight (w.site.inlet i) d) u →
    (∀ n : ℕ, p.Focus D₀ n (p.c.error p.a u)) →
    ∀ {P : Hy Pattern}, Ev (Agrees w.site d i u P) →
      (∀ y : Hy (V 4), Ev (y ∈ w.site.way.diamond i D₀) →
        Pattern.Edge w.toLoc b 0 (P.toCanon w.site b).g P y) ∧
      Pattern.Core w.toLoc b 0 (P.toCanon w.site b).g P i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through
