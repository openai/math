module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Force
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Replay

/-!
# Ring: the output of the prepayment pulse problem

For ADS qpre, iprice. The pulse problem needs to furnish not just
a solution, but a *drive* usable in pricing. In particular this must
have arc regularity in some important families, even though a priori
we do not have such regularity of the solution itself.

Here the forcing is at a screen filling given by the ordinary solver
(`grow`). Its variation will preserve the momentum, so the output
is purely a drive response.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/-- A pulse problem at the width settings for prepayment.

`P` is the plan of the screen solver. `X` refines it, using extended
frequencies and a deeper strip. The output will be admissible at
this second plan.
-/
structure Post [Tidy] [Portal]
    (q : Pilot) (P X : Plan) (σ : Speed) (p : WallTen) (μ : Marks)
    (χ : Signal) (T : ℝ) (f : LabTen) : Prop where
  enabled : Enabled q (c 114) P σ p (some μ) χ
  primary : P.g.u 0 ≠ 0
  center : P.g.q 0 = 0
  scale : Price (-(c 112 : ℝ)) (P.g.u 0)⁻¹
  slim : P.ext = false
  valid : X.Valid (s 486)
  cold : X.heat = none
  refines : X.Refines P
  grid : X.g = P.g
  tray : X.c = P.c
  expand : X.ext = true
  deep (t) : Price (s 450) (K.sin t) → Price (s 480) (X.s.L t)
  high : 2 * (s 930 : ℝ) ≤ T
  force :
    let g₀ := regular P.s σ p
    let g := grow q P.s σ p (some μ) χ
    ∃ G, Era P σ.ν g₀ G ∧ Force P (getQ (centerConn g₀)) q.width σ.ν g G T f

variable [Tidy] [Portal]

/-- Successful drive response. -/
structure Receipt (q : Pilot) (P X : Plan) (σ : Speed) (p : WallTen) (μ : Marks)
    (χ : Signal) (T : ℝ) (f : LabTen) (D : WallTen) : Prop where
  face : X.Face (s 486) D
  signal : SignalW D
  price (θ x) : Price (T - s 841) (D θ x)
  ward : Ward σ p D
  solution :
    let g := grow q P.s σ p (some μ) χ
    ∃ h : LabTen,
      FitH σ gate h ∧
      ReachPose q.width (getQ (centerConn (regular P.s σ p))) σ.ν h ∧
      (∀ θ x, x ∈ shell gate 1 → Price (T - s 841) (h θ x)) ∧
      (∀ θ x, x ∈ shell (buffer q.width 6) 1 → dB σ.ν g h θ x + f θ x = 0) ∧
      dmom σ g h = 0 ∧
      dDrive σ h = D

/-- Drive as a function of the input momentum and force,
agreeing under phase twists and respecting arcs. -/
structure Melodic (q : Pilot) (w : Strip) (σ : Speed) (μ : Marks) (χ : Signal)
    (T : ℝ) (D : WallTen → LabTen → WallTen) : Prop where
  receipt {P X : Plan} {p f} :
    P.s = w → Post q P X σ p μ χ T f →
    Receipt q P X σ p μ χ T f (D p f)
  twist {P X : Plan} {p p' f f'} :
    P.s = w →
    Post q P X σ p μ χ T f →
    Post q P X σ p' μ χ T f' →
    ∀ φ : Phase,
    (∀ θ, p' θ = p (θ + φ)) →
    (∀ θ x, x ∈ shell5 q.width → f' θ x = f (θ + φ) x) →
    ∀ θ, D p' f' θ = D p f (θ + φ)
  arc {P X : Plan} {p : K → WallTen} {f : K → LabTen} :
    P.s = w →
    (∀ z ∈ delta, Post q P X σ (p z) μ χ T (f z)) →
    (∀ θ x, Arc (fun z => p z θ x)) →
    (∀ z ∈ delta, ∀ θ x, Price (s 830) (p z θ x - p 0 θ x)) →
    (∀ θ x, x ∈ shell5 q.width → Arc (fun z => f z θ x)) →
    ∀ θ x, Arc (fun z => D (p z) (f z) θ x)

class RingTheory : Prop where
  send (q : Pilot) (w : Strip) (σ : Speed) (μ : Marks) (χ : Signal) (T : ℝ) :
    ∃ D, Melodic q w σ μ χ T D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
