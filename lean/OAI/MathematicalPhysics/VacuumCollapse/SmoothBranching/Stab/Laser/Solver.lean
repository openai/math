module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Param
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.TakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Codec.X

/-!
# Seam control for laser correction

* `Duel`: No appreciable approximate dual obstruction. At some twists
  a box of controls is allowed; at others we must have no such obstruction
  even with no control.
* `Chord`: one internal linear bucket of controls big enough to test this
  condition, parametrized on a Hilbert space.
* `Loaded`: actual resolution of the linearized problem with page control.
  This is before locking the expanding chamber and marks; we include here
  only detuning outputs as additional rows.

See in particular Hm3.1,Hm4.1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Ultra EAlg
open scoped FastInstances Weyl.Fast

variable {θ : Turf}

/-- Allowable controls. -/
structure Wide (R : ℝ) (p : Hy (Cx Page)) : Prop where
  box : Ev (∀ w, Function.support (p w) ⊆ Page.box R)
  page (k : ℕ) : p ≲g[pulse.poly, (Page.gauge k).cx] 1

/-- Test-level high smoothness for seam data. -/
def gallery (θ : Turf) : ℝ := θ.S + 5000

/-- Dual test at a twist. The `pin` condition asks for the stronger
version **without** available controls. -/
def Duel [Tracks] (t : Hy (Take θ)) (R : ℝ) (z : Hy ℂ) (pin : Prop) : Prop :=
  ∀ ℓ : Hy (Cx (State θ) →ₗ[ℝ] ℝ),
  (∀ x : Hy (Cx (State θ)), x ≲g[pulse.poly, (stGauge θ θ.mid).cx] 1 →
    ℓ x ≲[pulse.poly] 1) →
  (∀ x : Hy (Cx (State θ)), x ≲g[pulse.poly, (stGauge θ θ.high).cx] 1 →
    ℓ (z • x - Cx.map t.A x) ≺[pulse.poly] 1) →
  (¬pin → ∀ p : Hy (Cx Page), Wide R p →
    ℓ (Cx.map t.kick (Drive.wind z (Cx.map (Page.long θ).toLinearMap p))) ≺[pulse.poly] 1) →
  ∀ x : Hy (Cx (State θ)), x ≲g[pulse.poly, (stGauge θ (gallery θ)).cx] 1 →
    ℓ x ≺[pulse.poly] 1

/-- Router for page corrections. -/
abbrev Cord := Codec.X →ₗ[ℝ] Page

/-- Order to control page primitives. -/
def fret (θ : Turf) : ℕ := θ.μ + θ.S ^ 200

structure Chord (θ : Turf) (R : ℝ) (k : Hy Cord) : Prop where
  box : Ev (∀ x, Function.support (k x) ⊆ Page.box (R+1))
  cost (x : Hy Codec.X) (hx : ‖x‖ ≲[pulse.poly] 1) :
    k x ≲g[pulse.poly, Page.gauge (fret θ)] 1
  approx (p : Hy Page) (hp : Ev (Function.support p ⊆ Page.box R))
      (hb : ∀ m, p ≲g[pulse.poly, Page.gauge m] 1) :
    ∃ x : Hy Codec.X, ‖x‖ ≲[pulse.poly] 1 ∧
      p - k x ≺₀g[pulse.poly, Page.gauge (fret θ)] 1

class ChordAPI : Prop where
  exists_chord (θ : Turf) (R : ℝ) (hR : 0 < R) : ∃ k, Chord θ R k

export ChordAPI (exists_chord)

/-- Solvability with a controller at detuning output constrained. -/
def Loaded [Tracks] (t : Hy (Take θ)) (r : Gear.Rack) (k : Hy Cord) : Prop :=
  ∀ (f : Hy (Ground (Ten ℝ))) (a : Hy Frame.Rates),
  Ev (Function.Periodic f t.P) →
  f ≲g[pulse.poly, Ground.WS (θ.S + 499) 0 univ] 1 →
  f ≲g[pulse.poly, Ground.Iso (θ.S * 98 / 100) univ] 1 →
  ‖a‖ ≲[pulse.poly] 1 →
  ∃ (x : Hy Codec.X) (s : Hy (Song θ)),
    ‖x‖ ≲[pulse.poly] 1 ∧ t.slice 0 s ≲g[pulse.poly, stGauge θ (θ.S + 499)] 1 ∧
    Ev (t.Plays s ∧ Song.shift t.P 1 s = s ∧
      s.drive = Drive.mk f (fun _ => Page.long θ (k x)) a ∧
      t.dtune r s.body.u = 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser
