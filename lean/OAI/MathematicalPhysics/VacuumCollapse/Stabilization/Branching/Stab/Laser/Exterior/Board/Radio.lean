module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWeylRotate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabCuspRoll
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

/-!
# Incoming radio profiles

The phase and amplitude limits for feeding the oscillatory tape.
`Hears` is a tail criterion on fundamental rays, after pullback (both fields
are read in the reference chart). `HearsPair` is the same criterion for the
variation; one feeds variations of the pullbacks, thus incorporating chart
motions. Here only the phase limit can vary, not the amplitude limit,
and we may in addition freeze it to handle pinning.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Laser.Next
open scoped Real Matrix

variable {θ : Turf} (B : Board θ)

abbrev Limits := Fin B.count → Label → ℝ
abbrev Airwaves := Fin B.count → Label × ℝ → V 2

/-- Fast-angle derivative of the signal. -/
def theta (P : B.Airwaves) : B.Airwaves :=
  fun i x => fderiv ℝ (P i) x (0, 1)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Radio phase regularity (also used for variations). -/
structure Frequency (U : Set X) (ψ : Hy (X → B.Limits)) : Prop where
  cd : Ev (∀ p ∈ U, ∀ i l, B.fleet.size l < 5 →
    ContDiffAt ℝ ∞ (fun v : X × Label => ψ v.1 i v.2) (p, l))
  jet (p : Hy X) : Ev (p ∈ U) → ∀ i : Fin B.count, ∀ l : Hy Label,
    Ev (B.fleet.size l < 5) →
    AllJetAt B.ω.sub 1 (fun v : X × Label => ψ v.1 i v.2) (p, l)

structure Radio (U : Set X) (ψ : Hy (X → B.Limits)) (P : Hy (X → B.Airwaves)) : Prop where
  frequency : B.Frequency U ψ
  pitch (p : Hy X) : Ev (p ∈ U) → ∀ i : Fin B.count, ∀ l : Hy Label,
    Ev (B.fleet.size l < 5) →
    ‖fderiv ℝ (ψ p i) l - fderiv ℝ Prod.fst l‖ ≺ 1
  cd : Ev (∀ p ∈ U, ∀ i l, B.fleet.size l < 5 → ∀ t,
    ContDiffAt ℝ ∞ (fun v : X × Label × ℝ => P v.1 i v.2) (p, l, t))
  jet (p : Hy X) : Ev (p ∈ U) → ∀ i : Fin B.count, ∀ l : Hy Label,
    Ev (B.fleet.size l < 5) → ∀ t : Hy ℝ,
    AllJetAt B.ω.sub 1 (fun v : X × Label × ℝ => P v.1 i v.2) (p, l, t)
  circular : Ev (∀ p ∈ U, ∀ i l, B.fleet.size l < 5 →
    Function.Periodic (fun t => P p i (l, t)) (2 * π) ∧
    circleMean (fun t => P p i (l, t)) = 0)
  localize : Ev (∀ p ∈ U, ∀ i l, B.fleet.size l < 5 → 1 ≤ B.fleet.size l →
    ∀ t, P p i (l, t) = 0)

/-- Past tail test points. `x` is in the reference exterior. -/
structure Tuning (i : Fin B.count) (l : Hy Label) (x : Hy Sp) : Prop where
  exterior : Ev (x ∈ B.E)
  lane : Ev (B.fleet.On i .back l x)
  size : Ev (B.fleet.size l < 5)
  tiny : B.S.r.d 0 (x 0) ≺[B.ω.poly] 1

/-- Leading injected amplitude at time `t`. -/
def send (J : ℝ → Matrix SymIx (Fin 2) ℝ) (t : ℝ) (u : V 2) : Ten ℝ :=
  J t *ᵥ (B.S.r.msg t *ᵥ u)

/-- Hear the radio on incoming fundamental rays. -/
structure Hears (ψ : Hy B.Limits) (P : Hy B.Airwaves) (φ : Hy Scalar) (a : Hy Carrier)
    (J : Hy (ℝ → Matrix SymIx (Fin 2) ℝ)) : Prop where
  phase {i : Fin B.count} {l : Hy Label} {x : Hy Sp} : B.Tuning i l x →
    φ x - ψ i l ≲[B.ω.poly] B.S.r.d 0 (x 0) ^ (0.17 * θ.α)
  amp {i : Fin B.count} {l : Hy Label} {x : Hy Sp} : B.Tuning i l x → ∀ t : Hy ℝ,
    ‖a (x, t) - B.send J (x 0) (P i (l, t))‖ ≲[B.ω.poly]
      B.S.r.d 0 (x 0) ^ (B.S.r.m + 0.17 * θ.α)
  angle {i : Fin B.count} {l : Hy Label} {x : Hy Sp} : B.Tuning i l x → ∀ t : Hy ℝ,
    ‖dTheta a (x, t) - B.send J (x 0) (B.theta P i (l, t))‖ ≲[B.ω.poly]
      B.S.r.d 0 (x 0) ^ (B.S.r.m + 0.17 * θ.α)

/-- Same test for either component of a twisted variation, using the convention
that the amplitude limit does not vary. -/
structure HearsPair (z : Hy ℂ) (dψ : Hy B.Limits) (P : Hy B.Airwaves) (dφ : Hy Scalar)
    (da : Hy Carrier) (dJ : Hy (ℝ → Matrix SymIx (Fin 2) ℝ)) : Prop where
  phase {i : Fin B.count} {l : Hy Label} {x : Hy Sp} : B.Tuning i l x →
    dφ x - dψ i l ≲[B.ω.poly] B.fee z x * B.S.r.d 0 (x 0) ^ (0.17 * θ.α)
  amp {i : Fin B.count} {l : Hy Label} {x : Hy Sp} : B.Tuning i l x → ∀ t : Hy ℝ,
    ‖da (x, t) - B.send dJ (x 0) (P i (l, t))‖ ≲[B.ω.poly]
      B.fee z x * B.S.r.d 0 (x 0) ^ (B.S.r.m + 0.17 * θ.α)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
