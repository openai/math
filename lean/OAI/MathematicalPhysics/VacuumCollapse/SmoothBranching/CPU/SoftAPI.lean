module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# The soft field and closure

Assemble the two parts in Cl4. The soft side is aimed at the low
band and comes from the damped problem on a sequence of stations.
The hard side is aimed at high frequencies; this will be the final
product of the signal-processing machinery. On each side a *solution*
means a field whose equation residual passes little frequency tests in
a prescribed range. Replay asserts that they stitch well on an overlap;
the hard-side equation already uses the splice in its nonlinearities.

## Main results (interfaces)

* `Soft`: soft fields and low solution property (including replay range).
* `Hard`: high solution and replay.
* `Formal`: final closure, i.e., both and the Schwarz argument.
  This is the solvability at prototype accuracy used in V.
  We take a very small cost ball so we can work with **all**
  type-1 impulses there, without any auxiliary ball conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param
open scoped FastInstances

/-- API for the ball with derivative requirements. -/
class ForceAPI : Prop where
  sound [Clock] [ClockOK] : Sound Force ChPath
  /-- Extra derivatives lose a type factor for each additional differentiation. -/
  raised [Clock] [ClockOK] {a : Hy ℝ} {R : Hy Fld} {k : Hy ℕ} :
    Force a R → Std YY a → Std YY k →
    DiskJet (S+1000+k) 0 (a - k*b) R

namespace Force
export ForceAPI (raised)
end Force

/-- The *local* wave linearization at `Z n` (real fields). -/
def lWave [Clock] [Drum] : Hy (Fld → Fld → Fld) :=
  fun n f x => (lc n x).resid (WJ.j2 f x)

/-! ## Soft -/

section
variable [Clock] [Servo]

/-- Displacement of the smooth background. -/
def softN : Hy (Fld → Fld) :=
  fun R => low b0 (sw R)

variable [Drum]

/-- The soft field. We truncate it above the whole replay range.
Thus we may use it in the solver as a finite type field. -/
def Bsoft : Hy (Fld → Fld) :=
  fun R => low (5*b) (U_d + sw R)

/-- Soft contribution above the smooth background and below the splice. -/
def Vsoft : Hy (Fld → Fld) :=
  fun R => low b (Bsoft R) - Z (softN R)

/-- The conclusions for a single force. -/
structure SoftLaw (R : Hy Fld) : Prop where
  valid : ValidN (softN R)
  bound : Ch (5*b) 0 (Bsoft R)
  healthy : DiskJet health 0 0 (Bsoft R)
  close : DiskJet health b0 (health*b0) (Bsoft R - Z (softN R))
  v_bound : Ch b 0 (Vsoft R)
  v_healthy : DiskJet health 0 0 (Vsoft R)
  v_close : DiskJet health b0 (health*b0) (Vsoft R)
  v_filtered [Scale] {x k : Hy (V 4)} {a r : Hy ℝ} :
    InCh x → Freq k r → Std YY a → FoundR 0 (Vsoft R) x k a → Ev (b0 ≤ r)
  /-- Low equation. -/
  accel_pays [Scale] {x k : Hy (V 4)} {r : Hy ℝ} :
    InCh x → Freq k r → Ev (r ≤ 3*b) →
    Pays (accel (Bsoft R) - R) x k (r*S + 1.9*A)
  /-- Replay band. -/
  wave_pays [Scale] {x k : Hy (V 4)} {r : Hy ℝ} :
    InCh x → Freq k r → Ev (b ≤ r ∧ r ≤ 3*b) →
    Pays (lWave (softN R) (Bsoft R) - R) x k (r*S + 1.9*A)

end

class Soft [Clock] [Drum] [Servo] : Prop where
  law {R : Hy Fld} : Force A R → SoftLaw R
  path [Scale] {c : Hy ℝ} {R : Hy (ℝ → Fld)} :
    Alive c → (∀ t : Hy ℝ, Lim t → Force A (R t)) → ChPath c R →
    ChPath c (fun t => softN (R t)) ∧
    ChPath c (fun t => Bsoft (R t)) ∧
    ChPath c (fun t => Vsoft (R t))

/-! ## Hard -/

/-- The conclusions for a single force `R` and single impulse `f`.
Here `h` is an absolute high-side field: its low component is going
to be ignored in the splice, but in the overlap it should agree
with the soft field (not subtracting off a background). -/
structure HardLaw [Clock] [Drum] [Servo] (R f h : Hy Fld) : Prop where
  bound : Ch 1 0 h
  high [Scale] {x k : Hy (V 4)} {r : Hy ℝ} :
    InCh x → Freq k r → Ev (1.1*b < r) →
    Pays h x k (1.05*b*S)
  replay [Scale] {x k : Hy (V 4)} {r : Hy ℝ} :
    InCh x → Freq k r → Ev (b ≤ r ∧ r ≤ 1.1*b) →
    Pays (h - Bsoft R) x k (r*S + 1.5*A)
  solved [Scale] {x k : Hy (V 4)} {r a : Hy ℝ} :
    InCh x → Freq k r → Ev (b < r) → Std YY a →
    ¬ FoundR 0 (accel (pickup (Bsoft R) h) - R - f) x k a

class Hard [Clock] [Drum] [Servo] : Prop where
  solution : ∃ H : Hy (Fld → Fld → Fld),
    (∀ R f : Hy Fld, Force A R → Ch 1 (10*S) f → HardLaw R f (H R f)) ∧
    ∀ [Scale] (c : Hy ℝ) (R f : Hy (ℝ → Fld)),
    Alive c →
    (∀ t : Hy ℝ, Lim t → Force A (R t)) → ChPath c R →
    (∀ t : Hy ℝ, Lim t → Ch 1 (10*S) (f t)) → ChPath c f →
    ChPath c (fun t => H (R t) (f t))

/-! ## Final closure -/

/-- Prototype solver conclusions. Given an impulse, we solve with a
negligible residual. In addition, the solution depends regularly
on the impulse (in particular, the response will respect causality
zones). -/
class Formal [Clock] [Drum] [Prototype] : Prop where
  bound {f : Hy Fld} : Ch 1 (10*S) f → Ch 1 0 (solve f)
  close {f : Hy Fld} : Ch 1 (10*S) f → Ch 1 (0.9*A) (solve f - Z₀)
  solved {f : Hy Fld} [Scale] {x : Hy (V 4)} {k : Hy ℕ} :
    Ch 1 (10*S) f → InCh x → Std YY k →
    jnorm k (accel (solve f) - f) x ≺[powb] 1
  path [Scale] {c : Hy ℝ} {f : Hy (ℝ → Fld)} :
    Alive c → (∀ t : Hy ℝ, Lim t → Ch 1 (10*S) (f t)) →
    ChPath c f → ChPath c (fun t => solve (f t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
