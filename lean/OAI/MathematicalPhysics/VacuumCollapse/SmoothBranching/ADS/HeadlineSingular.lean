module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineSeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Limits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Runaway.InnerEndSingular

/-!
# Singular experiment

Request fulfillment in the reflecting results (visible collapse, both
radiation fields and wall records). Combines:

* Visible collapse and observation
* Tangent experiment
* Continued outgoing radiation comparison through the moving deadline
* Sharp position of deadline
* Calibration of the incoming rays
* Common reference and sharp agreement claims as in regular experiment

Readings and records will hold universally for such collapses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter ADS.Tangent

namespace Scale

variable (R : Scale)

/-- Visible collapse and the singular-seed claims at both windows.
Here we include a large buffer in regularity of the singular extension claims;
`K` is fixed ahead of construction, as is this buffered order. -/
def Witness (k : ℕ) (X : Universe) (o : Offset) (Q : Quest) (s : Seat) (w : Obs.Dials)
    (r : Runaway X) : Prop :=
  r.IsCollapse (Q.K + 10^40 + 1000 + 10^40 * Q.K) ∧
  r.WithWatch Q.fw Q.script w ∧
  r.Back (Tangent.stamp R.m .past (o .past) '' {q | |q.1| ≤ s.bound}) ∧
  Through (X.W.dom r.D) (X.W.stress r.D) R.m (o .future) r.d s.cut s.B s.signal Q.K k

def Extra (k : ℕ) (X : Universe) (o : Offset) (Q : Quest) (s : Seat) (w : Obs.Dials) : Prop :=
  ∃ r, R.Witness k X o Q s w r

/-- Success at a single stage, including finitely many waveform tests. -/
def SLevel (k : ℕ) (O : Offset) (Q : Quest) (s : Seat) (w : Obs.Dials)
    (ts : List s.exp.Test) : Prop :=
  Shared R O k (fun X o => s.exp.Hit R O X o k ts ∧ R.Extra k X o Q s w)

end Scale

/-- On an entire tail the singular experiment succeeds, openly.
`P` records witnesses to use: *any* such choices yield the tangent limit.
The second, coarser deadline estimate is included to readily see the
deadline relative to the launch clock. -/
def Singular (R : ℕ → Scale) (O : ℕ → Offset) (Q : Quest) (s : Seat) (w : Obs.Dials) : Prop :=
  ∃ P : ℕ → Universe → Offset → Prop,
    (∀ᶠ n in atTop, Shared (R n) (O n) (n+1) (fun X o => P n X o ∧
      ∃ r, (R n).Witness (n+1) X o Q s w r ∧
        (∀ θ, 20 ≤ r.d θ) ∧
        ClockClose Q.K (2 * tol (n+1)) r.d (fun _ => (R n).T + Real.pi / 2))) ∧
    ∀ (X : ℕ → Universe) (o : ℕ → Offset),
      (∀ᶠ n in atTop, (R n).Comp (n+1) (X n) ∧ P n (X n) (o n)) →
      s.exp.Occurs R O X o

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
