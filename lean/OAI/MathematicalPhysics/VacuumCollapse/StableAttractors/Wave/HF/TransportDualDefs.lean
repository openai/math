module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportSignDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportShift

/-!
# Adjoint decomposition conventions

In the periodic-world adjoint problem of [V] G, we extract signs with
explicit leading orders of the evolution generator (`Generator`)
and recovery operators (`FromSigns`). Symbols with time dependence
here (`TailStrong` and `TailRep`) have no time derivatives required;
the estimates include joint continuity as in `PDO.Plan.TS`.

See `Tail`, `Second.Render.Adj`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false

@[expose] public section
noncomputable section

open PDO Ray
open scoped Matrix.Norms.Elementwise

variable {ι : Type} {d : ℕ}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def TailStrong (k : ℕ) (m : ℝ) (a : ℝ → Symb d E) : Prop :=
  plan.TStrong fullClock 1 0 k m 1 a

/-- A representative of some low-frequency regularization. -/
def TailRep (k : ℕ) (m : ℝ) (h a : ℝ → Symb d E) : Prop :=
  ∃ raw : ℝ → Symb d E, bridge.TRep fullClock 0 k m 1 raw a ∧
    ∃ R : ℝ, ∀ t z, R < freq z → raw t z = h t z

end

/-- Exact Weyl symbol of sign evolution, with two leading terms. -/
def Generator [Fintype ι] [DecidableEq ι] (F : Flow d ι) (Q : ℝ → Symb d (EndMat ι)) : Prop :=
  ∃ p b, TailRep 30 1 F.p p ∧ TailRep 30 0 F.b b ∧
    TailStrong 3 (-1) (fun t => Q t - skew (p t) - b t)

variable (L : LinearEq ι)

/-- Velocity reconstruction coefficient. -/
def velSym [DecidableEq ι] (e : Bool) (t : ℝ) (z : Phase 3) : EndMat ι :=
  ((freq z : ℂ) / (Complex.I * (Wave.ham L.prin e t z - Wave.ham L.prin (!e) t z))) • 1

/-- Displacement reconstruction coefficient. -/
def dispSym [DecidableEq ι] (e : Bool) (t : ℝ) (z : Phase 3) : EndMat ι :=
  (-Complex.I * Wave.ham L.prin (!e) t z) • velSym L e t z

/-- Recovery statement for one time slice: f is reconstructed from both signs y
via Weyl symbols of order m (with prescribed principal), modulo an error
at Sobolev level `-m`. Used where y is at level −1, thus f itself
a priori at level −1−m. -/
def FromSigns [Fintype ι] (t : ℝ) (y : Bool → ℝ → V d ι) (m : ℝ)
    (h : Bool → ℝ → Symb d (EndMat ι)) (f : V d ι) : Prop :=
  ∃ a : Bool → ℝ → Symb d (EndMat ι),
    (∀ e, TailRep 10 m (h e) (a e)) ∧
    (H d ι).Has (-m) (f - ∑ e, opM (1/2) (a e t) (y e t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
