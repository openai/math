module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDefectDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTime

/-!
# Qualitative propagation on a sign: setup

The key generator hypothesis is `Sign` on each converging sequence of
time slices. This says the Weyl generator is −ip plus order zero;
p and the remainder have a little strong regularity and are asymptotic to
the limiting Hamiltonian and fiber generator at fiber-infinite points,
with asymptotics also on first phase derivatives of p.

We pose equations by coordinate differentiation (`Eqn`). See `Egorov`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false

@[expose] public section
noncomputable section

open PDO Ray Filter
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {ι E : Type}

/-- Principal-symbol convergence test. No cutoff near zero is needed. -/
def Asym [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℝ)
    (a : ℋ (Symb d E)) (a₀ : Symb d E) : Prop :=
  ∀ z : ℋ (Phase d), Tendsto (fun i => freq (@z i)) curU atTop →
    Conv (‖a z - a₀ z‖ / freq z ^ m) 0

/-- Fourier coefficient derivative. -/
def Der (I : Set ℝ) (u v : ℝ → V d ι) : Prop :=
  ∀ i k, ∀ t ∈ I, HasDerivWithinAt (fun r => u r i k) (v t i k) I t

variable [Fintype ι]

/-- Equation u' = g^w u + f on a sign. -/
def Eqn (I : Set ℝ) (g : ℝ → Symb d (EndMat ι)) (u f : ℝ → V d ι) : Prop :=
  Der I u fun t => opM (1/2) (g t) (u t) + f t

variable [DecidableEq ι]

def skew (p : Symb d ℝ) : Symb d (EndMat ι) :=
  fun z => (-Complex.I * p z) • (1 : EndMat ι)

/-- Hypothesis on the generator symbol of a sign, along a converging
sequence of slices. `p` denotes a choice of real principal symbol; `g`
is the full symbol. -/
structure Sign (F : Flow d ι) (t : ℝ)
    (p : ℋ (Symb d ℝ)) (g : ℋ (Symb d (EndMat ι))) : Prop where
  principal : plan.Strong 1 2 1 1 p
  order_zero : plan.Strong 1 1 0 1 (g - skew p)
  lim_p : Asym 1 p (F.p t)
  lim_x (i : Fin d) : Asym 1 (dx i p) (dx i (F.p t))
  lim_v (i : Fin d) : Asym 0 (dv i p) (dv i (F.p t))
  lim_b : Asym 0 (g - skew p) (F.b t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
