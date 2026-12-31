module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.CCJet
public import OAI.NumberTheory.Langlands.FRep
public import Mathlib.RingTheory.Binomial
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Dynamics on finite jets

The operator D is an infinitesimal cyclotomic action. For example, on
the cyclotomic representation it has eigenvalue +1 modulo t.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open Polynomial

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {d : Type}

variable (p d) in
/-- Family of jet operators over a finite field extension. -/
structure Dynamics where
  K : Coeff p
  D (J : ℕ) : Module.End K (d → Jet K J)
  t_smul (J : ℕ) (x) :
    D J (Jet.t K J • x) = Jet.t K J • D J x + Jet.t K J • x
  res {I J : ℕ} (h : I ≤ J) (x) :
    D I (Jet.res K h ∘ x) = Jet.res K h ∘ D J x

namespace Dynamics

variable (D : Dynamics p d)

def Semisimple : Prop :=
  ∀ J, (⨆ k : ℤ, (D.D J).eigenspace k) = ⊤

def Nonneg : Prop :=
  ∀ k : ℤ, k < 0 → (D.D 1).eigenspace k = ⊥

/-- Binomial coefficient operator. -/
def binom (J n : ℕ) : Module.End D.K (d → Jet D.K J) :=
  aeval (D.D J) (Ring.choose (X : Polynomial D.K) n)

/-- Matrix of binomial coefficient operator on coordinate vectors. -/
def coeff [DecidableEq d] (J n : ℕ) : Matrix d d (Jet D.K J) :=
  Matrix.of fun i j => D.binom J n (Pi.single j 1) i

end Dynamics

variable [Fintype d] [DecidableEq d] (ρ : Gp p →* Matrix d d ℚ_[p])

def rep : FRep ℚ_[p] (Gp p) :=
  .of (Matrix.toLinAlgEquiv'.toMonoidHom.comp ρ)

/-- Criteria to be satisfied by the dynamics constructed for ρ. -/
structure Criterion (D : Dynamics p d) : Prop where
  dr (h : D.Semisimple) : (rep ρ).DRAdmissible (.id _)
  fil (h : D.Semisimple) (hn : D.Nonneg) : (rep ρ).DdRFil (.id _) 1 = ⊥

end OAI.ArithmeticGeometry.Langlands.Sen.CC
