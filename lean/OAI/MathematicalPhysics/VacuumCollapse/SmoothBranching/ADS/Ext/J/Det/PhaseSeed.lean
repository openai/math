module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetPatterns
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Core

/-!
# Nondegeneracy data for real templates

This file specifies facts we need from the geometry in the real model
to continue the events and analyze the chirps over K (the zoom field).

`L` here is the summed-phase Hessian in X,ψ coordinates. Inverting it
rather than the Hessian in X,s simplifies the Schur calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Matrix

variable {N : ℕ}

/-! ## Formula for the Hessian -/

/-- The extra data at an event to write down the mixed Hessian blocks.

Dots are derivatives in Floquet time ψ, thus always `dDot = D`. -/
structure FlowJet (F : Type) where
  d : F
  D : F
  DDot : F
  EDot : F

namespace FlowJet

variable {F : Type} [Field F]
variable (p : FlowJet F)

def xx (X y v : F) : F := -(X - p.d * y) / v

def mixed (X y v : F) : F := (X - p.d * y) / v * p.D * y

def tt (X y v : F) : F :=
  -(p.DDot * y * v + p.D^2 * y^2 * ((X - p.d * y) / v) +
    (p.D * p.DDot + p.EDot / 2 - p.d * p.D) * y^2)

/-- Hessian for one leg per unit charge, in X,ψ coordinates. -/
def block (X y v : F) : Matrix (Fin 2) (Fin 2) F :=
  !![p.xx X y v, p.mixed X y v; p.mixed X y v, p.tt X y v]

/-- Mixed block (column) for the action variable. -/
def col (y v : F) : Fin 2 → F := ![1/v, -(1 + p.D * y/v)]

/-- Hessian for the summed phase. -/
def L (w : Shape F N) (e : Event F N) : Matrix (Fin 2) (Fin 2) F :=
  ∑ i, (w i).q • p.block e.X (w i).y (e.V i)

/-- In the critical-value Hessian with respect to normalized levels,
eliminating X,ψ gives these mixed curvatures (up to charge signs). -/
def schur (w : Shape F N) (e : Event F N) (i j : Quire N) : F :=
  p.col (w i).y (e.V i) ⬝ᵥ ((p.L w e)⁻¹ *ᵥ p.col (w j).y (e.V j))

theorem block_symm (X y v : F) : (p.block X y v).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem L_symm (w : Shape F N) (e : Event F N) : (p.L w e).IsSymm := by
  simp only [Matrix.IsSymm, L, Matrix.transpose_sum, Matrix.transpose_smul, (block_symm ..).eq]

end FlowJet

namespace Seed

def jet (m : Model) (s : ℝ) : FlowJet ℝ :=
  ⟨m.d s, m.D s, m.ρ s ^ 2 * deriv m.D s, m.ρ s ^ 2 * deriv m.E s⟩

/-- Null velocities for evaluating the action amplitude in a standard
frame. This frame differs from the physical frame by an event-dependent
linear transformation, with overall scale given by ρ. -/
def vel (m : Model) (w : Shape ℝ N) (e : Event ℝ N) (i : Quire N) : Fin 2 → ℝ :=
  ![e.V i + m.D e.s * (w i).y, (m.ρ e.s / m.A e.s) * (w i).y]

def symbol (m : Model) (w : Shape ℝ N) (e : Event ℝ N) : ℂ :=
  Gen.circular (vel m w e) (fun i => (w i).q) Finset.univ (fun i => (w i).spin)

variable [Stencil]

/-- Required facts about a template, beyond those of `PatternKit`. -/
structure Morse (m : Model) (w : Shape ℝ N) : Prop where
  finite (a b : ℝ) : {e | m.dome.Hit w e ∧ e.s ∈ Set.Icc a b}.Finite
  det {e} : m.dome.Hit w e → ((jet m e.s).L w e).det ≠ 0
  distinguish {e f} : m.dome.Hit w e → m.dome.Hit w f → e ≠ f →
    |e.s - f.s| < 2 * Real.pi →
    ∃ i j : Fin 5, i ≠ j ∧ (jet m e.s).schur w e (.inl i) (.inl j) ≠
      (jet m f.s).schur w f (.inl i) (.inl j)
  amplitude {e} : Target m w e → symbol m w e ≠ 0

end Seed

variable [Stencil]

/-- Interface to real nondegeneracy and symbol nonvanishing. -/
class SeedTheory : Prop where
  morse {m : Model} {N : ℕ} {w : Shape ℝ N} :
    m.JCond → Template m w → Seed.Morse m w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
