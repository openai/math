module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusJob
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym

/-!
# Incoming radiation for the focal construction

Controls are two complex coefficients per harmonic, smooth in label
(vertex time and sky direction). They specify both the TT-data input
at the tail and the radiation reaching the vertex. The latter is
expressed in a polarization basis built from conic transport.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open Veil ER

variable {c : Source.Config}

def blend (v : Fin 2 → Ten ℝ) (a : Fin 2 → ℂ) : Ten ℂ :=
  ∑ i, a i • fun l => Complex.ofReal (v i l)

variable (j : Job c)

abbrev Harp := j.Id → ℤ → Pt → Fin 2 → ℂ

/-- Aperture and estimates. No bound on harmonic index: coefficients
of wrong parity or too high harmonic won't be used. -/
structure Harp.OK (K : Scale) (b : ℝ) (u : ℋ (Harp j)) : Prop where
  smooth (i : j.Id) (k : ℤ) : Ev (COn ⊤ (u i k) {x | Label x})
  real (i : j.Id) (k : ℤ) :
    Ev (∀ x, Label x → u i (-k) x = star (u i k x))
  mean (i : j.Id) : Ev (∀ x, Label x → u i 0 x = 0)
  support (i : j.Id) (k : ℤ) (e : ℝ) (_ : b < e) :
    Ev (∀ x, Label x → u i k x ≠ 0 →
      |x 0 - j.tv i| ≤ e ∧ len (X.tail x - X.tail (j.beam i).o) ≤ e)
  sym (i : j.Id) (k : ℤ) (x : ℋ Pt) (_ : Ev (Label x)) :
    K.g.Sym ⊤ (u i k) x 1 1

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
