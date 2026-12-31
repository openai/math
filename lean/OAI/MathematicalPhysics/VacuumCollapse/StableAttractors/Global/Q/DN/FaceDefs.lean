module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Defs

/-!
# Characteristic data

To prescribe:

* Outgoing: `outData = (χ,S_LL,d₀)` satisfying focusing and spin.
* On normalized Scri: `shear` satisfying spin; essentially
  two real functions (on spacetime Scri).

See `extendOut` and `extendScri` (API) for the precise
constrained-data generation results. These extend data already
given on shorter faces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Outgoing prescription. -/
abbrev OutData := (Pair → ℝ) × ℝ × ℂ

def outData (s : State) : OutData := (fun ij => s.2 (.chi ij), sLL s, weyl s 0)

def sq (v : Pair → ℝ) (ij : Pair) : ℝ :=
  ∑ a, v (pair ij.fst a) * v (pair ij.snd a)

/-- Outgoing prescription respects spin and focussing ODE. -/
structure OutAdmissible (r : Shell → OutData) (x : Shell) : Prop where
  spin : dv r x =
    (rot2 (fun i j => (r x).1 (pair i j)), 0, -2 * Complex.I * (r x).2.2)
  focus (ij : Pair) :
    (dy r x).1 ij =
      x.1.2 * (r x).2.1 * (r x).1 ij + sq (r x).1 ij
      + x.1.2 * stf (r x).2.2 ij + if ij = .xy then 0 else (r x).2.1

def trChi (s : State) := chi s 0 0 + chi s 1 1

def shear (s : State) : ℂ :=
  ⟨(chi s 0 0 - chi s 1 1) / 2, chi s 0 1⟩

def news (s : State) : ℂ :=
  ⟨(ss s 0 0 - ss s 1 1) / 2, ss s 0 1⟩

/-- Normalization on Scri. -/
structure Gauge (u : ℝ) (s : State) : Prop where
  E_eq (i j) : E s i j = if i.castSucc = j then 1 else 0
  b_eq (j) : b s j = 0
  F_eq : F s = 0
  P_eq (i) : P s i = 0
  chi_tr : trChi s = u
  ss_tr : ss s 0 0 + ss s 1 1 = 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
