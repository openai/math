module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumTuned
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Compact energy and wave lease

For long transport, wave step, damping and flag estimates
(Ci, Ha2.2). Fix compact sets *before* building the annual recipe;
they accommodate both clean station and actual states, and the strict
bounds hold throughout. In particular the derivative bound on the
wave coefficients will help choose a short step for the eikonal
construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open EAlg WJ Stab Ultra Param
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Data for a uniform lease. -/
structure Vault where
  energy : V 4 → Reduced.Energies
  pairs : Set (State × Jet1 Reduced.Energies)
  symbols : Set (Mat 4 4)
  rim : Set (V 3 × Mat 4 4)
  bound : ℝ

namespace Vault

variable (v : Vault)

structure Secure : Prop where
  pairs : IsCompact v.pairs
  damped (s e) : (s, e) ∈ v.pairs →
    Reduced.Good s.2.1.1 ∧ Reduced.Damped s.1.1.1 (Reduced.body s.2.1.1)
      (Reduced.C (s.1, s.2.1)) e
  symbols : IsCompact v.symbols
  good : ∀ a ∈ v.symbols, GoodA a
  rim : IsCompact v.rim
  outflow (x : V 4) (a) : (sp x, a) ∈ v.rim →
    GoodA a ∧ (Cone.ofSlice a⁻¹).temporal (grad (fun y => rad (sp y)) x)

/-- Properties at an event `x`. -/
structure Stored (s : State) (l : V 4 → LC SymIx ℝ) (x : V 4) : Prop where
  energy_cd : ContDiffAt ℝ 1 v.energy x
  pair : (s, j1 v.energy x) ∈ v.pairs
  symbol : (l x).a ∈ v.symbols
  rim : 0.112 ≤ rad (sp x) → (sp x, (l x).a) ∈ v.rim
  bound : jnorm 11 l x ≤ v.bound
  lin_eq : l x = Reduced.form.lin s

end Vault

class Attic where
  vault : Hy Vault

export Attic (vault)

class VaultOK [Attic] : Prop where
  std : Std YY vault
  secure : Ev vault.Secure

class CleanLease [Cal.Device] [Cal.Program] [Bench] [Stock] [Scope] [Attic] : Prop where
  stored {q : Hy Req} {x : Hy (V 4)} :
    IsTiny q → Ev (rad (sp x) ≤ 0.1329) →
    Ev (vault.Stored (stateT (factory q) x) (linT (factory q)) x)
  sigma {q : Hy Req} :
    IsTiny q →
    Ev (∀ x, (envT (factory q) x).2.1.1 = Pi.single 0 (-2))

class ActualLease [Clock] [Drum] [Attic] : Prop where
  stored [Scale] {n : Hy Fld} {x : Hy (V 4)} :
    ValidN n → Alive (x 0) → Ev (rad (sp x) ≤ 0.1329) → (InCh x ∨ Ev (n = 0)) →
    Ev (vault.Stored (state (Z n) x) (lc n) x)
  sigma [Scale] {n : Hy Fld} {x : Hy (V 4)} :
    ValidN n → Alive (x 0) →
    ‖(env (Z n) x).2.1.1 - Pi.single 0 (-2)‖ ≲[sub] hh ^ nCost

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
