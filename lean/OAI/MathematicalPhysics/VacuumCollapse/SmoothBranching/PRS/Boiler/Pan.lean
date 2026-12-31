module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerPof

/-!
# Preparing the extended coefficients

Smoothness and cost continuity. We keep the convergence test in
uniform jets over all spacetime; periodicity makes this natural.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg EAlg.Reduced WJ Set Filter House Ultra
open Render (VField grav)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

structure Surface (p : ℕ) (g : Fabric) : Prop where
  ticks : 2 ≤ p
  echo : Echo p g
  good : Cyl.Good g
  slice : outSlice g

structure Sample (k : ℕ∞ω) (p : ℕ) (g : Fabric) (d : VField) : Prop
    extends Surface p g where
  echoD : Echo p d
  cd : IsCd k g
  cdD : IsCd k d

structure Clear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞ω) (p : ℕ) (L : V 4 → E) : Prop where
  cd : ContDiff ℝ k L
  per : (Ground.curry L).Per univ
  time : Function.Periodic (Ground.curry L) (shift p)

structure Pan (k : ℕ∞ω) (p : ℕ) (b : Bool) (g : Fabric) (d : VField) : Prop where
  u : Clear (k+2) p (torU b g)
  goodU : ∀ y, Reduced.Good (torU b g y)
  pde : Clear k p (Pof b g d)
  c : Clear k p (Cof b g d)
  x : Clear k p (Xof b g d)
  good : ∀ y, GoodA (aof b g y)
  a : Clear (k+2) p (aof b g)

def NearJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (L₀ L : Hy (V 4 → E)) : Prop :=
  ∀ y : Hy (V 4), jnorm k (L - L₀) y ≺ 1

class PanAPI : Prop where
  pan {k : ℕ∞ω} {p : ℕ} {g : Fabric} {d : VField} (b : Bool) :
    k ≤ ∞ → Sample (k+2) p g d → Pan k p b g d
  surface {p : ℕ} {g : Fabric} (hg : Surface p g) (hc : IsCd 0 g) {g' : Hy Fabric} :
    Ev (Echo p g') → (cdGauge 0).Tendsto (@g') uf g → Ev (Surface p g')
  tends {p k : ℕ} {g : Fabric} {d : VField}
      (hg : Sample (k+2) p g d) {g' : Hy Fabric} {d' : Hy VField}
      (he : Ev (Echo p g')) (he' : Ev (Echo p d'))
      (ht : (cdGauge (k+2)).Tendsto (@g') uf g)
      (ht' : (cdGauge (k+2)).Tendsto (@d') uf d)
      (b : Bool) :
    Ev (Pan k p b g' d') ∧
    NearJet (k+2) (torU b g) (torU b g') ∧
    NearJet k (Pof b g d) (Pof b g' d') ∧
    NearJet k (Cof b g d) (Cof b g' d') ∧
    NearJet k (Xof b g d) (Xof b g' d') ∧
    ∃ M : ℝ, 1 ≤ M ∧ Ev (∀ y, jnorm k (Pof b g' d') y ≤ M ∧
      M⁻¹ ≤ |(Pof b g' d' y).a.det|)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler
