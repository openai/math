module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Public.StatementSound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastStation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraBasic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stability

open Stabilization

/-!
# Exterior nonlinear solver interface

At an individual spectral station:

* `API.unique`: classical uniqueness.
* `API.finite`: one period from small data, including global control of
  the chosen extension (useful for return map expansions).
* `API.attracts`: full nonlinear attraction when there is no past-bounded
  linear mode at the energy order in question, i.e. on the stable branches.
* `API.frame_stable`: linear stability from an index-zero frame in a negative-rate cut.

Constants need not be uniform across examples or family parameters.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg Set Stabilization.Public
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

structure Slab (γ j : ℕ) (s : Setup) (u : U) (T : Set ℝ) (w : U) (B : ℝ) : Prop where
  iso : Iso (j-100) univ w B
  fits : East.shop.FitsOn univ w
  wave : Wave j univ w B
  per : w.Per univ
  ready : Ready γ univ (u+w)
  eqn : EqOn ((s.expand 0).F (u+w)) ((s.expand 0).F u) T
  nl : (∀ t x, x ∈ East.core → (s.expand 0).F u t x = 0) → NLSol s u T w

class API : Prop where
  unique {θ γ P k s u} (h : East.Base θ γ P k s u) :
    NLUnique s u
  finite {θ γ P k s u} (h : East.Base θ γ P k s u)
      {j : ℕ} (lo : 500060 ≤ j) (hi : j+40 ≤ k) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (p : Ground.Phase (Ten ℝ)) (A : ℝ),
        East.shop.state j 0 p A → A < δ →
        ∃ w, Slab γ j s u (Icc 0 P) w (C*A) ∧ w.pair 0 = p
  attracts {θ γ P k s u} (h : East.Base θ γ P k s u)
      (vac : ∀ t x, x ∈ East.core → (s.expand 0).F u t x = 0)
      {j : ℕ} (lo : 500060 ≤ j) (hi : j+40 ≤ k)
      (st : Ha.Reactor.Stable γ (East.cell s u) j) :
    Attracts s u j
  frame_stable {θ γ P k s u β} {d : ℕ} {R : East.Reader d}
      (h : East.Frame θ γ P k s u β R) (hb : β < 0)
      (idx : ReturnIndex 0 ((East.ret γ P β s u).action R)) {j : ℕ} (lo : 32 ≤ j) :
    Reactor.Stable γ (East.cell s u) j

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stability
