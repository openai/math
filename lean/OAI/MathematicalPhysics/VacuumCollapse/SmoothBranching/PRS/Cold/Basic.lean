module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabS2API

/-!
# Fast seam spaces for outward evolution

Period `P`, rate `β` (positive growth, per unit outward time).
A state can be evolved backwards through all periods with weight
`exp (β * t)` if and only if it lies in the fast (`Green.Past`)
space. `Gap` asks for no two-sided weighted solution; in the
application (cold hypothesis on the ray dynamics, positive rate)
this amounts to no multiplier of modulus `exp (β * P)`.

See PRS II.D and VI.B.1. Here we use weighted recurrences and a
compactness argument in place of exterior spectral calculus. The rank
is for fixed-launch evolutions, not the rank-condition for launch
matching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cold

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Set Ground Ha

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

/-- Space of fast states at level 32. -/
abbrev Fast (l : Machine I) (c : Shop) (P β : ℝ) : Submodule ℝ (Phase (I → ℝ)) :=
  Green.Past (c.state 32 0) (l.monoMap c P) (β * P)

/-- No two-sided weighted solution (at level 32). -/
abbrev Gap (l : Machine I) (c : Shop) (P β : ℝ) : Prop :=
  Green.Gap (c.state 32 0) (l.monoMap c P) (β * P)

/-- Dimension of the space of fast states. -/
abbrev rank (l : Machine I) (c : Shop) (P β : ℝ) : ℕ :=
  Module.finrank ℝ (Fast l c P β)

theorem fast_anti (l : Machine I) (c : Shop) {P α β : ℝ} (hP : 0 ≤ P) (hab : α ≤ β) :
    Fast l c P β ≤ Fast l c P α :=
  Green.past_anti Shop.state_valid (mul_le_mul_of_nonneg_right hab hP)

/-- Coordinates for shooting onto the fast space; point readings suffice. -/
structure Mic (F : Submodule ℝ (Phase (I → ℝ))) (n : ℕ) where
  read : Phase (I → ℝ) →ₗ[ℝ] (Fin n → ℝ)
  point (i : Fin n) : ∃ (b : Bool) (x : V 3) (j : I), ∀ v : Phase (I → ℝ),
    read v i = (if b then v.1 else v.2) x j
  bound : ∃ C : ℝ, 0 < C ∧ ∀ {v : Phase (I → ℝ)} {A : ℝ},
    Phase.gauge 20 v A → ‖read v‖ ≤ C * A
  bij : BijOn read F univ

class API : Prop where
  exists_mic {I : Type} [Fintype I] {F : Submodule ℝ (Phase (I → ℝ))}
      (hF : FiniteDimensional ℝ F) {n : ℕ} (hn : Module.finrank ℝ F = n) :
    Nonempty (Mic F n)
  extend_mic {I : Type} [Fintype I] {F F' : Submodule ℝ (Phase (I → ℝ))}
      {m n : ℕ} (R : Mic F m) (hle : m ≤ n) (h : F ≤ F')
      (hF : FiniteDimensional ℝ F') (hn : Module.finrank ℝ F' = n) :
    ∃ S : Mic F' n, ∀ v i, S.read v (Fin.castLE hle i) = R.read v i

  fd {I : Type} [Fintype I] [DecidableEq I]
      {l : Machine I} {c : Shop} {P r β : ℝ}
      (h : l.Post c P r) (hst : ∃ st, c.Accepts st)
      (hc : l.Cold c P 32 0) (hb : 0 < β) :
    FiniteDimensional ℝ (Fast l c P β)
  /-- The fast space at a gap also works at higher regularity.
  No density or smoothness of eigenvectors has to be checked by hand. -/
  higher {I : Type} [Fintype I] [DecidableEq I]
      {l : Machine I} {c : Shop} {P r β s : ℝ}
      (h : l.Post c P r) (hst : ∃ st, c.Accepts st)
      (hc : l.Cold c P 32 0) (hb : 0 < β)
      (hg : Gap l c P β)
      (hs : 32 ≤ s) (hr : s ≤ r + 1) (hh : l.Cold c P s 0) :
    Green.Gap (c.state s 0) (l.monoMap c P) (β * P) ∧
    Green.Past (c.state s 0) (l.monoMap c P) (β * P) = Fast l c P β

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cold
