module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Top
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Para
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Coeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.State
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighDomain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Para input: a torus family of singular perturbations

Time-periodic, outflow. The singular estimates have the **potential
replaced**, while low energy refers to the actual equation.
Also handle `Nearby` equations (negligible perturbations on the
stage and valid ambient outflow equations) over one
period (moving start in `[0,s.L]`), re-extending to get a controlled
ambient equation which again admits `SingularTop` after potential
replacement. This is `extend`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Accelerate

open Aug Wave Torus Set

variable {ι : Type} [Fintype ι]

/-- On one period, a well controlled ambient equation. -/
structure Lined (K : Scale) (s : Stage) (M : ℋ ℝ) (L : LinearEq ι)
    (I : ℋ (Set ℝ)) (q : ℋ (LinearEq ι)) : Prop where
  low : Ev (q.Low I M)
  cap : Ev (∀ t ∈ I, Torus.Bd 6 (slice q t) M)
  out : Ev (Outflow q.wp I s.slice)
  singular : SingularTop K I (replacePot q L) L
  low_replace : Ev ((replacePot q L).Low I M)
  cap_replace : Ev (∀ t ∈ I, Torus.Bd 6 (slice (replacePot q L) t) M)

/-- Data sufficient to produce `ParaOK`. Ambient equation `a` and target
reference `L` (with high frequency contraction to the stage at
`levels`). A shared polynomial-cost budget `M`. -/
structure Supply [DecidableEq ι] (K : Scale) (s : Stage) (M : ℋ ℝ) (L : LinearEq ι)
    (a : ℋ (LinearEq ι)) (levels : Set ℕ) : Prop where
  valid : s.Valid
  min : ∀ k ∈ levels, 3 ≤ k
  reg : Ev (COn 6 a univ)
  periodic : Ev (Function.Periodic a (X.cons s.L 0))
  energy : BaseEnergy K s.L s.slice a
  modt : K.Modt M
  lined (t : ℋ ℝ) : Ev (t ∈ Icc 0 s.L) → Lined K s M L (Icc t (t+s.L)) a
  extend (t : ℋ ℝ) (p : ℋ (LinearEq ι)) : Ev (t ∈ Icc 0 s.L) →
    Nearby K s.slice (Icc t (t+s.L)) a p →
    ∃ q : ℋ (LinearEq ι), Lined K s M L (Icc t (t+s.L)) q ∧
      Ev (EqOn q p (region s.slice (Icc t (t+s.L)))) ∧
      ∃ δ : ℋ ℝ, K.Negl δ ∧ Ev (∀ r ∈ Icc t (t+s.L), Torus.Bd 6 (slice (q-a) r) δ)
  reference : Reference 102 L
  ref_per : Function.Periodic L (X.cons s.L 0)
  gain (k) : k ∈ levels → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ z : Ray.Phase 3, z.2 ≠ 0 →
    (traj L.prin true 0 (n*s.L) z).1 ∈ closure (cell (s.slice 0)) →
      HF.gain L k 0 (n*s.L) z ≤ ε

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
