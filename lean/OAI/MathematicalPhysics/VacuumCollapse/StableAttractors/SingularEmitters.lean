module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalREmitter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRContinuation

/-!
# Singular emitters and tidal observations for the two collapse challenges
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

/-- A future geodesic from the initial surface with finite lifetime, unbounded
curvature of both signs and collapse of transverse Jacobi volumes. -/
structure SingularEmitter {S : ST} (base : Set S) (e : Emitter S)
    (massSq : ℝ) : Prop where
  life : 0 < e.life
  start : e.x 0 ∈ base
  geodesic : S.Geodesic e.x e.v e.interval
  future : ∀ s ∈ e.interval, S.Future (e.x s) (e.v s)
  nonzero : ∀ s ∈ e.interval, e.v s ≠ 0
  norm : ∀ s ∈ e.interval, (S.g (e.x s)).bil (e.v s) (e.v s) = -massSq
  mono : StrictMonoOn e.τ e.interval
  late : Tendsto e.τ (𝓝[<] e.life) atTop
  endless : ∀ q ∈ S.pts, ¬Tendsto e.x (𝓝[<] e.life) (𝓝 q)
  high : ∀ C, ∃ᶠ s in 𝓝[<] e.life, C < S.kretsch (e.x s)
  low : ∀ C, ∃ᶠ s in 𝓝[<] e.life, S.kretsch (e.x s) < C
  area : e.Crushed 2
  volume : massSq = 1 → e.Crushed 3

theorem Emitter.Good.singular {S : ST} {P : CollapsePatch S} {base : Set S}
    {e : Emitter S} {m : ℝ} (h : e.Good P base m) : SingularEmitter base e m :=
  ⟨h.life, h.base_mem, h.geodesic, h.future, h.nonzero, h.norm, h.mono, h.late, h.endless,
    h.high, h.low, h.area, h.volume⟩

/-- One family of extensions works for every observer in `U`. The two tests
use the same crossing time. One reading suffices with a common launch frame,
and 44 samples suffice even for independent frames at the crossing. -/
def ST.DifferentFutures (S : ST) (base : Set S) (Λ : ℝ) (J : ℕ) (U : Set S.TanPt) : Prop :=
  U ⊆ S.launch base ∧
  ∃ e : Icc (0 : ℝ) 1 → Continuation S,
    (∀ c, (e c).Good base Λ J) ∧
    (∀ c d, c ≠ d → (e c).Excludes base (e d).T) ∧
    ∀ u ∈ U, ∃ b, S.Halt u b ∧ (∀ c, (e c).Crosses base u b) ∧
      EarlyDistinction e u b ∧ SampleDistinction e u b

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
