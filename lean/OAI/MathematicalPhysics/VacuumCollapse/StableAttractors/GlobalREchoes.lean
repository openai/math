module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalREmitter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRLaunch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CollapsePatch

/-!
# Tip conclusions used by the rest of Part I and V Ch. R

This file sets the interface between the arguments internal to a
collapse patch (V R1 and the profile computation) and the rest of
those arguments (including W).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Filter
open scoped Topology

variable {S : ST}

theorem Emitters.event_ray (es : Emitters S) {s : ℝ} (hs : s ∈ es.ray.interval) :
    es.Event (es.ray.x s) (es.ray.τ s) :=
  ⟨_, mem_insert .., _, hs, rfl, rfl⟩

theorem Emitters.Good.located {es : Emitters S} {P : CollapsePatch S} {base : Set S}
    (h : es.Good P base) {p : S} {τ : ℝ} (he : es.Event p τ) : P.Located p τ := by
  obtain ⟨e, hm, s, hs, rfl, rfl⟩ := he
  rcases hm with h' | ⟨t, ht, rfl⟩
  · change e = es.ray at h'
    subst e
    exact h.ray.located _ hs
  · exact (h.arc _ ht).located _ hs

namespace CollapsePatch

def tipLaunch (P : CollapsePatch S) (base : Set S) : Set S.TanPt :=
  {u | u ∈ S.launch base ∧ P.ToTip (S.shoot u.base u.vec) (S.times u.base u.vec)}

/-- `c*τ` is normalized log time. -/
structure Echoes (P : CollapsePatch S) (base : Set S) (es : Emitters S)
    (c κlo κstar : ℝ) : Prop where
  good : es.Good P base
  /-- Curvature upper bound in the core. -/
  upper : ∃ C > 0, ∀ p τ, P.Located p τ →
    1 + |S.kretsch p| ≤ C * Real.exp (4 * (c * τ))
  /-- Second curvature test, repeated. -/
  peak : ∃ C > 0, ∀ T, ∀ᶠ τ in atTop,
    ∃ σ ≥ T, 0 ≤ σ ∧ ∃ x : X 3, len x ≤ 0.45 ∧
      C * Real.exp (4 * (c * τ)) ≤ |S.kretsch (P.place (X.cons σ x))| ∧
      ∃ s ∈ Icc σ τ, ∀ y : X 3, len y ≤ 0.45 →
        S.Le (P.place (X.cons σ x)) (P.place (X.cons s y)) ∧
        P.early.strip.Lt (X.cons σ x) (X.cons s y) ∧
        ∃ z ∈ P.early.edge, P.early.strip.Lt (X.cons s y) z
  /-- First test (+ following the emitter). -/
  reach : ∀ p τ, es.Event p τ →
    ∃ x : X 3, len x ≤ 0.45 ∧ P.place (X.cons τ x) = p ∧
      ∀ T, ∃ t < T, ∀ z ∈ P.early.edge, EarlySlab.t z = t → P.early.strip.Lt (X.cons τ x) z
  bounded : ∀ {I : Set ℝ} {x : ℝ → S} {v : ℝ → X 4}, I.OrdConnected →
    S.Geodesic x v I → (∀ s ∈ I, S.Future (x s) (v s)) → (∀ s ∈ I, v s ≠ 0) →
    P.ToTip x I → BddAbove I
  lower : ∀ {a b : ℝ} {x : ℝ → S} {v : ℝ → X 4}, a < b →
    S.Geodesic x v (Ioo a b) → (∀ s ∈ Ioo a b, S.Lightlike (x s) (v s)) →
    P.ToTip x (Ioo a b) → ∃ C > 0, ∀ T, ∀ᶠ s in 𝓝[<] b,
      ∃ τ ≥ T, P.Located (x s) τ ∧ C * Real.exp (-(2 - κlo) * (c * τ)) ≤ b - s
  rayUpper : ∃ C > 0, ∀ᶠ s in 𝓝[<] es.ray.life,
    es.ray.life - s ≤ C * Real.exp (-(2 - κstar) * (c * es.ray.τ s))
  nil : S.tan.Null 6 (P.tipLaunch base)

end CollapsePatch

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
