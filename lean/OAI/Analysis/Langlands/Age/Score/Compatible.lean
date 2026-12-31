module

public import OAI.Analysis.Langlands.Age.Valid

/-!
# Changing level

Compatibility of energy and kernel under a compact-group projection.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace OAI.Analysis.Langlands.Age.Score

open NumberTheory.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [CompactSpace G'] [MeasurableSpace G'] [BorelSpace G']

variable (M : Score G) (M' : Score G') (q : G' →ₜ* G) (hq : Function.Surjective q)

/-- Compatibility under pullback. -/
structure Compatible : Prop where
  inner (f g : Age G) :
    ⟪M'.vec (f.pull q hq), M'.vec (g.pull q hq)⟫ = ⟪M.vec f, M.vec g⟫
  test {f : Age G} : M.Test f → M'.Test (f.pull q hq)
  K {f : Age G} (hf : M.Test f) (z : TimeGroup G') :
    M'.K (f.pull q hq) z = M.K f (TimeGroup.map q z)

variable {M M' q hq}

theorem Compatible.r (h : M.Compatible M' q hq) {f} (hf : M.Test f) (z : TimeGroup G') :
    M'.r (f.pull q hq) z = M.r f (TimeGroup.map q z) := by
  rw [Score.r, Score.r, h.K hf, H_pull, V_pull]
  rfl

theorem Compatible.Q (h : M.Compatible M' q hq) (f : Age G) :
    M'.Q (f.pull q hq) = M.Q f := by
  rw [Score.Q, Score.Q, ← real_inner_self_eq_norm_sq, h.inner, real_inner_self_eq_norm_sq]

theorem Compatible.I (h : M.Compatible M' q hq) (f g : Age G) :
    M'.I (f.pull q hq) (g.pull q hq) = M.I f g := by
  simp [I_def, h.inner]

theorem Compatible.null (h : M.Compatible M' q hq) (f : Age G) :
    M'.Null (f.pull q hq) ↔ M.Null f := by rw [← Q_eq_zero, h.Q, Q_eq_zero]

end OAI.Analysis.Langlands.Age.Score
