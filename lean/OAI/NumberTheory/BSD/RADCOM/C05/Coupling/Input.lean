module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.DivFilter

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Filter

namespace Tower

variable (T : Tower)

/-- Auxiliary wall sections and properties of finite-level section spaces. -/
structure CouplingSpecs (c : Color) (σ : ℕ → Wall ℤ → T.A) : Prop where
  level_le {s A} :
    (∀ i ∈ s, color i = c) → (WallDom.rat s).Valid A →
    ∀ᶠ D in divFilter, T.level D A ≤ T.H A
  exhaust {s A u} :
    (∀ i ∈ s, color i = c) → (WallDom.rat s).Valid A → u ∈ T.H A →
    ∀ᶠ D in divFilter, u ∈ T.level D A
  mul {s A B} :
    (∀ i ∈ s, color i = c) →
    (WallDom.rat s).Valid A → (WallDom.rat s).Valid B →
    ∀ᶠ D in divFilter, ∀ u ∈ T.level D A, ∀ v ∈ T.level D B,
      u * v ∈ T.level D (A + B)
  dim {s A} :
    (∀ i ∈ s, color i = c) → (WallDom.rat s).Valid A → A.PosDefOn s →
    ∀ᶠ D in divFilter,
      ↑(Module.finrank KB (T.level D A)) = ((D : ℕ) : ℝ) ^ (2 * s.card) * (A.restr s).det
  cover {s A B G} :
    (∀ i ∈ s, color i = c) →
    (WallDom.rat s).Valid A → (WallDom.rat s).Valid B → (WallDom.rat s).Valid G →
    A.PosDefOn s → 0 ≤ B → 0 ≤ G →
    ∀ᶠ D in divFilter, ∀ u ∈ T.level D B, ∀ v ∈ T.level D G, T.Bpf u v →
      ∀ h ∈ T.level D (A + B + G),
      ∃ f ∈ T.level D (A + B), ∃ g ∈ T.level D (A + G), h = v * f + u * g

  wall {s p} :
    (∀ i ∈ s, color i = c) → (WallDom.rat s).Step p →
    ∀ᶠ D in divFilter, σ D p ∈ T.level D p.wt
  zero {s p} :
    (∀ i ∈ s, color i = c) → (WallDom.rat s).Step p → p.t = 0 →
    ∀ᶠ D in divFilter, σ D p = 1
  add {s p q} :
    (∀ i ∈ s, color i = c) → (WallDom.rat s).Step p → (WallDom.rat s).Step q →
    p.Same q → ∀ᶠ D in divFilter, σ D (p + q) = σ D p * σ D q
  alt {s p q} :
    (∀ i ∈ s, color i = c) → (WallDom.rat s).Step p → (WallDom.rat s).Step q →
    p.Alt q → ∀ᶠ D in divFilter, T.Bpf (σ D p) (σ D q)

  triangle {i j} :
    color i = c → color j = c → i ≠ j →
    ∀ (k : ℤ) (t : ℝ), RatReal t → 0 < t → t < 1 →
      let A := (4 : ℝ) • HMat.diagId {i,j}
      let p : Wall ℤ := ⟨QMat.unitRow i, k, t⟩
      let q : Wall ℤ := ⟨QMat.unitRow j, -k, 1-t⟩
      let r : Wall ℤ := ⟨QMat.unitRow i + QMat.unitRow j, 0, 1⟩
      ∀ᶠ D in divFilter, ∀ h ∈ T.level D (A - r.wt),
        ∃ f ∈ T.level D (A - p.wt), ∃ g ∈ T.level D (A - q.wt),
        σ D r * h = σ D p * f + σ D q * g

class CouplingInput : Prop where
  exists_specs (c) : ∃ σ, T.CouplingSpecs c σ

end Tower
end OAI.NumberTheory.BSD.RADCOM
