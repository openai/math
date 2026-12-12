module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
public import OAI.AlgebraicGeometry.ZilberPink.Pink.Shear
import Mathlib.Tactic.Module

/-!
# Shear supplies initial seed
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary
open OAI.NumberTheory.Transcendence Groups Pink Matrix
open scoped ComplexOrder

variable (S : Shear)

lemma split (v : S.V → ℂ) : ∃ x y, v = x + y ∧
    (∀ s, run (S.h.rep s) x = (s.1 : ℂ) • x) ∧
    (∀ s, run (S.h.rep s) y = (s.2 : ℂ) • y) := by
  let e : SDel := (1,-1)
  refine ⟨(1/2:ℂ) • (v + run (S.h.rep e) v), (1/2:ℂ) • (v - run (S.h.rep e) v),
    by module, ?_, ?_⟩
  all_goals
    intro s
    simp only [map_smul, map_add, map_sub]
    rw [← run_mul, ← map_mul]
    simp only [run_eq]
    rw [S.types s, S.types (s * e), S.types e]
    simp only [add_mulVec, smul_mulVec, one_mulVec, Prod.fst_mul, Prod.snd_mul,
      e, Units.val_one, Units.val_neg, Units.val_mul]
    module

/-- Initial seed from shear data. -/
abbrev initial : Seed S.V where
  nonempty := S.nonempty
  E := toBilin' S.ψ
  skew v w := by
    rw [toBilin'_apply', toBilin'_apply', dotProduct_mulVec, ← mulVec_transpose,
      S.skew, neg_mulVec, neg_dotProduct, dotProduct_comm]
  rat σ v w := by
    have e : twist σ (S.ψ *ᵥ w) = twist σ S.ψ *ᵥ twist σ w :=
      funext ((σ : ℂ →+* ℂ).map_mulVec S.ψ w)
    rw [S.rat σ (.rat _)] at e
    rw [toBilin'_apply', toBilin'_apply', ← e]
    exact ((σ : ℂ →+* ℂ).map_dotProduct v (S.ψ *ᵥ w)).symm
  h := S.h
  real := S.real
  types := split S
  sim s v w := by
    let A := (S.h.rep s).val
    change (toBilin' S.ψ).comp (toLin' A) (toLin' A) v w = _
    rw [toBilin'_comp, S.sim, map_smul]
    rfl
  pol v hv := by
    have := S.positive.dotProduct_mulVec_pos hv
    rw [neg_mulVec,dotProduct_neg,neg_pos,← mulVec_mulVec] at this
    rw [toBilin'_apply']
    exact this

end OAI.AlgebraicGeometry.ZilberPink.Boundary
