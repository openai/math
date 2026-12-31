module

public import OAI.NumberTheory.Langlands.AG.GComparison
import OAI.NumberTheory.Langlands.AG.ChowBuild.ChargeScale

/-!
# Characterizing tau

Intrinsic characterization on a single scheme. Uses just two tests:
intertwine absolute Frobenius, and for each integral subvariety require
the component in its dimension to be standard (on its structure sheaf).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace G

variable {k : Type} [Field k] [ChowBM k] {X : Space k}

structure SingleTau (t : G.all X →ₗ[ℚ] CH X) : Prop where
  frobenius (z : G.all X) (i : ℤ) :
    gradeProj (grade X) i (t (fr _ z)) = weight k i • gradeProj (grade X) i (t z)
  integral (x : X.Pt) :
    gradeProj (grade X) (iDim x) (t (cl _ (pointSheaf x))) = Cy.classMap X (Cy.gen x)

variable [QP X] [Good X] [BMLaws (Space k)] [CycleAPI k] [GComparison k]

omit [QP X] in
lemma SingleTau.graded {t : G.all X →ₗ[ℚ] CH X} (h : SingleTau t)
    ⦃i : ℤ⦄ ⦃z : G.all X⦄ (hz : z ∈ grading X i) : t z ∈ grade X i := by
  rw [(CycleAPI.split X).mem_iff]
  intro j hj
  have he := h.frobenius z j
  rw [mem_eig.mp hz, map_smul, map_smul] at he
  by_contra hn
  exact hj (GSplitAPI.weight_injective (k := k) (smul_left_injective ℚ hn he.symm))

theorem singleTau_iff (t : G.all X →ₗ[ℚ] CH X) :
    SingleTau t ↔ t = rr X := by
  constructor
  · intro h
    have e : t.comp (realize X) = Cy.classMap X := Cy.ext fun x => by
      rw [LinearMap.comp_apply, realize_gen, (split X).map_proj (CycleAPI.split X) t h.graded]
      exact h.integral x
    exact (rr_eq _ fun c => LinearMap.congr_fun e c).symm
  · rintro rfl
    constructor
    · intro z i
      rw [proj_rr, proj_rr, ChowBuild.proj_fr, map_smul]
    · intro x
      rw [proj_rr, ← realize_gen, rr_realize]

end G
end OAI.NumberTheory.Langlands.AG
