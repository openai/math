module

public import OAI.NumberTheory.Langlands.AG.SplitAPI
public import OAI.NumberTheory.Langlands.AG.CycleAPI

/-!
# Comparison of G and Chow
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [Field k] [ChowBM k]

/-- Graded comparison (Riemann–Roch transformation) for quasi-projective
schemes. Characterized by compatibility with the two cycle class maps. -/
def G.rr (X : Space k) : G.all X →ₗ[ℚ] CH X :=
  Classical.epsilon fun f => ∀ c, f (G.realize X c) = Cy.classMap X c

/-- Class of the structure sheaf. -/
def rrClass (X : Space k) : CH X := G.rr X (G.cl _ (QC.unit X))

variable (k)

/-- G comparison API. -/
class GComparison : Prop extends GSplitAPI k where
  rr_realize (X : Space k) [QP X] (c : Cy X) :
    G.rr X (G.realize X c) = Cy.classMap X c
  rr_bijective (X : Space k) [QP X] : Function.Bijective (G.rr X)
  rr_grade_iff {X : Space k} [QP X] {i : ℤ} {z : G.all X} :
    G.rr X z ∈ grade X i ↔ z ∈ G.grading X i

namespace G
variable {k} {X : Space k} [QP X]

lemma rr_eq [GSplitAPI k] (f : G.all X →ₗ[ℚ] CH X)
    (h : ∀ c, f (realize X c) = Cy.classMap X c) : rr X = f := by
  apply LinearMap.ext
  intro z
  obtain ⟨c,rfl⟩ := realize_surj X z
  exact (Classical.epsilon_spec (p := fun f : G.all X →ₗ[ℚ] CH X => ∀ c,
    f (realize X c) = Cy.classMap X c) ⟨f,h⟩ c).trans (h c).symm

variable [GComparison k] {i : ℤ}

export GComparison (rr_realize rr_bijective rr_grade_iff)

/-- Comparison equivalence. -/
def rrEquiv (X : Space k) [QP X] : G.all X ≃ₗ[ℚ] CH X :=
  LinearEquiv.ofBijective _ (rr_bijective X)

@[simp] lemma rr_rrEquiv_symm (z : CH X) :
    rr X ((rrEquiv X).symm z) = z :=
  (rrEquiv X).apply_symm_apply z

@[simp] lemma rrEquiv_symm_rr (z : G.all X) :
    (rrEquiv X).symm (rr X z) = z :=
  (rrEquiv X).symm_apply_apply z

lemma rr_le {z : G.all X} (hz : z ∈ gradeLE (grading X) i) :
    rr X z ∈ gradeLE (grade X) i := by
  refine gradeLE_induction hz (fun j hj _ hx =>
    gradeLE_mono _ hj (grade_le _ _ (rr_grade_iff.mpr hx))) ?_
  intro _ _ ha hb
  rw [map_add]
  exact Submodule.add_mem _ ha hb

lemma rr_cl_le {M : QC X} (hm : M.CohOn (dimLE X i)) :
    rr X (cl _ M) ∈ gradeLE (grade X) i :=
  rr_le (cl_le hm)

variable [BMLaws (Space k)] [CycleAPI k] [Good X]

lemma proj_rr (z : G.all X) (i : ℤ) :
    gradeProj (grade X) i (rr X z) = rr X (gradeProj (grading X) i z) :=
  ((split X).map_proj (CycleAPI.split X) _ (fun _ _ => rr_grade_iff.mpr) i z).symm

lemma proj_rr_incl (z : filt X i) :
    gradeProj (grade X) i (rr X (incl _ _ z)) = Cy.classMap X (cycle X i z) := by
  rw [proj_rr, ← realize_cycle, rr_realize]

lemma proj_rr_cl [GLengthAPI k] {M : QC X} (hm : M.CohOn (dimLE X i)) :
    gradeProj (grade X) i (rr X (cl _ M)) = Cy.classMap X (M.cycle i) := by
  rw [proj_rr, ← realize_cycle_cl hm, rr_realize]

end G
end OAI.NumberTheory.Langlands.AG
