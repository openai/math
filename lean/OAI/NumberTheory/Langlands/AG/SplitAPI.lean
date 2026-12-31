module

public import OAI.NumberTheory.Langlands.AG.Fr
public import OAI.NumberTheory.Langlands.AG.Length
public import OAI.NumberTheory.Langlands.AG.Eigen

/-!
# Frobenius splitting: API
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [Field k] {X : Space k} {i : ℤ}

namespace G

/-- Grading on G by powers of the characteristic. -/
def eig (s : Set X.Pt) (i : ℤ) : Submodule ℚ (G s) := eigen (fr s) (weight k i)

/-- Grading with unrestricted support. -/
abbrev grading (X : Space k) := eig (Set.univ : Set X.Pt)

lemma mem_eig {s : Set X.Pt} {z : G s} :
    z ∈ eig s i ↔ fr s z = weight k i • z := Iff.rfl

/-- Class of a cycle in G. -/
def realize (X : Space k) : Cy X →ₗ[ℚ] G.all X :=
  Cy.lift fun x =>
    gradeProj (grading X) (iDim x) (cl _ (pointSheaf x))

lemma realize_gen (x : X.Pt) :
    realize X (Cy.gen x) = gradeProj (grading X) (iDim x) (cl _ (pointSheaf x)) :=
  Cy.lift_gen ..

lemma include_eig [FTSep X] [GFrAPI k]
    {s t : Set X.Pt} (h : s ⊆ t) {z : G s} (hz : z ∈ eig s i) :
    incl s t z ∈ eig t i := by
  rw [mem_eig] at *
  rw [GFrAPI.natural h, hz, map_smul]

end G

variable (k)
open G

/-- Frobenius splitting and comparison of support and eigenspace filtrations. -/
class GSplitAPI : Prop where
  weight_injective : Function.Injective (weight k)
  weight_ne (i : ℤ) : weight k i ≠ 0
  split (X : Space k) [QP X] : SplitGrading (grading X)
  incl_range (X : Space k) [QP X] (i : ℤ) :
    (incl (dimLE X i) Set.univ).range = gradeLE (grading X) i
  realize_cycle (X : Space k) [QP X] (i : ℤ) (z : filt X i) :
    realize X (cycle X i z) = gradeProj (grading X) i (incl _ _ z)
  realize_ker {X : Space k} [QP X] {i : ℤ} {c : Cy X}
      (hc : c ∈ Cy.graded X i) (h : realize X c = 0) :
    ∃ z : filt X i, cycle X i z = c ∧ incl _ (dimLE X (i+1)) z = 0

variable {k} [GSplitAPI k] [QP X]

namespace G

export GSplitAPI (split incl_range realize_cycle realize_ker)

lemma fr_bijective (X : Space k) [QP X] :
    Function.Bijective (fr (Set.univ : Set X.Pt)) :=
  eigen_bijective (split X) GSplitAPI.weight_ne

lemma incl_le (z : filt X i) :
    incl _ _ z ∈ gradeLE (grading X) i := by
  rw [← incl_range]
  exact ⟨_,rfl⟩

lemma lift {z : G.all X} (hz : z ∈ grading X i) :
    ∃ x : filt X i, incl _ _ x = z := by
  apply LinearMap.mem_range.mp
  rw [incl_range]
  exact grade_le _ _ hz

lemma cl_le {M : QC X} (hm : M.CohOn (dimLE X i)) :
    cl _ M ∈ gradeLE (grading X) i := by
  rw [← incl_cl (Set.subset_univ _) hm]
  exact incl_le _

lemma realize_grade {c : Cy X} (hc : c ∈ Cy.graded X i) :
    realize X c ∈ grading X i :=
  Cy.maps_supported _ (fun x h => by
    rw [realize_gen, show iDim x = i from h]; exact (split X).proj_mem _ _) hc

lemma realize_surj (X : Space k) [QP X] : Function.Surjective (realize X) := by
  intro z
  induction z using (split X).inductionOn with
  | homog i z hz =>
    obtain ⟨x,rfl⟩ := lift hz
    exact ⟨_, (realize_cycle X i x).trans ((split X).proj_self hz)⟩
  | add _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨_, map_add _ a b⟩

lemma realize_inj {c c' : Cy X} (h : ∀ x : X.Pt, iDim x ≤ i)
    (hc : c ∈ Cy.graded X i) (hc' : c' ∈ Cy.graded X i)
    (e : realize X c = realize X c') : c = c' := by
  obtain ⟨z,ez,hz⟩ := realize_ker (Submodule.sub_mem _ hc hc') (by rw [map_sub,e,sub_self])
  have e : dimLE X (i+1) = dimLE X i :=
    Set.Subset.antisymm (fun x _ => h x) (dimLE_mono (by omega))
  rw [e, incl_id] at hz
  rw [← sub_eq_zero, ← ez, hz, map_zero]

variable [GLengthAPI k]

lemma of_grade {z : G.all X} (hz : z ∈ grading X i) :
    ∃ c ∈ Cy.graded X i, realize X c = z := by
  obtain ⟨x,rfl⟩ := lift hz
  refine ⟨_,?_,(realize_cycle X i x).trans ((split X).proj_self hz)⟩
  rw [← cycle_range]
  exact ⟨_,rfl⟩

lemma realize_cycle_cl {M : QC X} (hm : M.CohOn (dimLE X i)) :
    realize X (M.cycle i) = gradeProj (grading X) i (cl _ M) := by
  rw [← cycle_cl hm, realize_cycle, incl_cl (Set.subset_univ _) hm]

end G
end OAI.NumberTheory.Langlands.AG
