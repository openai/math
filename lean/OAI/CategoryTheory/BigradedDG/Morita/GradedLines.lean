import OAI.CategoryTheory.BigradedDG.Morita.BimoduleOperations

/-!
Graded lines model shifts. Insertion of the line generator in the bar product reduces the
bijectivity test for any shift to degree zero.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.ShiftedRepresentable

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-!
## Shifting tests by left bar with a line

The insertion `lineGenerator d ⋈ x` is bijective.
-/
open Function

def lineGrading (d : Degree) : Grading ℂ ℂ where
  proj i := if i = d then (LinearMap.id : ℂ →ₗ[ℂ] ℂ) else 0
  proj_idempotent i := by split_ifs <;> simp
  proj_orthogonal i j x h := by
    by_cases e : i = d
    · subst i; simp [Ne.symm h]
    simp [e]
  spans _ _ g x := g d x (by simp)

abbrev lineComplex (d : Degree) : Cochain :=
  { V := ℂ
    group := inferInstanceAs (AddCommGroup ℂ)
    mod := inferInstanceAs (Module ℂ ℂ)
    cx := (Cochain.zeroDifferential (lineGrading d)).cx }

lemma homogeneous_line (d) (x : lineComplex d) : x ∈ (lineComplex d).G d := by
  apply (lineGrading d).mem_component.mpr
  simp [lineGrading]

lemma eq_zero_of_ne {d i} (n : i ≠ d) {x : lineComplex d} (h : x ∈ (lineComplex d).G i) :
    x = 0 := by
  simpa [lineGrading, n] using ((lineGrading d).mem_component.mp h).symm

def lineMul (a b c) (h : a + b = c) : Pairing (lineComplex a) (lineComplex b) (lineComplex c) where
  e := LinearMap.mul ℂ ℂ
  deg i j x y hx hy := by
    by_cases p : i = a
    · subst i
      by_cases q : j = b
      · rw [q, h]; exact homogeneous_line _ _
      rw [eq_zero_of_ne q hy, map_zero]; exact Submodule.zero_mem _
    rw [eq_zero_of_ne p hx, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  diff i _ _ _ := by
    change (0 : ℂ) = (0 : ℂ)*_ + sign ℂ i • (_*0)
    simp

def lineCategory : IndexedCategory Degree where
  homComplex a b := lineComplex (b-a)
  compPair a b c := lineMul _ _ _ (by abel)
  assoc x y z := (mul_assoc (x : ℂ) (y : ℂ) (z : ℂ)).symm
  id _ := (1 : ℂ)
  id_degree a := by
    convert! homogeneous_line (a-a) (1 : ℂ)
    exact (sub_self a).symm
  id_closed _ := rfl
  id_comp _ _ x := one_mul (x : ℂ)
  comp_id _ _ x := mul_one (x : ℂ)

def shiftClass (a b) : lineCategory.cohomHom a b := (lineCategory.homComplex a b).cl (1 : ℂ) rfl

lemma shiftClass_comp_reverse (a b) : shiftClass a b ⋄ shiftClass b a = lineCategory.one b :=
  (lineCategory.homComplex b b).cl_congr (one_mul (1 : ℂ))

def lineModule : Morita.Bimodule lineCategory scalarAlgebra :=
  lineCategory.diagonal.resR (show DGFunctor scalarAlgebra
      lineCategory from lineCategory.inclusionFunctor (fun _ => (0 : Degree)))

def line (d : Degree) : Morita.Bimodule scalarAlgebra scalarAlgebra :=
  lineModule.resL (lineCategory.scalar d)

def lineGenerator (d) : (line d).cohomology () () := shiftClass 0 d

lemma homogeneous_lineGenerator (d) : Homogeneous d (lineGenerator d) := by
  have h : Homogeneous (d-0) (lineGenerator d) :=
    (lineCategory.homComplex 0 d).cl_G _ (homogeneous_line _ _)
  -- Avoid rewriting chain parameters.
  rwa [sub_zero] at h

variable {I : Type} {A : IndexedCategory I}

lemma bijective_shiftClass (P : Morita.Bimodule lineCategory A) (a b : Degree) (i : I) :
    Bijective (fun x : P.cohomology a i => shiftClass a b ▷ x) := by
  let r : P.cohomology b i → P.cohomology a i := fun y => shiftClass b a ▷ y
  constructor
  · exact LeftInverse.injective (g := r) fun x => by dsimp only [r]; rw [←leftAction_assoc,shiftClass_comp_reverse,one_leftAction]
  · exact RightInverse.surjective (g := r) fun x => by dsimp only [r]; rw [←leftAction_assoc,shiftClass_comp_reverse,one_leftAction]

def moduleGenerator (a : Degree) : lineModule.cohomology a () := shiftClass 0 a

private def BijectiveInsertion (R : BigradedDG.RightModule scalarAlgebra.semicategory)
    (s : Cohomology (R.C ())) (M : Morita.RightModule A) (i : I) : Prop :=
  Bijective (((R.barData (M.underlying.left i)).at0 ()).H.e s)

private lemma bijectiveInsertion_iff {J : Type} {B : IndexedCategory J}
    (P : Morita.Bimodule B scalarAlgebra)
    (j : J) (s : P.cohomology j ()) (M : Morita.RightModule A) (i : I) :
    Bijective (fun x : M.cohomology () i => s ⋈ x) ↔ BijectiveInsertion
      (P.underlying.right j) s M i := Iff.rfl

lemma bijective_insert_lineGenerator (d : Degree) (M : Morita.RightModule A) (i) :
    Bijective (fun x : M.cohomology () i => lineGenerator d ⋈ x) := by
  have b : Bijective (fun x : M.cohomology () i => moduleGenerator 0 ⋈ x) := by
    have b :=
      (bijectiveInsertion_iff _ _ _ M i).mp (IndexedCategory.diagonalUnit_bijective_left M () i)
    exact (bijectiveInsertion_iff _ _ _ M i).mpr b
  have e : moduleGenerator d = shiftClass 0 d ▷ moduleGenerator 0 :=
    (cohomComp_id (shiftClass 0 d)).symm
  apply (bijectiveInsertion_iff _ _ _ M i).mpr
  apply (bijectiveInsertion_iff lineModule d (moduleGenerator d) M i).mp
  simp only [e, ← barPairing_leftAction]
  exact (bijective_shiftClass (lineModule ⊚ M) 0 d i).comp b

lemma exists_homogeneous_preimage (d : Degree) {M : Morita.RightModule A} {i} {g}
    {y : (line d ⊚ M).cohomology () i} (h : Homogeneous g y) :
    ∃ x : M.cohomology () i, Homogeneous (g-d) x ∧ lineGenerator d ⋈ x = y := by
  obtain ⟨x, rfl⟩ := (bijective_insert_lineGenerator d M i).surjective y
  let X := (M.c () i).coh.cx.toGrading
  let Y := ((line d ⊚ M).c () i).coh.cx.toGrading
  refine ⟨X.proj (g-d) x, X.mem_component.mpr (X.proj_idempotent ..), ?_⟩
  have k := X.map_proj_of_shift Y (barPairing (lineGenerator d)) d (fun r z hz => by
    rw [add_comm]; exact (homogeneous_lineGenerator d).barPairing hz) (g-d) x
  rwa [sub_add_cancel, Y.mem_component.mp h] at k

end

end OAI.CategoryTheory.BigradedDG.Morita.ShiftedRepresentable
