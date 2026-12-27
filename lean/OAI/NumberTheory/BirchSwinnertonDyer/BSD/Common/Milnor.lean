module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.piComplex.PiHomology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TowerLimit

/-!
# Milnor exact sequence for an inverse sequence of complexes

Termwise limits of surjective towers and passage to cohomology when the
cohomology groups are finite. We use concrete products. Complexes of
small modules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex

variable {R : Type*} [Ring R] {X Y : ℕ → CochainComplex (ModuleCat.{0} R) ℤ}

section
variable (l : ∀ n, X n ⟶ Y n) (r : ∀ n, X (n+1) ⟶ Y n)

/-- Difference for an inverse sequence with both arrows. -/
def zigzagDiff : piComplex X ⟶ piComplex Y :=
  piComplex.lift fun n ↦ piComplex.π X n ≫ l n - piComplex.π X (n+1) ≫ r n

@[reassoc] lemma zigzagDiff_π (n : ℕ) :
    zigzagDiff l r ≫ piComplex.π Y n =
      (piComplex.π X n ≫ l n) - (piComplex.π X (n+1) ≫ r n) := rfl

lemma zigzagDiff_apply (i : ℤ) (x : (piComplex X).X i) (n : ℕ) :
    (zigzagDiff l r).f i x n = (l n).f i (x n) - (r n).f i (x (n+1)) := rfl

lemma zigzagDiff_homology_π (i : ℤ) (x : (piComplex X).homology i) (n : ℕ) :
    homologyMap (piComplex.π Y n) i (homologyMap (zigzagDiff l r) i x) =
    homologyMap (l n) i (homologyMap (piComplex.π X n) i x) -
      homologyMap (r n) i (homologyMap (piComplex.π X (n+1)) i x) := by
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, zigzagDiff_π, homologyMap_sub,
    homologyMap_comp, homologyMap_comp]
  rfl

lemma zigzagDiff_natural {X' Y' : ℕ → CochainComplex (ModuleCat.{0} R) ℤ}
    (l' : ∀ n, X' n ⟶ Y' n) (r' : ∀ n, X' (n+1) ⟶ Y' n)
    (a : ∀ n, X n ⟶ X' n) (b : ∀ n, Y n ⟶ Y' n)
    (hl : ∀ n, a n ≫ l' n = l n ≫ b n)
    (hr : ∀ n, a (n+1) ≫ r' n = r n ≫ b n) :
    piComplex.map a ≫ zigzagDiff l' r' = zigzagDiff l r ≫ piComplex.map b := by
  apply piComplex.hom_ext
  intro n
  simp only [Category.assoc, zigzagDiff_π, piComplex.map_π, zigzagDiff_π_assoc,
    Preadditive.comp_sub, Preadditive.sub_comp, piComplex.map_π_assoc, hl, hr]

end

variable (t : ∀ n, X (n+1) ⟶ X n)

/-- Difference `1-σ` for an inverse sequence. -/
abbrev towerDiff := zigzagDiff (fun n ↦ 𝟙 (X n)) t

lemma towerDiff_apply (i : ℤ) (x : (piComplex X).X i) (n : ℕ) :
    (towerDiff t).f i x n = x n - (t n).f i (x (n+1)) := rfl

lemma towerDiff_homology_π (i : ℤ) (x : (piComplex X).homology i) (n : ℕ) :
    homologyMap (piComplex.π X n) i (homologyMap (towerDiff t) i x) =
    homologyMap (piComplex.π X n) i x -
      homologyMap (t n) i (homologyMap (piComplex.π X (n+1)) i x) := by
  rw [towerDiff, zigzagDiff_homology_π, homologyMap_id]
  rfl

lemma towerDiff_homology_surjective (i : ℤ) [∀ n, Finite ((X n).homology i)] :
    Function.Surjective (homologyMap (towerDiff t) i) := by
  intro y
  obtain ⟨x,hx⟩ := exists_solution_finite (fun n ↦ homologyMap (t n) i)
    (piComplex.homologyEquiv X i y)
  refine ⟨(piComplex.homologyEquiv X i).symm x, piComplex.homology_ext i ?_⟩
  intro n
  rw [towerDiff_homology_π, piComplex.homologyEquiv_symm_π, piComplex.homologyEquiv_symm_π, hx]
  rfl

variable {A : CochainComplex (ModuleCat.{0} R) ℤ} (f : ∀ n, A ⟶ X n)
  (hlim : ∀ i, IsTowerLimit (fun n ↦ (t n).f i) (fun n ↦ (f n).f i))
  (ht : ∀ n i, Function.Surjective ((t n).f i))

include hlim

lemma towerLimit_comm (n : ℕ) : f (n+1) ≫ t n = f n := by
  ext i a
  exact (hlim i).comm n a

include ht

/-- Milnor short exact sequence of complexes. -/
lemma towerDiff_isSES : IsSES (piComplex.lift f) (towerDiff t) := by
  refine .of_f fun i ↦ .of_module ((hlim i).injective) ?_ ?_
  · intro x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := (hlim i).exists_lift x fun n ↦ (sub_eq_zero.mp (congrFun hx n)).symm
      exact ⟨a, funext ha⟩
    · rintro ⟨a, rfl⟩
      exact funext fun n ↦ sub_eq_zero.mpr ((hlim i).comm n a).symm
  · intro y
    obtain ⟨x,hx⟩ := exists_solution_surjective (fun n ↦ (t n).f i) (fun n ↦ ht n i) y
    exact ⟨x, funext hx⟩

lemma tower_homology_surj (i : ℤ) (x : ∀ n, (X n).homology i)
    (hx : ∀ n, homologyMap (t n) i (x (n+1)) = x n) :
    ∃ a : A.homology i, ∀ n, homologyMap (f n) i a = x n := by
  obtain ⟨a,ha⟩ := (((towerDiff_isSES t f hlim ht).exact₂ i).ex
    ((piComplex.homologyEquiv X i).symm x)).mp (by
      refine piComplex.homology_ext i fun n ↦ ?_
      rw [towerDiff_homology_π, piComplex.homologyEquiv_symm_π, piComplex.homologyEquiv_symm_π,
        hx, sub_self, map_zero])
  refine ⟨a, fun n ↦ ?_⟩
  rw [← piComplex.homology_lift_π f i a n, ha, piComplex.homologyEquiv_symm_π]

/-- Passage to cohomology under finiteness in previous degree. -/
lemma tower_homology (i : ℤ) [∀ n, Finite ((X n).homology (i-1))] :
    IsTowerLimit (fun n ↦ homologyMap (t n) i) (fun n ↦ homologyMap (f n) i) where
  comm n a := by rw [← ModuleCat.comp_apply, ← homologyMap_comp, towerLimit_comm t f hlim]
  ext h := by
    have hs := towerDiff_isSES t f hlim ht
    have hm := (hs.exact₁' (i-1) i (sub_add_cancel ..)).mono_iff.mpr
      ((hs.exact₃' _ _ _).epi_iff.mp
        ((ModuleCat.epi_iff_surjective _).mpr (towerDiff_homology_surjective t _)))
    apply (ModuleCat.mono_iff_injective _).mp hm
    refine piComplex.homology_ext i fun n ↦ ?_
    simpa using h n
  exists_lift := tower_homology_surj t f hlim ht i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
