module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Single
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeEnds

/-!
# Epic shrinking from the acyclicity test (without subdivision)
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open CategoryTheory Limits
open SharedCat

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι G : Type} [LinearOrder ι] [Group G]

lemma SharedCat.CubeFr.epi_of_exact (i : ι) (X : Subsets {i} ⥤ C)
    (h : ((cubeFr {i}).cochain X).ExactAt 1) :
    Epi (X.map (homOfLE (show (⟨∅, Finset.empty_subset _⟩ : Subsets {i}) ≤
      ⟨{i},le_rfl⟩ from Finset.empty_subset _))) := by
  let K := (cubeFr {i}).cochain X
  have : K.IsStrictlyLE 1 := by simpa using CubeFr.isStrictlyLE {i} X
  have : Epi (K.d 0 1) := by
    have hg : K.d 1 2 = 0 := (K.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt ..
    exact ((K.sc' 0 1 2).exact_iff_epi hg).mp
      ((K.exactAt_iff' 0 1 2 (by simp) (by simp)).mp h)
  have : IsIso ((cubeFr {i}).π X 1 ⟨{i},le_rfl⟩) := by
    have s : (cubeFr {i}).Solo 1 ⟨{i},le_rfl⟩ := by simpa using CubeFr.solo_self {i}
    exact s.isIso_π _
  exact epi_of_epi_fac (CubeFr.d_π_singleton {i} X i (by simp)).symm

namespace P3.Stars

variable {p : Aster ι G → Prop} {X : Subtype p ⥤ C}

lemma AcyclicShrink.epi_single (h : AcyclicShrink X) {A B}
    (f : A ⟶ B) {i} (s : Single A.val B.val i) : Epi (X.map f) :=
  s.by_cube (fun _ _ g ↦ Epi (X.map g))
    (fun e ↦ CubeFr.epi_of_exact i (e.diagram X) (h e 1 (by decide))) f

lemma AcyclicShrink.epic {b} (h : AcyclicShrink X) (hp : Habitat b p)
    (empty : ∀ A, A.val.mask = ∅ → IsZero (X.obj A)) : EpicShrink X := by
  apply hp.by_single (fun _ _ f ↦ Epi (X.map f))
  · intro _ _ _ f g a b
    rw [Functor.map_comp]
    exact epi_comp _ _
  · intro _ _ _ e
    exact (empty _ e).epi _
  · intro _ _ f k
    have : IsIso f := ⟨homOfLE k, Subsingleton.elim .., Subsingleton.elim ..⟩
    infer_instance
  · exact fun _ _ f _ s ↦ h.epi_single f s

end P3.Stars
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
