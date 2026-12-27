module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Acyclic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.WideFace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Burst.Burst
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DropFace.DropFace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeEnds

/-!
# Omission proof
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

namespace Proof

open SharedCat HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts

variable [LinearOrder ι] [Abelian C]

lemma vertex_mono (i : ι) (X : Subsets {i} ⥤ C)
    (h : ((cubeFr {i}).cochain X).ExactAt 0) :
    Mono (X.map (homOfLE (show (⟨∅, Finset.empty_subset _⟩ : Subsets {i}) ≤
      ⟨{i},le_rfl⟩ from Finset.empty_subset _))) := by
  let K := (cubeFr {i}).cochain X
  have : K.IsStrictlyGE 0 := CubeFr.isStrictlyGE ..
  have : Mono (K.d 0 1) := by
    have hg : K.d (-1) 0 = 0 := (K.isZero_of_isStrictlyGE 0 (-1) (by decide)).eq_of_src ..
    exact ((K.sc' (-1) 0 1).exact_iff_mono (by exact hg)).mp
      ((K.exactAt_iff' (-1) 0 1 (by simp) (by simp)).mp h)
  have : IsIso ((cubeFr {i}).π X 1 ⟨{i},le_rfl⟩) := by
    have s : (cubeFr {i}).Solo 1 ⟨{i},le_rfl⟩ := by simpa using CubeFr.solo_self {i}
    exact s.isIso_π _

  have := (CubeFr.solo_empty {i}).isIso_π X
  rw [← IsIso.inv_hom_id_assoc ((cubeFr {i}).π X 0 ⟨∅,Finset.empty_subset _⟩) (X.map _), ← CubeFr.d_π_singleton _ _ i (by simp)]
  infer_instance

@[expose] def addFaces (D J : Finset ι) : Subsets J ⥤ Finset ι :=
  (show Monotone (fun s : Subsets J => D ∪ s.val)
    from fun _ _ h => Finset.union_subset_union le_rfl h).functor

variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
variable {X : Subtype p ⥤ C} (F : FaceLimit X) {ℓ : ℝ} {bw : ι → ℝ} {J K : Finset ι}

theorem cube_exact (hX : Stable X b ℓ bw)
    (D J : Finset ι) (hne : D.Nonempty) (hdj : Disjoint D J)
    (hD : (↑D : Set ι) ⊆ b.axes) (hJ : (↑J : Set ι) ⊆ b.axes)
    (i : ℤ) (hi : i < J.card) :
    ((cubeFr J).cochain (addFaces D J ⋙ F.diagram)).ExactAt i := by
  obtain ⟨E,_⟩ := hX.regular.exists_epic
  obtain ⟨z,hz⟩ := hne
  let r : Burst.Stage b D J ℓ bw := ⟨z,hz,hdj,hD,hJ,hX.stage.pos⟩
  let t : Sweep b.Valid ℕᵒᵖ (addFaces D J) := ⟨r.tower,fun n => r.face n.unop⟩
  exact t.exactAt (F.wide hX.stage.domain E) _ (fun s A a =>
    (r.cofinal s A a).imp' Opposite.op fun _ h => h) i
      (fun j => r.passes (hX.extend E) j.unop i hi)

private lemma step_mono (hX : Stable X b ℓ bw) {z} (s : CubeFr.Slice J K z)
    (hJ : (↑J : Set ι) ⊆ b.axes) :
    Mono (F.diagram.map (homOfLE s.subset)) := by
  obtain rfl|hne := K.eq_empty_or_nonempty
  · exact F.empty.mono _
  have h := cube_exact F hX K {z} hne (by simpa using s.notMem)
    (fun _ hi => hJ (s.subset hi))
    (by simpa using hJ s.mem)
    0 (by simp)
  have m : Mono (F.diagram.map (homOfLE
      (show K ∪ ∅ ⊆ K ∪ {z} from Finset.union_subset_union le_rfl (Finset.empty_subset _)))) :=
    vertex_mono z (addFaces K {z} ⋙ F.diagram) h
  have aux (A B : Finset ι) (a : A = K) (b : B = J) (l : A ⊆ B) :
      Mono (F.diagram.map (homOfLE l)) → Mono (F.diagram.map (homOfLE s.subset)) := by
    subst A B; exact id
  exact aux (K ∪ ∅) (K ∪ {z}) (by simp) (by simp [s.insert_eq])
    (Finset.union_subset_union le_rfl (Finset.empty_subset _)) m

theorem map_mono (hX : Stable X b ℓ bw)
    (h : K ⊆ J) (hJ : (↑J : Set ι) ⊆ b.axes) :
    Mono (F.diagram.map (homOfLE h)) := by
  induction h using DropFace.induction with
  | base =>
    change Mono (F.diagram.map (𝟙 _))
    rw [F.diagram.map_id]; infer_instance
  | step J L z s h ih =>
    have := ih (fun _ hi => hJ (s.subset hi))
    have := step_mono F hX s hJ
    rw [← homOfLE_comp h s.subset, F.diagram.map_comp]
    infer_instance


lemma drop (hX : Stable X b ℓ bw) (d : ℤ) (h : K ⊆ J) (hJ : (↑J : Set ι) ⊆ b.axes)
    (i : ℤ) :
    (i ≤ K.card + d → Mono (homologyMap ((faceRes d h).app F.diagram) i)) ∧
    (i < K.card + d → IsIso (homologyMap ((faceRes d h).app F.diagram) i)) := by
  obtain ⟨m,e⟩ := DropFace.bounds d F.diagram h i (by
    intro J' L z le s _ n hn
    have eq : DropFace.insertVertex L z = addFaces {z} L := by
      refine CategoryTheory.Functor.ext ?_ ?_
      · intro t; exact (Finset.singleton_union ..).symm
      · intros; exact Subsingleton.elim ..
    rw [eq]
    exact cube_exact F hX {z} L (Finset.singleton_nonempty _) (by simpa using s.notMem)
      (by simpa using hJ (le s.mem))
      (fun _ hi => hJ (le (s.subset hi))) n hn)
  refine ⟨m,fun hi => ?_⟩
  have := m hi.le
  have := e hi
  exact isIso_of_mono_of_epi _

end Proof

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
