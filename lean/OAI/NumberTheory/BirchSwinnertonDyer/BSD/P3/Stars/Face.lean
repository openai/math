module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceProof

/-!
# Invariance and existence of formal faces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

namespace FaceCone

variable {K : Finset ι ⥤ C}

lemma represents_fixed_iff {X : Subtype p ⥤ C} (c : FaceCone X K)
    (hp : Domain b p) (hX : Subdivision X) (s) (i) (hi : i ∈ s) :
    (c.fixed s i).Represents ↔ (c.here s).Represents := by
  exact Proof.represents_fixed_iff c hp hX s i hi

lemma represents_over_iff {X : Subtype p ⥤ C} (c : FaceCone X K)
    (hp : Domain b p) (hX : Subdivision X) (s : Finset ι) (hs : s.Nonempty) :
    (c.over s).Represents ↔ (c.here s).Represents := by
  exact Proof.represents_over_iff c hp hX s hs

lemma complete_of_here {X : Subtype p ⥤ C} (c : FaceCone X K)
    (hp : Domain b p) (hX : Subdivision X)
    (h : ∀ s, (c.here s).Represents) : c.Complete :=
  ⟨h, fun s hs => (c.represents_over_iff hp hX s hs).2 (h s)⟩

lemma represents_reduce_iff {X : Subtype q ⥤ C} (c : FaceCone X K)
    (hp : Domain b p) (hq : Domain b' q) (le : p ≤ q) (hX : Subdivision X)
    (s : Finset ι) (hs : (↑s : Set ι) ⊆ b'.axes → (↑s : Set ι) ⊆ b.axes) :
    ((c.reduce le).here s).Represents ↔ (c.here s).Represents := by
  exact Proof.represents_reduce_iff c hp hq le hX s hs


private lemma subdiv {X : Subtype q ⥤ C} (hX : Subdivision X) (le : p ≤ q) :
    Subdivision ((restrict le).obj X) where
  empty A := hX.empty ⟨_,le _ A.property⟩
  pullback c e := hX.pullback c ⟨le _ e.parent,le _ e.left,le _ e.right,le _ e.meet⟩

lemma complete_reduce_iff {X : Subtype q ⥤ C} (c : FaceCone X K)
    (hp : Domain b p) (hq : Domain b' q) (le : p ≤ q) (hX : Subdivision X)
    (axes : b.axes = b'.axes) :
    (c.reduce le).Complete ↔ c.Complete := by
  have e := fun s => c.represents_reduce_iff hp hq le hX s (by rw [axes]; exact id)
  exact ⟨fun h => c.complete_of_here hq hX fun s => (e s).mp (h.here s),
    fun h => (c.reduce le).complete_of_here hp (subdiv hX le) fun s => (e s).mpr (h.here s)⟩

lemma exists_enlarge {X : Subtype q ⥤ C}
    (hp : Domain b p) (hq : Domain b' q) (le : p ≤ q) (hX : Subdivision X)
    (axes : b.axes = b'.axes) (c : FaceCone ((restrict le).obj X) K) :
    ∃ c' : FaceCone X K, c'.reduce le = c := by
  exact Proof.exists_enlarge hp hq le hX axes c

end FaceCone

namespace FaceLimit

variable [HasZeroMorphisms C]

/-- The universal property using all tests on one face at one root. -/
lemma fixed {X : Subtype p ⥤ C} (F : FaceLimit X)
    (hp : Domain b p) (hX : Subdivision X) (s) (i) (hi : i ∈ s) :
    (F.toFaceCone.fixed s i).Represents :=
  (F.toFaceCone.represents_fixed_iff hp hX s i hi).2 (F.complete.here s)

/-- Restrict to a smaller horizon and/or palette. -/
def reduce {X : Subtype q ⥤ C} (F : FaceLimit X)
    (hp : Domain b p) (hq : Domain b' q) (le : p ≤ q)
    (hX : Subdivision X) (axes : b.axes = b'.axes) :
    FaceLimit ((restrict le).obj X) :=
  ((F.toFaceCone.complete_reduce_iff hp hq le hX axes).mpr F.complete).toFaceLimit

/-- Existence of formal-face limits. -/
theorem nonempty [HasLimitsOfSize.{0,0} C] {X : Subtype p ⥤ C}
    (hp : Domain b p) (hX : Subdivision X) : Nonempty (FaceLimit X) := by
  exact Proof.face_nonempty hp hX

def chosen [HasLimitsOfSize.{0,0} C] {X : Subtype p ⥤ C}
    (hp : Domain b p) (hX : Subdivision X) : FaceLimit X :=
  Classical.choice (nonempty hp hX)

end FaceLimit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
